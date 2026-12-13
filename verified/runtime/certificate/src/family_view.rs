//! Borrowed materialization of checked family descriptors.

use crate::family::{FamilyClaim, FamilyId, FamilyNode};
use crate::family_spans::SpanArena;
use crate::machine::Input;
use crate::source::Instruction;
use crate::table::{self, Pair, Row, RowValue, TableArena};
use rwlog_term::Node;

/// A symbolic span expressed in handles into a borrowed term arena.
/// The same variable slot in either endpoint or a guard denotes the same variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolicSpan<'a> {
    pub left: usize,
    pub right: usize,
    pub guards: &'a [usize],
    /// Generated descriptors. If absent, terms resolve through the source node view.
    pub nodes: Option<&'a [Node]>,
}

/// A finite table in its checked order.
#[derive(Clone, Copy)]
pub struct GroundRows<'a> {
    rows: &'a [Row],
    arena: Option<&'a TableArena>,
}

impl<'a> GroundRows<'a> {
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub fn get(&self, index: usize) -> Option<Pair> {
        match self.rows.get(index) {
            Some(row) => row.value.ground(),
            None => None,
        }
    }
    pub fn span(&self, index: usize) -> Option<SymbolicSpan<'a>> {
        let Some(entry) = self.rows.get(index) else {
            return None;
        };
        let (RowValue::Span(id, reverse), Some(arena)) = (entry.value, self.arena) else {
            return None;
        };
        let Some(row) = arena.spans.get(id) else {
            return None;
        };
        let row = row.oriented(reverse);
        let Some(guards) = arena.guards.get(row.first_guard..row.end_guard) else {
            return None;
        };
        Some(SymbolicSpan {
            left: row.left,
            right: row.right,
            guards,
            nodes: Some(&arena.nodes),
        })
    }
}

/// A public view of a family. Child IDs address the same checked answer view.
#[derive(Clone, Copy)]
pub enum FamilyView<'a> {
    Span(SymbolicSpan<'a>),
    Table(GroundRows<'a>),
    Circuit(FamilyNode),
}

pub(crate) fn read<'a>(
    input: &'a Input,
    claim: &'a FamilyClaim,
    id: FamilyId,
    node: FamilyNode,
) -> Option<FamilyView<'a>> {
    let view = match node {
        FamilyNode::Span(address) => {
            let Some(&Instruction::Span {
                left,
                right,
                guards,
            }) = input.instructions.get(address)
            else {
                return None;
            };
            let Some(guards) = input.guards.get(guards.first..guards.end) else {
                return None;
            };
            FamilyView::Span(SymbolicSpan {
                left,
                right,
                guards,
                nodes: None,
            })
        }
        FamilyNode::Table(demand) => {
            let Some(snapshot) = &claim.table else {
                return None;
            };
            let Some(rows) = table::rows(snapshot, demand) else {
                return None;
            };
            FamilyView::Table(GroundRows {
                rows,
                arena: match &snapshot.arena {
                    Some(arena) => Some(arena),
                    None => None,
                },
            })
        }
        FamilyNode::Pair { .. } => FamilyView::Circuit(node),
        other => {
            if let Some(arena) = &claim.arena {
                if let Some(view) = read_arena(arena, id) {
                    return Some(view);
                }
            }
            FamilyView::Circuit(other)
        }
    };
    Some(view)
}

fn read_arena(arena: &SpanArena, id: FamilyId) -> Option<FamilyView<'_>> {
    let Some(row) = arena.row(id) else {
        return None;
    };
    let Some(guards) = arena.guards.get(row.first_guard..row.end_guard) else {
        return None;
    };
    Some(FamilyView::Span(SymbolicSpan {
        left: row.left,
        right: row.right,
        guards,
        nodes: Some(&arena.nodes),
    }))
}
