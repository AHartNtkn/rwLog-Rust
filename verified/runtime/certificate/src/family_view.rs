//! Borrowed materialization of checked family descriptors.

use crate::family::{FamilyClaim, FamilyNode};
use crate::machine::Input;
use crate::source::Instruction;
use crate::table::{self, Pair, Row};

/// A symbolic span expressed in checked source DAG handles.
/// The same variable slot in either endpoint or a guard denotes the same variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolicSpan<'a> {
    pub left: usize,
    pub right: usize,
    pub guards: &'a [usize],
}

/// A finite table in its checked order.
#[derive(Clone, Copy)]
pub struct GroundRows<'a> {
    rows: &'a [Row],
}

impl GroundRows<'_> {
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub fn get(&self, index: usize) -> Option<Pair> {
        match self.rows.get(index) {
            Some(row) => Some(row.pair),
            None => None,
        }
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
            })
        }
        FamilyNode::Table(demand) => {
            let Some(snapshot) = &claim.table else {
                return None;
            };
            let Some(rows) = table::rows(snapshot, demand) else {
                return None;
            };
            FamilyView::Table(GroundRows { rows })
        }
        other => FamilyView::Circuit(other),
    };
    Some(view)
}
