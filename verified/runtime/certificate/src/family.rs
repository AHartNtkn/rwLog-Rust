//! Exact family circuits over instruction-addressed subdemands.

use crate::family_spans::SpanArena;
use crate::ground::{self, Scope, Seed};
use crate::machine::Input;
use crate::recurrence::{self, RecurrenceClaim};
use crate::source::Instruction;
use crate::table::{self, Pair, TableClaim};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FamilyId(pub usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ColumnKeys {
    pub left: Option<usize>,
    pub right: Option<usize>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilyNode {
    Empty,
    Pair {
        left: usize,
        right: usize,
    },
    Span(usize),
    Recurrence(RecurrenceClaim, usize),
    Table(usize),
    Union(FamilyId, FamilyId),
    Meet(FamilyId, FamilyId),
    Converse(FamilyId),
    Alias(FamilyId),
    Join {
        left: FamilyId,
        right: FamilyId,
        key: usize,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimEntry {
    pub instruction: usize,
    pub node: FamilyNode,
    pub keys: ColumnKeys,
    pub empty_from: Option<FamilyId>,
    pub empty: bool,
}

/// The final entry must cover the query. Links refer to earlier entries.
pub struct FamilyClaim {
    pub entries: Vec<ClaimEntry>,
    pub table: Option<TableClaim>,
    pub(crate) arena: Option<SpanArena>,
}

impl FamilyClaim {
    pub fn new(entries: Vec<ClaimEntry>, table: Option<TableClaim>) -> Self {
        Self {
            entries,
            table,
            arena: None,
        }
    }
}

fn covers(entries: &[ClaimEntry], index: usize, child: FamilyId, instruction: usize) -> bool {
    if child.0 >= index {
        return false;
    }
    match entries.get(child.0) {
        Some(entry) => entry.instruction == instruction,
        None => false,
    }
}

fn or_key(first: Option<usize>, second: Option<usize>) -> Option<usize> {
    if same_key(first, second) {
        first
    } else {
        None
    }
}

fn and_key(first: Option<usize>, second: Option<usize>) -> Option<usize> {
    match first {
        Some(key) => Some(key),
        None => second,
    }
}

fn same_key(left: Option<usize>, right: Option<usize>) -> bool {
    match (left, right) {
        (Some(a), Some(b)) => a == b,
        (None, None) => true,
        _ => false,
    }
}

fn fixed_column(ground: &[bool], term: usize) -> Option<usize> {
    match ground.get(term) {
        Some(&true) => Some(term),
        _ => None,
    }
}

/// Infer fixed endpoint keys from checked source terms and operand families.
/// A join uses one key from either side to store two restrictions without
/// enumerating either input relation.
pub fn column_keys(input: &Input, entries: &[ClaimEntry], node: FamilyNode) -> Option<ColumnKeys> {
    match node {
        FamilyNode::Empty | FamilyNode::Table(_) => Some(ColumnKeys {
            left: None,
            right: None,
        }),
        FamilyNode::Pair { left, right } => Some(ColumnKeys {
            left: Some(left),
            right: Some(right),
        }),
        FamilyNode::Span(instruction) => match input.instructions.get(instruction) {
            Some(&Instruction::Span { left, right, .. }) => Some(ColumnKeys {
                left: fixed_column(&input.term_ground, left),
                right: fixed_column(&input.term_ground, right),
            }),
            _ => None,
        },
        FamilyNode::Recurrence(_, zero_term) => Some(ColumnKeys {
            left: Some(zero_term),
            right: None,
        }),
        FamilyNode::Union(left, right) => {
            let Some(left) = entries.get(left.0) else {
                return None;
            };
            let Some(right) = entries.get(right.0) else {
                return None;
            };
            let left = left.keys;
            let right = right.keys;
            Some(ColumnKeys {
                left: or_key(left.left, right.left),
                right: or_key(left.right, right.right),
            })
        }
        FamilyNode::Meet(left, right) => {
            let Some(left) = entries.get(left.0) else {
                return None;
            };
            let Some(right) = entries.get(right.0) else {
                return None;
            };
            let left = left.keys;
            let right = right.keys;
            Some(ColumnKeys {
                left: and_key(left.left, right.left),
                right: and_key(left.right, right.right),
            })
        }
        FamilyNode::Converse(child) => {
            let Some(child) = entries.get(child.0) else {
                return None;
            };
            let keys = child.keys;
            Some(ColumnKeys {
                left: keys.right,
                right: keys.left,
            })
        }
        FamilyNode::Alias(child) => match entries.get(child.0) {
            Some(entry) => Some(entry.keys),
            None => None,
        },
        FamilyNode::Join { left, right, key } => {
            let Some(left) = entries.get(left.0) else {
                return None;
            };
            let Some(right) = entries.get(right.0) else {
                return None;
            };
            let left = left.keys;
            let right = right.keys;
            if same_key(left.right, Some(key)) || same_key(right.left, Some(key)) {
                Some(ColumnKeys {
                    left: left.left,
                    right: right.right,
                })
            } else {
                None
            }
        }
    }
}

fn empty_operand(
    claim: &FamilyClaim,
    index: usize,
    instruction: Option<&Instruction>,
    child: FamilyId,
) -> bool {
    let (Some(&Instruction::And { left, right }) | Some(&Instruction::Seq { left, right })) =
        instruction
    else {
        return false;
    };
    let entries = &claim.entries;
    (covers(entries, index, child, left) || covers(entries, index, child, right))
        && publication_size(claim, child) == 0
}

fn source_valid(scope: Scope<'_>, claim: &FamilyClaim, index: usize, entry: ClaimEntry) -> bool {
    let input = scope.input;
    let entries = &claim.entries;
    match (entry.node, input.instructions.get(entry.instruction)) {
        (FamilyNode::Table(demand), _) => match &claim.table {
            Some(snapshot) => {
                demand == entry.instruction && table::rows(snapshot, demand).is_some()
            }
            None => false,
        },
        (FamilyNode::Empty, Some(&Instruction::Zero)) => true,
        (FamilyNode::Empty, instruction) => match entry.empty_from {
            Some(child) => empty_operand(claim, index, instruction, child),
            None => matches!(ground::seed(scope, entry.instruction), Seed::Empty),
        },
        (FamilyNode::Recurrence(claim, zero_term), _) => match ground::symbol(input, zero_term) {
            Some(symbol) if symbol == claim.zero => {
                recurrence::check(input, entry.instruction, claim)
            }
            _ => false,
        },
        (FamilyNode::Span(address), Some(Instruction::Span { .. })) => address == entry.instruction,
        (FamilyNode::Pair { left, right }, _) => match ground::seed(scope, entry.instruction) {
            Seed::Pair(a, b) => left == a && right == b,
            _ => false,
        },
        (
            FamilyNode::Union(left, right),
            Some(&Instruction::Or {
                left: lhs,
                right: rhs,
            }),
        )
        | (
            FamilyNode::Meet(left, right),
            Some(&Instruction::And {
                left: lhs,
                right: rhs,
            }),
        )
        | (
            FamilyNode::Join { left, right, .. },
            Some(&Instruction::Seq {
                left: lhs,
                right: rhs,
            }),
        ) => covers(entries, index, left, lhs) && covers(entries, index, right, rhs),
        (FamilyNode::Converse(child), Some(&Instruction::Conv { body })) => {
            covers(entries, index, child, body)
        }
        (FamilyNode::Alias(child), Some(&Instruction::Call { definition })) => {
            match input.bodies.get(definition) {
                Some(&body) => covers(entries, index, child, body),
                None => false,
            }
        }
        _ => false,
    }
}

fn node_empty(claim: &FamilyClaim, index: usize, node: FamilyNode) -> bool {
    match node {
        FamilyNode::Empty => true,
        FamilyNode::Table(demand) => match &claim.table {
            Some(snapshot) => match table::rows(snapshot, demand) {
                Some(rows) => rows.is_empty(),
                None => false,
            },
            None => false,
        },
        FamilyNode::Alias(child) | FamilyNode::Converse(child) if child.0 < index => {
            match claim.entries.get(child.0) {
                Some(entry) => entry.empty,
                None => false,
            }
        }
        _ => false,
    }
}

fn entry_valid(scope: Scope<'_>, claim: &FamilyClaim, index: usize, entry: ClaimEntry) -> bool {
    if !source_valid(scope, claim, index, entry) {
        return false;
    }
    match column_keys(scope.input, &claim.entries, entry.node) {
        Some(keys) => {
            same_key(entry.keys.left, keys.left)
                && same_key(entry.keys.right, keys.right)
                && entry.empty == node_empty(claim, index, entry.node)
        }
        None => false,
    }
}

#[derive(Clone, Copy)]
pub(crate) enum CheckState {
    Table,
    TableProgress(table::CheckState),
    Entries(usize),
    Accepted,
    Rejected,
}

fn check_step(scope: Scope<'_>, claim: &FamilyClaim, state: CheckState) -> CheckState {
    match state {
        CheckState::Table => {
            if claim.entries.is_empty() {
                return CheckState::Rejected;
            }
            if claim.entries.len() > scope.input.instructions.len() {
                return CheckState::Rejected;
            }
            if claim.table.is_some() {
                CheckState::TableProgress(table::CheckState::Initial)
            } else {
                CheckState::Entries(0)
            }
        }
        CheckState::TableProgress(progress) => {
            let Some(snapshot) = &claim.table else {
                return CheckState::Rejected;
            };
            match table::check_step(scope, snapshot, progress) {
                table::CheckState::Accepted => CheckState::Entries(0),
                table::CheckState::Rejected => CheckState::Rejected,
                next => CheckState::TableProgress(next),
            }
        }
        CheckState::Entries(index) => {
            let Some(&entry) = claim.entries.get(index) else {
                return CheckState::Rejected;
            };
            if !entry_valid(scope, claim, index, entry) {
                return CheckState::Rejected;
            }
            let next = index + 1;
            if next != claim.entries.len() {
                CheckState::Entries(next)
            } else if entry.instruction == scope.input.root {
                CheckState::Accepted
            } else {
                CheckState::Rejected
            }
        }
        CheckState::Accepted | CheckState::Rejected => state,
    }
}

/// Check the table snapshot, then validate one circuit entry per unit of budget.
pub(crate) fn check(
    scope: Scope<'_>,
    claim: &FamilyClaim,
    mut state: CheckState,
    mut budget: usize,
) -> CheckState {
    while budget > 0 {
        budget -= 1;
        state = check_step(scope, claim, state);
        match state {
            CheckState::Accepted | CheckState::Rejected => return state,
            _ => (),
        }
    }
    state
}

/// Skip the answer slot when an earlier checked entry certifies emptiness.
pub(crate) fn publication_size(claim: &FamilyClaim, id: FamilyId) -> usize {
    match claim.entries.get(id.0) {
        Some(entry) if entry.empty => 0,
        _ => 1,
    }
}

/// Observe ground pairs of the finite table and singleton formats.
pub(crate) fn ground_pair(claim: &FamilyClaim, id: FamilyId, index: usize) -> Option<Pair> {
    let Some(entry) = claim.entries.get(id.0) else {
        return None;
    };
    match entry.node {
        FamilyNode::Pair { left, right } if index == 0 => Some((left, right)),
        FamilyNode::Table(demand) => match &claim.table {
            Some(snapshot) => table::row_at(snapshot, demand, index),
            None => None,
        },
        _ => None,
    }
}
