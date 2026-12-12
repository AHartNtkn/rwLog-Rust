//! Exact family circuits over instruction-addressed subdemands.

use crate::machine::Input;
use crate::recurrence::{self, RecurrenceClaim};
use crate::source::{Instruction, SYMBOL};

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
    Recurrence(RecurrenceClaim),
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
}

/// The final entry must cover the query. Links refer to earlier entries.
pub struct FamilyClaim {
    pub entries: Vec<ClaimEntry>,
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

fn symbol(input: &Input, id: usize, expected: usize) -> bool {
    match input.terms.get(id) {
        Some(&(tag, symbol, tail)) => tag == SYMBOL && symbol == expected && tail == 0,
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

/// Infer valid keys from the operand families. The join uses one checked
/// key from either side, so it stores a product of two restrictions without
/// enumerating either input relation.
pub fn column_keys(entries: &[ClaimEntry], node: FamilyNode) -> Option<ColumnKeys> {
    match node {
        FamilyNode::Empty => Some(ColumnKeys {
            left: None,
            right: None,
        }),
        FamilyNode::Pair { left, right } => Some(ColumnKeys {
            left: Some(left),
            right: Some(right),
        }),
        FamilyNode::Recurrence(claim) => Some(ColumnKeys {
            left: Some(claim.zero),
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

fn source_valid(input: &Input, entries: &[ClaimEntry], index: usize, entry: ClaimEntry) -> bool {
    match (entry.node, input.instructions.get(entry.instruction)) {
        (FamilyNode::Empty, Some(&Instruction::Zero)) => true,
        (FamilyNode::Recurrence(claim), _) => recurrence::check(input, entry.instruction, claim),
        (
            FamilyNode::Pair { left, right },
            Some(&Instruction::Span {
                left: lhs,
                right: rhs,
                guards,
            }),
        ) => {
            guards.first == guards.end
                && guards.end <= input.guards.len()
                && symbol(input, lhs, left)
                && symbol(input, rhs, right)
        }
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

fn entry_valid(input: &Input, entries: &[ClaimEntry], index: usize, entry: ClaimEntry) -> bool {
    if !source_valid(input, entries, index, entry) {
        return false;
    }
    match column_keys(entries, entry.node) {
        Some(keys) => {
            same_key(entry.keys.left, keys.left) && same_key(entry.keys.right, keys.right)
        }
        None => false,
    }
}

/// Validate a source-sized circuit, using one indexed check per operand.
/// The proposed storage is retained only after successful checking.
pub(crate) fn check(input: &Input, entries: &[ClaimEntry]) -> bool {
    if entries.len() > input.instructions.len() {
        return false;
    }
    let mut index = 0;
    let mut last = None;
    while let Some(&entry) = entries.get(index) {
        if !entry_valid(input, entries, index, entry) {
            return false;
        }
        last = Some(entry.instruction);
        index += 1;
    }
    match last {
        Some(instruction) => instruction == input.root,
        None => false,
    }
}
