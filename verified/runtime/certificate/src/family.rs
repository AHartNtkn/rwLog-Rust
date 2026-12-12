//! Exact family circuits over instruction-addressed subdemands.

use crate::machine::Input;
use crate::recurrence::{self, RecurrenceClaim};
use crate::source::{Instruction, SYMBOL};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FamilyId(pub usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilyNode {
    Empty,
    Pair { left: usize, right: usize },
    Recurrence(RecurrenceClaim),
    Union(FamilyId, FamilyId),
    Meet(FamilyId, FamilyId),
    Converse(FamilyId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClaimEntry {
    pub instruction: usize,
    pub node: FamilyNode,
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

fn entry_valid(input: &Input, entries: &[ClaimEntry], index: usize, entry: ClaimEntry) -> bool {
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
        ) => covers(entries, index, left, lhs) && covers(entries, index, right, rhs),
        (FamilyNode::Converse(child), Some(&Instruction::Conv { body })) => {
            covers(entries, index, child, body)
        }
        _ => false,
    }
}

/// Validate one entry per source instruction at most, with constant work at
/// each entry. The proposed storage is retained only after successful checking.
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
