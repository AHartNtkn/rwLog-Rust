//! Compile candidate families for demanded instructions. The gate checks
//! every entry against the same instructions before publication.

use rwlog_certificate::family::{ClaimEntry, FamilyClaim, FamilyId, FamilyNode};
use rwlog_certificate::machine::Input;
use rwlog_certificate::recurrence::RecurrenceClaim;
use rwlog_certificate::source::{Instruction, APPLICATION, SYMBOL};
use std::collections::HashMap;

pub(crate) fn propose(input: &Input) -> Option<FamilyClaim> {
    let mut work = vec![(input.root, false)];
    let mut families = HashMap::new();
    let mut entries = Vec::new();
    while let Some((instruction, children_ready)) = work.pop() {
        if families.contains_key(&instruction) {
            continue;
        }
        let expression = *input.instructions.get(instruction)?;
        if !children_ready {
            match expression {
                Instruction::Or { left, right } | Instruction::And { left, right } => {
                    if left >= instruction || right >= instruction {
                        return None;
                    }
                    work.push((instruction, true));
                    work.push((right, false));
                    work.push((left, false));
                    continue;
                }
                Instruction::Conv { body } => {
                    if body >= instruction {
                        return None;
                    }
                    work.push((instruction, true));
                    work.push((body, false));
                    continue;
                }
                _ => (),
            }
        }
        let node = match expression {
            Instruction::Zero => FamilyNode::Empty,
            Instruction::Span {
                left,
                right,
                guards,
            } if guards.first == guards.end => FamilyNode::Pair {
                left: symbol(input, left)?,
                right: symbol(input, right)?,
            },
            Instruction::Call { definition } => {
                FamilyNode::Recurrence(recurrence(input, definition)?)
            }
            Instruction::Or { left, right } => {
                FamilyNode::Union(*families.get(&left)?, *families.get(&right)?)
            }
            Instruction::And { left, right } => {
                FamilyNode::Meet(*families.get(&left)?, *families.get(&right)?)
            }
            Instruction::Conv { body } => FamilyNode::Converse(*families.get(&body)?),
            Instruction::Span { .. } | Instruction::Seq { .. } => return None,
        };
        families.insert(instruction, FamilyId(entries.len()));
        entries.push(ClaimEntry { instruction, node });
    }
    Some(FamilyClaim { entries })
}

fn symbol(input: &Input, handle: usize) -> Option<usize> {
    match input.terms.get(handle)? {
        &(SYMBOL, symbol, 0) => Some(symbol),
        _ => None,
    }
}

fn recurrence(input: &Input, definition: usize) -> Option<RecurrenceClaim> {
    let Instruction::Or {
        left: seed,
        right: step,
    } = *input.instructions.get(*input.bodies.get(definition)?)?
    else {
        return None;
    };
    let Instruction::Span { left: seed, .. } = *input.instructions.get(seed)? else {
        return None;
    };
    let Instruction::Seq { right: edge, .. } = *input.instructions.get(step)? else {
        return None;
    };
    let Instruction::Span { right: edge, .. } = *input.instructions.get(edge)? else {
        return None;
    };
    let zero = symbol(input, seed)?;
    let (APPLICATION, constructor, _) = *input.terms.get(edge)? else {
        return None;
    };
    let successor = symbol(input, constructor)?;
    Some(RecurrenceClaim { zero, successor })
}
