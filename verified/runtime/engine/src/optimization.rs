//! Compile candidate families for demanded instructions. The gate checks
//! every entry against the same instructions before publication.

use rwlog_certificate::family::{column_keys, ClaimEntry, FamilyClaim, FamilyId, FamilyNode};
use rwlog_certificate::ground::{self, Scope, Seed};
use rwlog_certificate::machine::Input;
use rwlog_certificate::recurrence::RecurrenceClaim;
use rwlog_certificate::source::{Instruction, APPLICATION, SYMBOL};
use std::collections::HashMap;

use crate::table::Saturation;

enum Rule {
    Union(usize, usize),
    Meet(usize, usize),
    Join(usize, usize),
    Converse(usize),
    Alias(usize),
}

impl Rule {
    fn operands(&self) -> (usize, Option<usize>) {
        match *self {
            Self::Union(left, right) | Self::Meet(left, right) | Self::Join(left, right) => {
                (left, Some(right))
            }
            Self::Converse(child) | Self::Alias(child) => (child, None),
        }
    }

    fn assemble(
        self,
        table: &HashMap<usize, Option<FamilyId>>,
        entries: &[ClaimEntry],
    ) -> Option<FamilyNode> {
        let get = |instruction| table.get(&instruction).copied().flatten();
        match self {
            Self::Union(left, right) => Some(FamilyNode::Union(get(left)?, get(right)?)),
            Self::Meet(left, right) => Some(FamilyNode::Meet(get(left)?, get(right)?)),
            Self::Converse(body) => Some(FamilyNode::Converse(get(body)?)),
            Self::Alias(body) => Some(FamilyNode::Alias(get(body)?)),
            Self::Join(left, right) => {
                let left = get(left)?;
                let right = get(right)?;
                let key = entries[left.0].keys.right.or(entries[right.0].keys.left)?;
                Some(FamilyNode::Join { left, right, key })
            }
        }
    }
}

enum Work {
    Demand(usize),
    Assemble(usize, Rule),
}

pub(crate) fn propose(scope: Scope<'_>) -> Option<FamilyClaim> {
    let input = scope.input;
    let mut pending = vec![Work::Demand(input.root)];
    // An occupied entry without a family marks an active dependency. A cyclic
    // component needs a backend certificate before it can close.
    let mut demands: HashMap<usize, Option<FamilyId>> = HashMap::new();
    let mut entries = Vec::new();
    let mut saturation: Option<Saturation> = None;
    while let Some(work) = pending.pop() {
        let (instruction, node) = match work {
            Work::Assemble(instruction, rule) => {
                if demands.get(&instruction).is_some_and(Option::is_some) {
                    continue;
                }
                let node = if saturation
                    .as_ref()
                    .is_some_and(|run| run.contains_demand(instruction))
                {
                    FamilyNode::Table(instruction)
                } else if let Some(node) = rule.assemble(&demands, &entries) {
                    node
                } else {
                    // A composition with several possible separator keys
                    // uses the same indexed closure as a recursive demand.
                    solve_table(&mut saturation, scope, instruction)?
                };
                (instruction, node)
            }
            Work::Demand(instruction) => {
                if demands.get(&instruction).is_some_and(Option::is_some) {
                    continue;
                }
                if saturation
                    .as_ref()
                    .is_some_and(|run| run.contains_demand(instruction))
                {
                    let node = FamilyNode::Table(instruction);
                    add_family(&mut demands, &mut entries, instruction, node)?;
                    continue;
                }
                if demands.contains_key(&instruction) {
                    let node = solve_table(&mut saturation, scope, instruction)?;
                    add_family(&mut demands, &mut entries, instruction, node)?;
                    continue;
                }
                demands.insert(instruction, None);
                let expression = *input.instructions.get(instruction)?;
                let rule = match expression {
                    Instruction::Or { left, right } => Some(Rule::Union(left, right)),
                    Instruction::And { left, right } => Some(Rule::Meet(left, right)),
                    Instruction::Seq { left, right } => Some(Rule::Join(left, right)),
                    Instruction::Conv { body } => Some(Rule::Converse(body)),
                    _ => None,
                };
                if let Some(rule) = rule {
                    schedule(&mut pending, instruction, rule);
                    continue;
                }
                let node = match expression {
                    Instruction::Zero => FamilyNode::Empty,
                    Instruction::Span { .. } => match ground::seed(scope, instruction) {
                        Seed::Pair(left, right) => FamilyNode::Pair { left, right },
                        Seed::Empty => FamilyNode::Empty,
                        Seed::Unsupported => return None,
                    },
                    Instruction::Call { definition } => {
                        if let Some(claim) = recurrence(input, definition) {
                            FamilyNode::Recurrence(claim)
                        } else {
                            schedule(
                                &mut pending,
                                instruction,
                                Rule::Alias(*input.bodies.get(definition)?),
                            );
                            continue;
                        }
                    }
                    _ => return None,
                };
                (instruction, node)
            }
        };
        add_family(&mut demands, &mut entries, instruction, node)?;
    }
    // The family checker takes the final circuit entry as its root.
    if demands.get(&input.root).copied().flatten()?.0 + 1 != entries.len() {
        return None;
    }
    Some(FamilyClaim {
        entries,
        table: saturation.map(Saturation::certificate),
    })
}

fn solve_table(
    saturation: &mut Option<Saturation>,
    scope: Scope<'_>,
    instruction: usize,
) -> Option<FamilyNode> {
    let run = saturation.get_or_insert_with(|| {
        let size = scope.input.instructions.len();
        Saturation::new(size, size.saturating_mul(128))
    });
    run.solve(scope, instruction)
        .ok()?
        .then_some(FamilyNode::Table(instruction))
}

fn add_family(
    demands: &mut HashMap<usize, Option<FamilyId>>,
    entries: &mut Vec<ClaimEntry>,
    instruction: usize,
    node: FamilyNode,
) -> Option<()> {
    let keys = column_keys(entries, node)?;
    demands.insert(instruction, Some(FamilyId(entries.len())));
    entries.push(ClaimEntry {
        instruction,
        node,
        keys,
    });
    Some(())
}

fn schedule(pending: &mut Vec<Work>, instruction: usize, rule: Rule) {
    let (first, second) = rule.operands();
    pending.push(Work::Assemble(instruction, rule));
    if let Some(second) = second {
        pending.push(Work::Demand(second));
    }
    pending.push(Work::Demand(first));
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
