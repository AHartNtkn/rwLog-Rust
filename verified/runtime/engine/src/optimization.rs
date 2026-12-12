//! Compile candidate families for demanded instructions. The gate checks
//! every entry against the same instructions before publication.

use rwlog_certificate::family::{column_keys, ClaimEntry, FamilyClaim, FamilyId, FamilyNode};
use rwlog_certificate::ground::{self, Scope, Seed};
use rwlog_certificate::machine::Input;
use rwlog_certificate::recurrence::RecurrenceClaim;
use rwlog_certificate::source::{Instruction, APPLICATION, SYMBOL};
use rwlog_certificate::table::TableClaim;
use std::collections::HashMap;
use std::task::Poll;

use crate::table::{Saturation, TableExport};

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

pub(crate) struct Optimizer {
    pending: Vec<Work>,
    // An occupied entry without a family marks an active dependency.
    demands: HashMap<usize, Option<FamilyId>>,
    entries: Vec<ClaimEntry>,
    saturation: Option<Saturation>,
    awaiting_table: Option<usize>,
    export: Option<TableExport>,
}

impl Optimizer {
    pub(crate) fn new(root: usize) -> Self {
        Self {
            pending: vec![Work::Demand(root)],
            demands: HashMap::new(),
            entries: Vec::new(),
            saturation: None,
            awaiting_table: None,
            export: None,
        }
    }

    pub(crate) fn poll(&mut self, scope: Scope<'_>, work: usize) -> Poll<Option<FamilyClaim>> {
        for _ in 0..work {
            if let Some(export) = &mut self.export {
                if let Some(table) = export.tick() {
                    return Poll::Ready(self.finish(scope.input.root, Some(table)));
                }
                continue;
            }
            if self.tick(scope).is_none() {
                return Poll::Ready(None);
            }
            if self.pending.is_empty() && self.awaiting_table.is_none() {
                if let Some(saturation) = self.saturation.take() {
                    self.export = Some(saturation.export());
                } else {
                    return Poll::Ready(self.finish(scope.input.root, None));
                }
            }
        }
        Poll::Pending
    }

    fn finish(&mut self, root: usize, table: Option<TableClaim>) -> Option<FamilyClaim> {
        // The family checker takes the final circuit entry as its root.
        if self.demands.get(&root).copied().flatten()?.0 + 1 != self.entries.len() {
            return None;
        }
        Some(FamilyClaim {
            entries: std::mem::take(&mut self.entries),
            table,
        })
    }

    fn tick(&mut self, scope: Scope<'_>) -> Option<()> {
        if let Some(instruction) = self.awaiting_table {
            if self.saturation.as_mut()?.tick(scope)? {
                self.awaiting_table = None;
                self.add_family(instruction, FamilyNode::Table(instruction))?;
            }
            return Some(());
        }
        let input = scope.input;
        let (instruction, node) = match self.pending.pop()? {
            Work::Assemble(instruction, rule) => {
                if self.demands.get(&instruction).is_some_and(Option::is_some) {
                    return Some(());
                }
                let node = if self.has_table(instruction) {
                    FamilyNode::Table(instruction)
                } else if let Some(node) = rule.assemble(&self.demands, &self.entries) {
                    node
                } else {
                    return self.request_table(input, instruction);
                };
                (instruction, node)
            }
            Work::Demand(instruction) => {
                if self.demands.get(&instruction).is_some_and(Option::is_some) {
                    return Some(());
                }
                if self.has_table(instruction) {
                    return self.add_family(instruction, FamilyNode::Table(instruction));
                }
                if self.demands.contains_key(&instruction) {
                    return self.request_table(input, instruction);
                }
                self.demands.insert(instruction, None);
                let expression = *input.instructions.get(instruction)?;
                let rule = match expression {
                    Instruction::Or { left, right } => Some(Rule::Union(left, right)),
                    Instruction::And { left, right } => Some(Rule::Meet(left, right)),
                    Instruction::Seq { left, right } => Some(Rule::Join(left, right)),
                    Instruction::Conv { body } => Some(Rule::Converse(body)),
                    _ => None,
                };
                if let Some(rule) = rule {
                    schedule(&mut self.pending, instruction, rule);
                    return Some(());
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
                                &mut self.pending,
                                instruction,
                                Rule::Alias(*input.bodies.get(definition)?),
                            );
                            return Some(());
                        }
                    }
                    _ => return None,
                };
                (instruction, node)
            }
        };
        self.add_family(instruction, node)
    }

    fn has_table(&self, instruction: usize) -> bool {
        self.saturation
            .as_ref()
            .is_some_and(|run| run.contains_demand(instruction))
    }

    fn request_table(&mut self, input: &Input, instruction: usize) -> Option<()> {
        let run = self
            .saturation
            .get_or_insert_with(|| Saturation::new(input.instructions.len()));
        run.request(instruction);
        self.awaiting_table = Some(instruction);
        Some(())
    }

    fn add_family(&mut self, instruction: usize, node: FamilyNode) -> Option<()> {
        let keys = column_keys(&self.entries, node)?;
        self.demands
            .insert(instruction, Some(FamilyId(self.entries.len())));
        self.entries.push(ClaimEntry {
            instruction,
            node,
            keys,
        });
        Some(())
    }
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
