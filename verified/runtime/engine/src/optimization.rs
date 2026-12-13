//! Compile candidate families for demanded instructions. The gate checks
//! every entry against the same instructions before publication.

use rwlog_certificate::family::{column_keys, ClaimEntry, FamilyClaim, FamilyId, FamilyNode};
use rwlog_certificate::ground::{self, Scope, Seed};
use rwlog_certificate::machine::Input;
use rwlog_certificate::query::Offer;
use rwlog_certificate::recurrence::RecurrenceClaim;
use rwlog_certificate::source::{Instruction, APPLICATION, SYMBOL};
use rwlog_certificate::table::{DemandKey, TableClaim};
use std::collections::HashMap;
use std::task::Poll;

use crate::table::{Progress, Saturation, TableExport};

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

    fn absorbs_empty(&self) -> bool {
        matches!(self, Self::Meet(..) | Self::Join(..))
    }

    fn assemble(&self, optimizer: &Optimizer) -> Option<FamilyNode> {
        let get = |instruction| optimizer.family_at(instruction);
        match *self {
            Self::Union(left, right) => Some(FamilyNode::Union(get(left)?, get(right)?)),
            Self::Meet(left, right) => Some(FamilyNode::Meet(get(left)?, get(right)?)),
            Self::Converse(body) => Some(FamilyNode::Converse(get(body)?)),
            Self::Alias(body) => Some(FamilyNode::Alias(get(body)?)),
            Self::Join(left, right) => {
                let left = get(left)?;
                let right = get(right)?;
                let entries = &optimizer.entries;
                let key = entries[left.0].keys.right.or(entries[right.0].keys.left);
                if key.is_none()
                    && !(optimizer.span_valued[left.0] && optimizer.span_valued[right.0])
                {
                    return None;
                }
                Some(FamilyNode::Join { left, right, key })
            }
        }
    }
}

enum Work {
    Demand(usize),
    Circuit(usize),
    Assemble(usize, Rule),
    NextOperand {
        first: usize,
        second: usize,
        absorbs_empty: bool,
    },
}

enum DemandState {
    Active { tried_table: bool },
    Unsupported,
    Ready(FamilyId),
}

enum TableFallback {
    Circuit,
    Operands(Rule),
    Unsupported,
}

enum Export {
    Exact(TableExport),
    Partial(TableExport),
}

pub(crate) struct Optimizer {
    pending: Vec<Work>,
    demands: HashMap<usize, DemandState>,
    entries: Vec<ClaimEntry>,
    span_valued: Vec<bool>,
    saturation: Option<Saturation>,
    awaiting_table: Option<(usize, TableFallback)>,
    probing_circuit: bool,
    export: Option<Export>,
}

impl Optimizer {
    pub(crate) fn new(root: usize) -> Self {
        Self {
            pending: vec![Work::Demand(root)],
            demands: HashMap::new(),
            entries: Vec::new(),
            span_valued: Vec::new(),
            saturation: None,
            awaiting_table: None,
            probing_circuit: false,
            export: None,
        }
    }

    pub(crate) fn poll(&mut self, scope: Scope<'_>, work: usize) -> Poll<Option<Offer>> {
        for _ in 0..work {
            if let Some(export) = &mut self.export {
                match export {
                    Export::Exact(export) => {
                        if let Some(table) = export.tick() {
                            return Poll::Ready(
                                self.finish(scope.input.root, Some(table)).map(Offer::Exact),
                            );
                        }
                    }
                    Export::Partial(export) => {
                        if let Some(table) = export.tick() {
                            self.export = None;
                            return Poll::Ready(Some(Offer::Partial(table)));
                        }
                    }
                }
                continue;
            }
            match self.tick(scope) {
                Some(Some(preview)) => return Poll::Ready(Some(Offer::Partial(preview))),
                Some(None) => (),
                None if self.probing_circuit => {
                    self.resume_table(scope.input.root);
                    continue;
                }
                None => return Poll::Ready(None),
            }
            if self.pending.is_empty() && self.awaiting_table.is_none() {
                if self.probing_circuit {
                    let claim = self.finish(scope.input.root, None);
                    self.resume_table(scope.input.root);
                    if let Some(claim) = claim {
                        return Poll::Ready(Some(Offer::Exact(claim)));
                    }
                    continue;
                }
                if let Some(saturation) = self.saturation.take() {
                    self.export = Some(Export::Exact(saturation.export()));
                } else {
                    return Poll::Ready(self.finish(scope.input.root, None).map(Offer::Exact));
                }
            }
        }
        Poll::Pending
    }

    fn resume_table(&mut self, root: usize) {
        self.probing_circuit = false;
        self.pending.clear();
        self.entries.clear();
        self.span_valued.clear();
        self.demands.clear();
        self.demands
            .insert(root, DemandState::Active { tried_table: true });
        self.awaiting_table = Some((root, TableFallback::Circuit));
    }

    fn finish(&mut self, root: usize, table: Option<TableClaim>) -> Option<FamilyClaim> {
        // The family checker takes the final circuit entry as its root.
        let root = self.family_at(root)?;
        if root.0 + 1 != self.entries.len() {
            return None;
        }
        Some(FamilyClaim::new(std::mem::take(&mut self.entries), table))
    }

    fn tick(&mut self, scope: Scope<'_>) -> Option<Option<TableClaim>> {
        let input = scope.input;
        if let Some((instruction, fallback)) = self.awaiting_table.take() {
            match self.saturation.as_mut()?.tick(scope) {
                Some(Progress::Pending) => self.awaiting_table = Some((instruction, fallback)),
                Some(Progress::Preview(snapshot, alternative)) => {
                    if alternative && matches!(fallback, TableFallback::Circuit) {
                        // Keep the table available if the circuit cannot settle the query.
                        self.probing_circuit = true;
                        self.pending.push(Work::Circuit(instruction));
                    } else {
                        self.awaiting_table = Some((instruction, fallback));
                    }
                    return Some(Some(snapshot));
                }
                Some(Progress::Closed) => {
                    self.add_family(input, instruction, FamilyNode::Table(instruction), None)?;
                }
                Some(Progress::Blocked(partial)) => {
                    self.fallback(scope, instruction, fallback, partial)
                }
                None => self.fallback(scope, instruction, fallback, None),
            }
            return Some(None);
        }
        self.compile(scope).map(|()| None)
    }

    fn compile(&mut self, scope: Scope<'_>) -> Option<()> {
        let input = scope.input;
        let work = self.pending.pop()?;
        let from_table = matches!(work, Work::Circuit(_));
        let (instruction, node) = match work {
            Work::NextOperand {
                first,
                second,
                absorbs_empty,
            } => {
                if !absorbs_empty || self.empty_family(first).is_none() {
                    self.pending.push(Work::Demand(second));
                }
                return Some(());
            }
            Work::Assemble(instruction, rule) => {
                if self.family_at(instruction).is_some() {
                    return Some(());
                }
                let (left, right) = rule.operands();
                if rule.absorbs_empty() {
                    if let Some(child) = self
                        .empty_family(left)
                        .or_else(|| right.and_then(|demand| self.empty_family(demand)))
                    {
                        return self.add_family(input, instruction, FamilyNode::Empty, Some(child));
                    }
                }
                let node = if self.has_table(instruction) {
                    FamilyNode::Table(instruction)
                } else if let Some(node) = rule.assemble(self) {
                    node
                } else {
                    self.demands.insert(instruction, DemandState::Unsupported);
                    return Some(());
                };
                (instruction, node)
            }
            Work::Demand(instruction) | Work::Circuit(instruction) => {
                if !from_table {
                    if self.has_table(instruction) && self.family_at(instruction).is_none() {
                        return self.add_family(
                            input,
                            instruction,
                            FamilyNode::Table(instruction),
                            None,
                        );
                    }
                    match self.demands.get(&instruction) {
                        Some(DemandState::Active { tried_table: false }) => {
                            if self.probing_circuit {
                                self.demands.insert(instruction, DemandState::Unsupported);
                                return Some(());
                            }
                            return self.request_table(instruction, TableFallback::Unsupported);
                        }
                        Some(_) => return Some(()),
                        None => (),
                    }
                    if instruction == input.root {
                        return self.request_table(instruction, TableFallback::Circuit);
                    }
                    self.demands
                        .insert(instruction, DemandState::Active { tried_table: false });
                }
                let expression = *input.instructions.get(instruction)?;
                let rule = match expression {
                    Instruction::Or { left, right } => Some(Rule::Union(left, right)),
                    Instruction::And { left, right } => Some(Rule::Meet(left, right)),
                    Instruction::Seq { left, right } if !from_table && !self.probing_circuit => {
                        return self.request_table(
                            instruction,
                            TableFallback::Operands(Rule::Join(left, right)),
                        );
                    }
                    Instruction::Seq { left, right } => Some(Rule::Join(left, right)),
                    Instruction::Conv { body } => Some(Rule::Converse(body)),
                    _ => None,
                };
                if let Some(rule) = rule {
                    self.schedule(scope, instruction, rule);
                    return Some(());
                }
                let node = match expression {
                    Instruction::Zero => FamilyNode::Empty,
                    Instruction::Span { .. } => match ground::seed(scope, instruction) {
                        Seed::Pair(left, right) => FamilyNode::Pair { left, right },
                        Seed::Empty => FamilyNode::Empty,
                        Seed::Unsupported => FamilyNode::Span(instruction),
                    },
                    Instruction::Call { definition } => {
                        if let Some((claim, zero_term)) = recurrence(input, definition) {
                            FamilyNode::Recurrence(claim, zero_term)
                        } else {
                            self.schedule(
                                scope,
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
        self.add_family(input, instruction, node, None)
    }

    fn has_table(&self, instruction: usize) -> bool {
        self.saturation
            .as_ref()
            .is_some_and(|run| run.contains_demand(DemandKey::unbound(instruction)))
    }

    fn request_table(&mut self, instruction: usize, fallback: TableFallback) -> Option<()> {
        let run = self.saturation.get_or_insert_with(Saturation::new);
        run.request(
            DemandKey::unbound(instruction),
            matches!(fallback, TableFallback::Circuit),
        )?;
        self.demands
            .insert(instruction, DemandState::Active { tried_table: true });
        self.awaiting_table = Some((instruction, fallback));
        Some(())
    }

    fn fallback(
        &mut self,
        scope: Scope<'_>,
        instruction: usize,
        fallback: TableFallback,
        partial: Option<TableExport>,
    ) {
        match fallback {
            TableFallback::Circuit => {
                self.saturation = None;
                self.export = partial.map(Export::Partial);
                self.pending.push(Work::Circuit(instruction));
            }
            TableFallback::Operands(rule) => self.schedule(scope, instruction, rule),
            TableFallback::Unsupported => {
                self.demands.insert(instruction, DemandState::Unsupported);
            }
        }
    }

    fn family_at(&self, instruction: usize) -> Option<FamilyId> {
        match self.demands.get(&instruction)? {
            DemandState::Ready(id) => Some(*id),
            _ => None,
        }
    }

    fn empty_family(&self, instruction: usize) -> Option<FamilyId> {
        let id = self.family_at(instruction)?;
        self.entries[id.0].empty.then_some(id)
    }

    fn add_family(
        &mut self,
        input: &Input,
        instruction: usize,
        node: FamilyNode,
        empty_from: Option<FamilyId>,
    ) -> Option<()> {
        let keys = column_keys(input, &self.entries, node)?;
        let empty = match node {
            FamilyNode::Empty => true,
            FamilyNode::Alias(child) | FamilyNode::Converse(child) => self.entries[child.0].empty,
            FamilyNode::Table(demand) => self
                .saturation
                .as_ref()?
                .is_empty(DemandKey::unbound(demand)),
            _ => false,
        };
        let id = FamilyId(self.entries.len());
        let span_valued = match node {
            FamilyNode::Span(_) | FamilyNode::Pair { .. } => true,
            FamilyNode::Alias(child) | FamilyNode::Converse(child) => self.span_valued[child.0],
            FamilyNode::Meet(left, right) | FamilyNode::Join { left, right, .. } => {
                self.span_valued[left.0] && self.span_valued[right.0]
            }
            _ => false,
        };
        self.span_valued.push(span_valued);
        self.demands.insert(instruction, DemandState::Ready(id));
        self.entries.push(ClaimEntry {
            instruction,
            node,
            keys,
            empty_from,
            empty,
        });
        Some(())
    }

    fn schedule(&mut self, scope: Scope<'_>, instruction: usize, rule: Rule) {
        let (mut first, mut second) = rule.operands();
        let absorbs_empty = rule.absorbs_empty();
        if let Some(other) = second {
            if absorbs_empty
                && (self.empty_family(other).is_some()
                    || matches!(scope.input.instructions.get(other), Some(Instruction::Zero))
                    || matches!(ground::seed(scope, other), Seed::Empty))
            {
                second = Some(first);
                first = other;
            }
        }
        self.pending.push(Work::Assemble(instruction, rule));
        if let Some(second) = second {
            self.pending.push(Work::NextOperand {
                first,
                second,
                absorbs_empty,
            });
        }
        self.pending.push(Work::Demand(first));
    }
}

fn symbol(input: &Input, handle: usize) -> Option<usize> {
    match input.terms.get(handle)? {
        &(SYMBOL, symbol, 0) => Some(symbol),
        _ => None,
    }
}

fn recurrence(input: &Input, definition: usize) -> Option<(RecurrenceClaim, usize)> {
    let Instruction::Or {
        left: seed,
        right: step,
    } = *input.instructions.get(*input.bodies.get(definition)?)?
    else {
        return None;
    };
    let Instruction::Span {
        left: zero_term, ..
    } = *input.instructions.get(seed)?
    else {
        return None;
    };
    let Instruction::Seq { right: edge, .. } = *input.instructions.get(step)? else {
        return None;
    };
    let Instruction::Span { right: edge, .. } = *input.instructions.get(edge)? else {
        return None;
    };
    let zero = symbol(input, zero_term)?;
    let (APPLICATION, constructor, _) = *input.terms.get(edge)? else {
        return None;
    };
    let successor = symbol(input, constructor)?;
    Some((RecurrenceClaim { zero, successor }, zero_term))
}
