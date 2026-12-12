//! Reference span fusion and substitution receipts from the shared solved readback.

use super::{append_checked, at, insert, Answer, AnswerError, AnswerJob, Draft, Phase, Reifier};
use rwlog_certificate::{refutation, rows, Image, ImageReason};
use rwlog_graph::Arena;
use rwlog_term::{Equation, Node, TermId};
use std::collections::HashMap;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpanOperation {
    Meet,
    Compose,
}

fn span(row: &Answer) -> Result<rows::Span<'_>, AnswerError> {
    let [(0, left), (1, right)] = row.columns.as_slice() else {
        return Err(AnswerError::Malformed);
    };
    Ok(rows::Span {
        left: *left,
        right: *right,
        guards: &row.constraints,
    })
}

impl SpanOperation {
    /// The physical scopes used by the shared unifier. Premise-local slots of
    /// the right operand start at `left.width`.
    pub fn equations(
        self,
        left: &Answer,
        right: &Answer,
    ) -> Result<[Option<Equation>; 2], AnswerError> {
        let offset = left.width;
        Ok(self.refutation_equations(left, right)?.map(|equation| {
            equation.map(|pair| (at(pair.left.term, 0), at(pair.right.term, offset)))
        }))
    }

    /// Read the original endpoints in the independent scopes used by the checker.
    pub fn refutation_equations(
        self,
        left: &Answer,
        right: &Answer,
    ) -> Result<[Option<refutation::Equation>; 2], AnswerError> {
        let left = span(left)?;
        let right = span(right)?;
        Ok(refutation::span_equations(
            self == Self::Meet,
            left.left,
            left.right,
            right.left,
            right.right,
        ))
    }
}

pub(crate) struct Premises {
    operation: SpanOperation,
    left: Arc<Answer>,
    right: Arc<Answer>,
}

impl Premises {
    pub(crate) fn left_width(&self) -> usize {
        self.left.width
    }
}

pub(crate) struct Select {
    premises: Premises,
    draft: Draft,
    left_guard: usize,
    right_guard: usize,
}

impl Select {
    pub(crate) fn step(mut self) -> Result<Phase, AnswerError> {
        if let Some(&term) = self.premises.left.constraints.get(self.left_guard) {
            append_checked(&mut self.draft.terms.constraints, at(term, 0))?;
            self.left_guard += 1;
        } else if let Some(&term) = self.premises.right.constraints.get(self.right_guard) {
            append_checked(
                &mut self.draft.terms.constraints,
                at(term, self.premises.left.width),
            )?;
            self.right_guard += 1;
        } else {
            self.draft.terms.fusion = Some(self.premises);
            return Ok(self.draft.next());
        }
        Ok(Phase::Fusion(self))
    }
}

pub struct SpanFusion(AnswerJob);

pub enum FusionStep {
    Pending(SpanFusion),
    Ready(FusionAnswer),
    Refuted(rwlog_term::evidence::Refutation),
}

impl SpanFusion {
    pub fn new(
        operation: SpanOperation,
        left: Arc<Answer>,
        right: Arc<Answer>,
    ) -> Result<Self, AnswerError> {
        let offset = left.width;
        let mut draft = Draft {
            width: offset
                .checked_add(right.width)
                .ok_or(AnswerError::Capacity)?,
            ..Default::default()
        };
        let first = span(&left)?.left;
        let end = match operation {
            SpanOperation::Meet => at(span(&left)?.right, 0),
            SpanOperation::Compose => at(span(&right)?.right, offset),
        };
        append_checked(&mut draft.terms.columns, (0, at(first, 0)))?;
        append_checked(&mut draft.terms.columns, (1, end))?;
        for equation in operation.equations(&left, &right)?.into_iter().flatten() {
            append_checked(&mut draft.equations, equation)?;
        }
        Ok(Self(AnswerJob {
            phase: Phase::Fusion(Select {
                premises: Premises {
                    operation,
                    left,
                    right,
                },
                draft,
                left_guard: 0,
                right_guard: 0,
            }),
        }))
    }

    pub fn step(self, arena: &mut Arena) -> Result<FusionStep, AnswerError> {
        match self.0.run_step(arena)? {
            super::JobRun::Pending(job) => Ok(FusionStep::Pending(Self(job))),
            super::JobRun::Refuted(proof) => Ok(FusionStep::Refuted(proof)),
            super::JobRun::Ready(None) => Err(AnswerError::Malformed),
            super::JobRun::Ready(Some(solved)) => {
                let receipt = solved.fusion.ok_or(AnswerError::Malformed)?;
                Ok(FusionStep::Ready(FusionAnswer {
                    row: solved.row,
                    receipt,
                }))
            }
        }
    }
}

pub struct FusionAnswer {
    pub row: Answer,
    receipt: Receipt,
}

impl FusionAnswer {
    /// The original (premise, local slot) of each free result representative.
    /// Some representatives occur only in the existential middle witness.
    pub fn representatives(&self) -> impl Iterator<Item = (usize, (usize, usize))> + '_ {
        self.receipt.renamed.iter().map(|(&source, &result)| {
            let scope = if source < self.receipt.right_offset {
                (0, source)
            } else {
                (1, source - self.receipt.right_offset)
            };
            (result, scope)
        })
    }

    /// Check the proposed images before the reference lane retains the row.
    /// An accepted receipt establishes inclusion and exact guard coverage.
    pub fn check(
        &self,
        nodes: &[Node],
        operation: SpanOperation,
        left: &Answer,
        right: &Answer,
    ) -> bool {
        let (Ok(left), Ok(right), Ok(output)) = (span(left), span(right), span(&self.row)) else {
            return false;
        };
        let left_images = self.receipt.left.as_images();
        let right_images = self.receipt.right.as_images();
        if !rows::check_guard_coverage(
            output,
            left_images.guards,
            right_images.guards,
            &self.receipt.guard_backlinks,
        ) {
            return false;
        }
        match (operation, self.receipt.middle) {
            (SpanOperation::Meet, None) => {
                rows::check_intersection(nodes, left, right, output, left_images, right_images)
            }
            (SpanOperation::Compose, Some(middle)) => rows::check_composition(
                nodes,
                left,
                right,
                output,
                middle,
                left_images,
                right_images,
            ),
            _ => false,
        }
    }
}

pub(crate) struct Receipt {
    left: Images,
    right: Images,
    middle: Option<TermId>,
    guard_backlinks: Vec<rows::GuardBacklink>,
    renamed: HashMap<usize, usize>,
    right_offset: usize,
}

#[derive(Default)]
struct Images {
    slots: Vec<TermId>,
    tape: Vec<Image>,
    endpoints: [usize; 2],
    guards: Vec<rows::GuardImage>,
}

impl Images {
    fn as_images(&self) -> rows::RowImages<'_> {
        rows::RowImages {
            slots: &self.slots,
            images: &self.tape,
            left: self.endpoints[0],
            right: self.endpoints[1],
            guards: &self.guards,
        }
    }
}

#[derive(Default)]
struct GuardCoverage {
    positions: HashMap<TermId, usize>,
    backlinks: Vec<rows::GuardBacklink>,
}

impl GuardCoverage {
    fn link(
        &mut self,
        guard: TermId,
        right: bool,
        premise_guard: usize,
    ) -> Result<usize, AnswerError> {
        let position = *self.positions.get(&guard).ok_or(AnswerError::Malformed)?;
        // Both readback and witness collection visit left guards then right
        // guards. First occurrences appear in result order; repeats use
        // the first occurrence's backlink.
        if position == self.backlinks.len() {
            append_checked(
                &mut self.backlinks,
                rows::GuardBacklink {
                    right,
                    premise_guard,
                },
            )?;
        } else if position > self.backlinks.len() {
            return Err(AnswerError::Malformed);
        }
        Ok(position)
    }
}

/// Build one topological image tape per premise. All output handles come from
/// the reifier's memo after it has processed the current root in the same scope
/// used to read the actual output row.
#[derive(Default)]
struct ImageBuilder {
    images: Images,
    positions: HashMap<TermId, usize>,
    pending: Vec<TermId>,
    root: usize,
}

impl ImageBuilder {
    fn step(
        &mut self,
        arena: &mut Arena,
        reifier: &mut Reifier,
        premise: &Answer,
        offset: usize,
        right: bool,
        guard_coverage: &mut GuardCoverage,
    ) -> Result<bool, AnswerError> {
        let root = match self.root {
            0 | 1 => premise.columns[self.root].1,
            index => match premise.constraints.get(index - 2) {
                Some(&guard) => guard,
                None => return Ok(true),
            },
        };
        if let Some(&image) = self.positions.get(&root) {
            if self.root < 2 {
                self.images.endpoints[self.root] = image;
            } else {
                let guard = self.images.tape[image].output;
                let result_guard = guard_coverage.link(guard, right, self.root - 2)?;
                append_checked(
                    &mut self.images.guards,
                    rows::GuardImage {
                        image,
                        result_guard,
                    },
                )?;
            }
            self.root += 1;
            return Ok(false);
        }
        if self.pending.is_empty() {
            std::mem::swap(arena, &mut reifier.store.arena);
            let output = reifier.step(at(root, offset));
            std::mem::swap(arena, &mut reifier.store.arena);
            if output?.is_some() {
                append_checked(&mut self.pending, root)?;
            }
            return Ok(false);
        }
        self.record(arena.nodes(), reifier, premise.width, offset)?;
        Ok(false)
    }

    fn record(
        &mut self,
        nodes: &[Node],
        reifier: &Reifier,
        width: usize,
        offset: usize,
    ) -> Result<(), AnswerError> {
        let &template = self.pending.last().ok_or(AnswerError::Malformed)?;
        let output = *reifier
            .store
            .nodes
            .get(&at(template, offset))
            .ok_or(AnswerError::Malformed)?;
        let reason = match *nodes.get(template).ok_or(AnswerError::Malformed)? {
            Node::Var(slot) if slot < width => {
                if slot >= self.images.slots.len() {
                    let extra = slot + 1 - self.images.slots.len();
                    self.images
                        .slots
                        .try_reserve(extra)
                        .map_err(|_| AnswerError::Capacity)?;
                    self.images.slots.resize(slot + 1, 0);
                }
                self.images.slots[slot] = output;
                ImageReason::Slot
            }
            Node::Var(_) => return Err(AnswerError::Malformed),
            Node::Sym(_) => ImageReason::Symbol,
            Node::App(left, right) => {
                let Some(&function) = self.positions.get(&left) else {
                    return append_checked(&mut self.pending, left);
                };
                let Some(&argument) = self.positions.get(&right) else {
                    return append_checked(&mut self.pending, right);
                };
                ImageReason::Application { function, argument }
            }
        };
        insert(&mut self.positions, template, self.images.tape.len())?;
        append_checked(
            &mut self.images.tape,
            Image {
                template,
                output,
                reason,
            },
        )?;
        self.pending.pop();
        Ok(())
    }
}

pub(crate) struct WitnessJob {
    row: Answer,
    premises: Premises,
    left: ImageBuilder,
    right: ImageBuilder,
    guard_coverage: GuardCoverage,
    guards_indexed: usize,
    left_done: bool,
}

impl WitnessJob {
    pub(crate) fn new(row: Answer, premises: Premises) -> Self {
        Self {
            row,
            premises,
            left: ImageBuilder::default(),
            right: ImageBuilder::default(),
            guard_coverage: GuardCoverage::default(),
            guards_indexed: 0,
            left_done: false,
        }
    }

    pub(crate) fn step(
        &mut self,
        arena: &mut Arena,
        reifier: &mut Reifier,
    ) -> Result<Option<(Answer, Receipt)>, AnswerError> {
        if let Some(&guard) = self.row.constraints.get(self.guards_indexed) {
            insert(
                &mut self.guard_coverage.positions,
                guard,
                self.guards_indexed,
            )?;
            self.guards_indexed += 1;
            return Ok(None);
        }
        if !self.left_done {
            self.left_done = self.left.step(
                arena,
                reifier,
                &self.premises.left,
                0,
                false,
                &mut self.guard_coverage,
            )?;
            return Ok(None);
        }
        if !self.right.step(
            arena,
            reifier,
            &self.premises.right,
            self.premises.left.width,
            true,
            &mut self.guard_coverage,
        )? {
            return Ok(None);
        }
        let left = std::mem::take(&mut self.left.images);
        let middle = match self.premises.operation {
            SpanOperation::Meet => None,
            SpanOperation::Compose => Some(left.tape[left.endpoints[1]].output),
        };
        let receipt = Receipt {
            left,
            right: std::mem::take(&mut self.right.images),
            middle,
            guard_backlinks: std::mem::take(&mut self.guard_coverage.backlinks),
            renamed: std::mem::take(&mut reifier.store.variables),
            right_offset: self.premises.left.width,
        };
        // Leave the row's original width intact. The certificate can refer to
        // additional locals used only for its existential middle term.
        Ok(Some((
            std::mem::replace(&mut self.row, Answer::unit()),
            receipt,
        )))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn atom(arena: &mut Arena, name: &str) -> TermId {
        let symbol = arena.intern_symbol(name);
        arena.intern(Node::Sym(symbol))
    }

    fn row(width: usize, left: TermId, right: TermId, constraints: Vec<TermId>) -> Arc<Answer> {
        Arc::new(Answer {
            width,
            visible_width: width,
            columns: vec![(0, left), (1, right)],
            constraints,
        })
    }

    fn run(
        operation: SpanOperation,
        left: Arc<Answer>,
        right: Arc<Answer>,
        arena: &mut Arena,
    ) -> Option<FusionAnswer> {
        let mut job = SpanFusion::new(operation, left, right).unwrap();
        for _ in 0..200 {
            match job.step(arena).unwrap() {
                FusionStep::Pending(next) => job = next,
                FusionStep::Ready(output) => return Some(output),
                FusionStep::Refuted(_) => return None,
            }
        }
        panic!("finite span fusion must complete");
    }

    #[test]
    fn composition_keeps_a_middle_local_only_in_the_witness() {
        let mut arena = Arena::new();
        let a = atom(&mut arena, "a");
        let c = atom(&mut arena, "c");
        let f = atom(&mut arena, "f");
        let x = arena.intern(Node::Var(0));
        let middle = arena.intern(Node::App(f, x));
        let left = row(1, a, middle, vec![]);
        let right = row(1, middle, c, vec![]);
        let solved = run(
            SpanOperation::Compose,
            left.clone(),
            right.clone(),
            &mut arena,
        )
        .unwrap();
        assert!(solved.check(arena.nodes(), SpanOperation::Compose, &left, &right));
        assert_eq!(solved.row.width, 0);
        assert_eq!(solved.row.columns, [(0, a), (1, c)]);
        assert_eq!(solved.receipt.middle, Some(middle));
        let reps: Vec<_> = solved.representatives().collect();
        assert_eq!(reps.len(), 1);
        assert_eq!(reps[0].0, 0);
        assert_eq!(reps[0].1 .1, 0);
    }

    #[test]
    fn intersection_checks_independent_substitutions_and_every_duplicate_guard_link() {
        let mut arena = Arena::new();
        let a = atom(&mut arena, "a");
        let s = atom(&mut arena, "s");
        let x = arena.intern(Node::Var(0));
        let guard = arena.intern(Node::App(s, x));
        let bound_guard = arena.intern(Node::App(s, a));
        let left = row(1, x, x, vec![guard, guard]);
        let right = row(0, a, a, vec![bound_guard]);
        let mut solved = run(SpanOperation::Meet, left.clone(), right.clone(), &mut arena).unwrap();
        assert_eq!(solved.row.constraints, [bound_guard]);
        assert!(solved.check(arena.nodes(), SpanOperation::Meet, &left, &right));
        assert_eq!(solved.receipt.left.guards.len(), 2);
        assert_eq!(solved.receipt.right.guards.len(), 1);
        solved.receipt.left.guards[1].result_guard = 1;
        assert!(!solved.check(arena.nodes(), SpanOperation::Meet, &left, &right));
    }

    #[test]
    fn reference_receipt_requires_backlinks_from_both_premises() {
        let mut arena = Arena::new();
        let a = atom(&mut arena, "a");
        let left_guard = atom(&mut arena, "left");
        let right_guard = atom(&mut arena, "right");
        let left = row(0, a, a, vec![left_guard]);
        let right = row(0, a, a, vec![left_guard, right_guard]);
        let mut solved = run(
            SpanOperation::Compose,
            left.clone(),
            right.clone(),
            &mut arena,
        )
        .unwrap();
        assert_eq!(solved.row.constraints, [left_guard, right_guard]);
        assert_eq!(
            solved.receipt.guard_backlinks,
            [
                rows::GuardBacklink {
                    right: false,
                    premise_guard: 0
                },
                rows::GuardBacklink {
                    right: true,
                    premise_guard: 1
                },
            ]
        );
        assert!(solved.check(arena.nodes(), SpanOperation::Compose, &left, &right));
        solved.receipt.guard_backlinks.pop();
        assert!(!solved.check(arena.nodes(), SpanOperation::Compose, &left, &right));
    }
}
