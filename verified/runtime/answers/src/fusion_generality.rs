//! Construct a successful fusion receipt from the matcher's retained equality
//! ancestry and actual readback images.

use std::collections::{hash_map, HashMap};

use rwlog_certificate::{
    generality::{self, Derivation, ScopeImages},
    recorded_refutation::equality_step,
    refutation::{EqualityReason, EqualityStep, Equation, ScopedTerm},
    Image, ImageReason,
};
use rwlog_graph::Arena;
use rwlog_term::{evidence::Solution, Node, TermId};

use crate::{append_checked, insert, intern_checked, AnswerError};

const RESULT_SCOPE: usize = 2;

pub(crate) struct Proposal {
    equations: Vec<Equation>,
    original_count: usize,
    steps: Vec<EqualityStep>,
    proofs: [Vec<usize>; 2],
    pub(crate) representatives: Vec<(usize, usize)>,
}

impl Proposal {
    pub(crate) fn check(
        &self,
        nodes: &[Node],
        original: [Option<Equation>; 2],
        left: &[Image],
        right: &[Image],
    ) -> bool {
        // These inputs come from the retained source operands. Aliases are
        // checked separately as fresh definitions by the certificate kernel.
        let prefix = match original {
            [Some(first), Some(second)] => {
                self.original_count == 2 && self.equations.get(..2) == Some(&[first, second])
            }
            [Some(first), None] => {
                self.original_count == 1 && self.equations.first() == Some(&first)
            }
            _ => false,
        };
        prefix
            && generality::check_generality(
                nodes,
                &Derivation {
                    equations: &self.equations,
                    original_count: self.original_count,
                    result_scope: RESULT_SCOPE,
                    tape: &self.steps,
                },
                &ScopeImages {
                    scope: 0,
                    images: left,
                    proofs: &self.proofs[0],
                },
                &ScopeImages {
                    scope: 1,
                    images: right,
                    proofs: &self.proofs[1],
                },
            )
    }
}

#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
struct Goal {
    scope: usize,
    source: TermId,
    output: TermId,
}

impl Goal {
    fn equation(self) -> Equation {
        Equation {
            left: ScopedTerm {
                term: self.source,
                scope: self.scope,
            },
            right: ScopedTerm {
                term: self.output,
                scope: RESULT_SCOPE,
            },
        }
    }
}

#[derive(Clone, Copy)]
enum Frame {
    Visit(Goal),
    Follow {
        goal: Goal,
        explanation: usize,
        next: Goal,
    },
    Apply {
        goal: Goal,
        function: Goal,
        argument: Goal,
    },
}

enum Phase {
    Tape(usize),
    Representatives,
    Aliases(usize),
    Images { scope: usize, index: usize },
    Finished,
}

/// Each call to `tick` copies one source proof, records one representative
/// or definition, inspects one image, or discharges one pending traversal frame.
pub(crate) struct Builder {
    solution: Solution,
    alpha: hash_map::IntoIter<usize, usize>,
    inverse: HashMap<usize, usize>,
    alias_proofs: Vec<usize>,
    proposal: Proposal,
    offset: usize,
    phase: Phase,
    memo: HashMap<Goal, Option<usize>>,
    frames: Vec<Frame>,
}

impl Builder {
    pub(crate) fn new(
        solution: Solution,
        alpha: HashMap<usize, usize>,
        offset: usize,
        original: [Option<Equation>; 2],
    ) -> Result<Self, AnswerError> {
        let mut equations = Vec::new();
        for equation in original.into_iter().flatten() {
            append_checked(&mut equations, equation)?;
        }
        let original_count = equations.len();
        if original_count == 0 {
            return Err(AnswerError::Malformed);
        }
        Ok(Self {
            solution,
            alpha: alpha.into_iter(),
            inverse: HashMap::new(),
            alias_proofs: Vec::new(),
            proposal: Proposal {
                equations,
                original_count,
                steps: Vec::new(),
                proofs: [Vec::new(), Vec::new()],
                representatives: Vec::new(),
            },
            offset,
            phase: Phase::Tape(0),
            memo: HashMap::new(),
            frames: Vec::new(),
        })
    }

    fn prove(&mut self, equation: Equation, reason: EqualityReason) -> Result<usize, AnswerError> {
        let index = self.proposal.steps.len();
        append_checked(&mut self.proposal.steps, EqualityStep { equation, reason })?;
        Ok(index)
    }

    fn scoped_slot(&self, source: usize) -> (usize, usize) {
        if source < self.offset {
            (0, source)
        } else {
            (1, source - self.offset)
        }
    }

    fn define(
        &mut self,
        arena: &mut Arena,
        result: usize,
        source: usize,
    ) -> Result<(), AnswerError> {
        let (scope, slot) = self.scoped_slot(source);
        let original = intern_checked(arena, Node::Var(slot))?;
        let fresh = intern_checked(arena, Node::Var(result))?;
        let definition = Equation {
            left: ScopedTerm {
                term: fresh,
                scope: RESULT_SCOPE,
            },
            right: ScopedTerm {
                term: original,
                scope,
            },
        };
        let input = self.proposal.equations.len();
        append_checked(&mut self.proposal.equations, definition)?;
        let forward = self.prove(definition, EqualityReason::Input(input))?;
        let backward = self.prove(
            Equation {
                left: definition.right,
                right: definition.left,
            },
            EqualityReason::Symmetry(forward),
        )?;
        append_checked(&mut self.alias_proofs, backward)?;
        append_checked(&mut self.proposal.representatives, (scope, slot))
    }

    fn recorded(&self, target: Goal) -> Result<usize, AnswerError> {
        self.memo
            .get(&target)
            .copied()
            .flatten()
            .ok_or(AnswerError::Malformed)
    }

    fn exact_variable(&self, goal: Goal, slot: usize) -> Result<usize, AnswerError> {
        let proof = *self.alias_proofs.get(slot).ok_or(AnswerError::Malformed)?;
        if self.proposal.steps.get(proof).map(|step| step.equation) != Some(goal.equation()) {
            return Err(AnswerError::Malformed);
        }
        Ok(proof)
    }

    fn visit(&mut self, nodes: &[Node], goal: Goal) -> Result<(), AnswerError> {
        if let Some(pending) = self.memo.get(&goal) {
            return if pending.is_some() {
                Ok(())
            } else {
                Err(AnswerError::Malformed)
            };
        }
        insert(&mut self.memo, goal, None)?;
        let (Some(&source), Some(&output)) = (nodes.get(goal.source), nodes.get(goal.output))
        else {
            return Err(AnswerError::Malformed);
        };
        let proof = match source {
            Node::Var(slot) => {
                let index = if goal.scope == 0 {
                    slot
                } else {
                    slot.checked_add(self.offset)
                        .ok_or(AnswerError::Malformed)?
                };
                if let Some(&explanation) = self.solution.binding_proofs.get(&index) {
                    let binding = self
                        .proposal
                        .steps
                        .get(explanation)
                        .ok_or(AnswerError::Malformed)?
                        .equation;
                    if binding.left != goal.equation().left || binding.right.scope >= RESULT_SCOPE {
                        return Err(AnswerError::Malformed);
                    }
                    let next = Goal {
                        scope: binding.right.scope,
                        source: binding.right.term,
                        output: goal.output,
                    };
                    append_checked(
                        &mut self.frames,
                        Frame::Follow {
                            goal,
                            explanation,
                            next,
                        },
                    )?;
                    append_checked(&mut self.frames, Frame::Visit(next))?;
                    return Ok(());
                }
                let Node::Var(result_slot) = output else {
                    return Err(AnswerError::Malformed);
                };
                self.exact_variable(goal, result_slot)?
            }
            Node::Sym(source_symbol) => {
                if output != Node::Sym(source_symbol) {
                    return Err(AnswerError::Malformed);
                }
                self.prove(goal.equation(), EqualityReason::Symbol)?
            }
            Node::App(f, x) => {
                let Node::App(g, y) = output else {
                    return Err(AnswerError::Malformed);
                };
                let function = Goal {
                    source: f,
                    output: g,
                    ..goal
                };
                let argument = Goal {
                    source: x,
                    output: y,
                    ..goal
                };
                append_checked(
                    &mut self.frames,
                    Frame::Apply {
                        goal,
                        function,
                        argument,
                    },
                )?;
                append_checked(&mut self.frames, Frame::Visit(argument))?;
                append_checked(&mut self.frames, Frame::Visit(function))?;
                return Ok(());
            }
        };
        self.finish(goal, proof)
    }

    fn finish(&mut self, goal: Goal, proof: usize) -> Result<(), AnswerError> {
        let entry = self.memo.get_mut(&goal).ok_or(AnswerError::Malformed)?;
        *entry = Some(proof);
        Ok(())
    }

    fn frame(&mut self, nodes: &[Node], frame: Frame) -> Result<(), AnswerError> {
        let (goal, reason) = match frame {
            Frame::Visit(goal) => return self.visit(nodes, goal),
            Frame::Follow {
                goal,
                explanation,
                next,
            } => (
                goal,
                EqualityReason::Transitivity(explanation, self.recorded(next)?),
            ),
            Frame::Apply {
                goal,
                function,
                argument,
            } => (
                goal,
                EqualityReason::Application(self.recorded(function)?, self.recorded(argument)?),
            ),
        };
        let proof = self.prove(goal.equation(), reason)?;
        self.finish(goal, proof)
    }

    pub(crate) fn tick(
        &mut self,
        arena: &mut Arena,
        images: [&[Image]; 2],
    ) -> Result<bool, AnswerError> {
        if let Some(frame) = self.frames.pop() {
            self.frame(arena.nodes(), frame)?;
            return Ok(false);
        }

        self.phase = match self.phase {
            Phase::Tape(index) => match self.solution.steps.get(index) {
                Some(&step) => {
                    append_checked(&mut self.proposal.steps, equality_step(step))?;
                    Phase::Tape(index + 1)
                }
                None => Phase::Representatives,
            },
            Phase::Representatives => match self.alpha.next() {
                Some((original, result)) => {
                    if self.inverse.contains_key(&result) {
                        return Err(AnswerError::Malformed);
                    }
                    insert(&mut self.inverse, result, original)?;
                    Phase::Representatives
                }
                None => Phase::Aliases(0),
            },
            Phase::Aliases(slot) => {
                if let Some(source) = self.inverse.remove(&slot) {
                    self.define(arena, slot, source)?;
                    Phase::Aliases(slot + 1)
                } else if self.inverse.is_empty() {
                    Phase::Images { scope: 0, index: 0 }
                } else {
                    return Err(AnswerError::Malformed);
                }
            }
            Phase::Images { scope, index } => match images[scope].get(index) {
                Some(image) if matches!(image.reason, ImageReason::Slot) => {
                    let goal = Goal {
                        scope,
                        source: image.template,
                        output: image.output,
                    };
                    if let Some(proof) = self.memo.get(&goal) {
                        append_checked(
                            &mut self.proposal.proofs[scope],
                            proof.ok_or(AnswerError::Malformed)?,
                        )?;
                        Phase::Images {
                            scope,
                            index: index + 1,
                        }
                    } else {
                        append_checked(&mut self.frames, Frame::Visit(goal))?;
                        Phase::Images { scope, index }
                    }
                }
                Some(_) => Phase::Images {
                    scope,
                    index: index + 1,
                },
                None if scope == 0 => Phase::Images { scope: 1, index: 0 },
                None => Phase::Finished,
            },
            Phase::Finished => Phase::Finished,
        };
        Ok(matches!(self.phase, Phase::Finished))
    }

    pub(crate) fn into_proposal(self) -> Result<Proposal, AnswerError> {
        if matches!(self.phase, Phase::Finished) {
            Ok(self.proposal)
        } else {
            Err(AnswerError::Malformed)
        }
    }
}
