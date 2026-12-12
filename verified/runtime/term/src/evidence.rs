//! Optional proof records emitted by the same native unification steps.

use std::collections::HashMap;

use crate::{Node, TermId, View};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopedTerm {
    pub term: TermId,
    pub scope: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopedEquation {
    pub left: ScopedTerm,
    pub right: ScopedTerm,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    Input(usize),
    Symmetry(usize),
    Transitivity(usize, usize),
    Function(usize),
    Argument(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    pub equation: ScopedEquation,
    pub reason: Reason,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Move {
    Equal(usize),
    Function,
    Argument,
}

/// An occurrence path shares search prefixes with sibling visits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PathNode {
    pub previous: Option<usize>,
    pub next: ScopedTerm,
    pub movement: Move,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Contradiction {
    Clash(usize),
    Occurs { variable: ScopedTerm, end: usize },
}

/// Candidate evidence. The checked reference service verifies it against
/// the original equations and the actual retained arena before use.
#[derive(Debug)]
pub struct Refutation {
    pub steps: Vec<Step>,
    pub path: Vec<PathNode>,
    pub conclusion: Contradiction,
}

/// Candidate equalities and binding ancestry retained by a solved reference run.
pub struct Solution {
    pub steps: Vec<Step>,
    pub binding_proofs: HashMap<usize, usize>,
}

#[derive(Clone, Copy)]
pub(crate) enum Event {
    Begin,
    LeftLink(View, View),
    RightLink(View, View),
    Decompose(View, View, View, View),
    BeginOccurs { right_variable: bool },
    OccursLink(usize, View, View),
    OccursChildren(usize, View, View),
    Bind(usize),
    Clash,
    OccursFailure(usize),
}

#[derive(Default)]
pub(crate) struct Paths {
    pub(crate) first: Option<usize>,
    pub(crate) second: Option<usize>,
}

#[derive(Clone)]
pub(crate) struct Recording {
    offset: usize,
    steps: Vec<Step>,
    pending: Vec<usize>,
    bindings: HashMap<usize, usize>,
    active: Option<usize>,
    path: Vec<PathNode>,
    conclusion: Option<Contradiction>,
}

fn push<T>(items: &mut Vec<T>, item: T) -> Option<usize> {
    items.try_reserve(1).ok()?;
    let index = items.len();
    items.push(item);
    Some(index)
}

impl Recording {
    pub(crate) fn new(equations: &[(View, View)], offset: usize) -> Option<Self> {
        let mut result = Self {
            offset,
            steps: Vec::new(),
            pending: Vec::new(),
            bindings: HashMap::new(),
            active: None,
            path: Vec::new(),
            conclusion: None,
        };
        // Reference compose and meet introduce at most two endpoint equations.
        if equations.is_empty() || equations.len() > 2 {
            return None;
        }
        for (index, &(left, right)) in equations.iter().enumerate() {
            if left.offset != 0 || right.offset != offset {
                return None;
            }
            let proof = result.prove(
                ScopedEquation {
                    left: ScopedTerm {
                        term: left.term,
                        scope: 0,
                    },
                    right: ScopedTerm {
                        term: right.term,
                        scope: 1,
                    },
                },
                Reason::Input(index),
            )?;
            push(&mut result.pending, proof)?;
        }
        Some(result)
    }

    fn prove(&mut self, equation: ScopedEquation, reason: Reason) -> Option<usize> {
        push(&mut self.steps, Step { equation, reason })
    }

    fn proof(&self, proof: usize) -> Option<ScopedEquation> {
        Some(self.steps.get(proof)?.equation)
    }

    fn active(&self) -> Option<(usize, ScopedEquation)> {
        let id = self.active?;
        Some((id, self.proof(id)?))
    }

    fn symmetric(&mut self, proof: usize) -> Option<usize> {
        let original = self.proof(proof)?;
        self.prove(
            ScopedEquation {
                left: original.right,
                right: original.left,
            },
            Reason::Symmetry(proof),
        )
    }

    fn transitive(&mut self, first: usize, second: usize) -> Option<usize> {
        let lhs = self.proof(first)?;
        let rhs = self.proof(second)?;
        if lhs.right != rhs.left {
            return None;
        }
        self.prove(
            ScopedEquation {
                left: lhs.left,
                right: rhs.right,
            },
            Reason::Transitivity(first, second),
        )
    }

    fn physical(&self, term: ScopedTerm) -> View {
        View {
            term: term.term,
            offset: if term.scope == 0 { 0 } else { self.offset },
        }
    }

    fn link(&self, nodes: &[Node], source: ScopedTerm, old: View, next: View) -> Option<usize> {
        if self.physical(source) != old {
            return None;
        }
        let Node::Var(raw) = *nodes.get(old.term)? else {
            return None;
        };
        let index = old.offset.checked_add(raw)?;
        let proof = *self.bindings.get(&index)?;
        let binding = self.proof(proof)?;
        // Canonical arenas share the Var handle within each original scope.
        if binding.left != source || self.physical(binding.right) != next {
            return None;
        }
        Some(proof)
    }

    fn branch(&mut self, parent: usize, next: ScopedTerm, movement: Move) -> Option<usize> {
        push(
            &mut self.path,
            PathNode {
                previous: Some(parent),
                next,
                movement,
            },
        )
    }

    pub(crate) fn event(&mut self, nodes: &[Node], event: Event) -> Option<Paths> {
        let mut paths = Paths::default();
        match event {
            Event::Begin => self.active = Some(self.pending.pop()?),
            Event::LeftLink(old, next) => {
                let (active, eq) = self.active()?;
                let linked = self.link(nodes, eq.left, old, next)?;
                let reverse = self.symmetric(linked)?;
                self.active = Some(self.transitive(reverse, active)?);
            }
            Event::RightLink(old, next) => {
                let (active, eq) = self.active()?;
                let linked = self.link(nodes, eq.right, old, next)?;
                self.active = Some(self.transitive(active, linked)?);
            }
            Event::Decompose(a, b, c, d) => {
                let (active, eq) = self.active()?;
                let argument = self.prove(
                    ScopedEquation {
                        left: ScopedTerm {
                            term: b.term,
                            ..eq.left
                        },
                        right: ScopedTerm {
                            term: d.term,
                            ..eq.right
                        },
                    },
                    Reason::Argument(active),
                )?;
                let function = self.prove(
                    ScopedEquation {
                        left: ScopedTerm {
                            term: a.term,
                            ..eq.left
                        },
                        right: ScopedTerm {
                            term: c.term,
                            ..eq.right
                        },
                    },
                    Reason::Function(active),
                )?;
                push(&mut self.pending, argument)?;
                push(&mut self.pending, function)?;
            }
            Event::BeginOccurs { right_variable } => {
                self.path.clear();
                let (original, _) = self.active()?;
                if right_variable {
                    self.active = Some(self.symmetric(original)?);
                }
                let (proof, equation) = self.active()?;
                paths.first = Some(push(
                    &mut self.path,
                    PathNode {
                        previous: None,
                        next: equation.right,
                        movement: Move::Equal(proof),
                    },
                )?);
            }
            Event::OccursLink(parent, old, next) => {
                let source = self.path.get(parent)?.next;
                let proof = self.link(nodes, source, old, next)?;
                paths.first =
                    Some(self.branch(parent, self.proof(proof)?.right, Move::Equal(proof))?);
            }
            Event::OccursChildren(parent, left, right) => {
                let source = self.path.get(parent)?.next;
                paths.first = Some(self.branch(
                    parent,
                    ScopedTerm {
                        term: left.term,
                        ..source
                    },
                    Move::Function,
                )?);
                paths.second = Some(self.branch(
                    parent,
                    ScopedTerm {
                        term: right.term,
                        ..source
                    },
                    Move::Argument,
                )?);
            }
            Event::Bind(slot) => {
                let (proof, _) = self.active()?;
                self.bindings.try_reserve(1).ok()?;
                self.bindings.insert(slot, proof);
            }
            Event::Clash => self.conclusion = Some(Contradiction::Clash(self.active()?.0)),
            Event::OccursFailure(end) => {
                let (_, equation) = self.active()?;
                if self.path.get(end)?.next != equation.left {
                    return None;
                }
                self.conclusion = Some(Contradiction::Occurs {
                    variable: equation.left,
                    end,
                });
            }
        }
        Some(paths)
    }

    pub(crate) fn solved(self) -> Solution {
        Solution {
            steps: self.steps,
            binding_proofs: self.bindings,
        }
    }

    pub(crate) fn finish(self) -> Option<Refutation> {
        Some(Refutation {
            steps: self.steps,
            path: self.path,
            conclusion: self.conclusion?,
        })
    }
}
