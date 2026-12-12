//! Read the candidate emitted by the ordinary matcher into the checked format.

use rwlog_term::{evidence, Node};

use crate::refutation::{self, EqualityReason, EqualityStep, Equation, Link, Move, ScopedTerm};

fn scoped(view: evidence::ScopedTerm) -> ScopedTerm {
    ScopedTerm {
        term: view.term,
        scope: view.scope,
    }
}

pub fn equality_step(proposal: evidence::Step) -> EqualityStep {
    let reason = match proposal.reason {
        evidence::Reason::Input(index) => EqualityReason::Input(index),
        evidence::Reason::Symmetry(index) => EqualityReason::Symmetry(index),
        evidence::Reason::Transitivity(first, second) => {
            EqualityReason::Transitivity(first, second)
        }
        evidence::Reason::Function(index) => EqualityReason::Function(index),
        evidence::Reason::Argument(index) => EqualityReason::Argument(index),
    };
    EqualityStep {
        equation: Equation {
            left: scoped(proposal.equation.left),
            right: scoped(proposal.equation.right),
        },
        reason,
    }
}

fn link(proposal: evidence::PathNode) -> Link {
    let movement = match proposal.movement {
        evidence::Move::Equal(index) => Move::Equal(index),
        evidence::Move::Function => Move::Function,
        evidence::Move::Argument => Move::Argument,
    };
    Link {
        next: scoped(proposal.next),
        movement,
    }
}

enum Preparation {
    Tape(usize),
    Follow(usize),
    Reverse,
    Done,
}

/// Retains a bounded-position conversion of the selected path. One tick
/// reads one tape or path record, or moves one retained path entry.
pub struct RecordedRefutation {
    proposal: evidence::Refutation,
    tape: Vec<EqualityStep>,
    reversed: Vec<Link>,
    path: Vec<Link>,
    phase: Preparation,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Pending,
    Ready,
    Unavailable,
}

impl RecordedRefutation {
    pub fn new(proposal: evidence::Refutation) -> Self {
        Self {
            proposal,
            tape: Vec::new(),
            reversed: Vec::new(),
            path: Vec::new(),
            phase: Preparation::Tape(0),
        }
    }

    pub fn tick(&mut self) -> Status {
        let following = match self.phase {
            Preparation::Tape(index) => match self.proposal.steps.get(index) {
                Some(&inference) => {
                    if self.tape.try_reserve(1).is_err() {
                        return Status::Unavailable;
                    }
                    self.tape.push(equality_step(inference));
                    Preparation::Tape(index + 1)
                }
                None => match self.proposal.conclusion {
                    evidence::Contradiction::Clash(_) => Preparation::Done,
                    evidence::Contradiction::Occurs { end, .. } => Preparation::Follow(end),
                },
            },
            Preparation::Follow(index) => {
                let Some(&edge) = self.proposal.path.get(index) else {
                    return Status::Unavailable;
                };
                if self.reversed.try_reserve(1).is_err() {
                    return Status::Unavailable;
                }
                self.reversed.push(link(edge));
                match edge.previous {
                    Some(previous) if previous < index => Preparation::Follow(previous),
                    Some(_) => return Status::Unavailable,
                    None => Preparation::Reverse,
                }
            }
            Preparation::Reverse => {
                if self.reversed.is_empty() {
                    Preparation::Done
                } else {
                    if self.path.try_reserve(1).is_err() {
                        return Status::Unavailable;
                    }
                    let Some(edge) = self.reversed.pop() else {
                        return Status::Unavailable;
                    };
                    self.path.push(edge);
                    Preparation::Reverse
                }
            }
            Preparation::Done => return Status::Ready,
        };
        self.phase = following;
        match self.phase {
            Preparation::Done => Status::Ready,
            _ => Status::Pending,
        }
    }

    /// Check the candidate against the caller's retained original equations.
    /// The producer's own search state supplies no trusted premises.
    pub fn check(&self, nodes: &[Node], inputs: &[Equation]) -> bool {
        if !matches!(self.phase, Preparation::Done) {
            return false;
        }
        match self.proposal.conclusion {
            evidence::Contradiction::Clash(index) => {
                refutation::check_clash(nodes, inputs, &self.tape, index)
            }
            evidence::Contradiction::Occurs { variable, .. } => {
                refutation::check_occurs(nodes, inputs, &self.tape, scoped(variable), &self.path)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rwlog_term::{Status as MatchStatus, Unification, View};

    fn raw_at(term: usize, offset: usize) -> View {
        View { term, offset }
    }

    fn proof_at(term: usize, scope: usize) -> ScopedTerm {
        ScopedTerm { term, scope }
    }

    fn checked(nodes: &[Node], pending: Vec<rwlog_term::Equation>) -> RecordedRefutation {
        let mut solver = Unification::new_reference(vec![None; 2], pending, 1);
        for _ in 0..128 {
            let mut work = 1;
            let status = solver.resume(nodes, &mut work);
            if status == MatchStatus::Paused {
                continue;
            }
            assert_eq!(status, MatchStatus::NoSolution);
            let proof = solver.take_refutation().unwrap();
            let mut candidate = RecordedRefutation::new(proof);
            for _ in 0..128 {
                match candidate.tick() {
                    Status::Pending => {}
                    Status::Ready => return candidate,
                    Status::Unavailable => panic!("small candidate could not be prepared"),
                }
            }
            panic!("small candidate preparation failed to finish");
        }
        panic!("small matching attempt failed to finish");
    }

    #[test]
    fn reuses_a_native_bound_hop_before_certifying_the_clash() {
        let nodes = [Node::Var(0), Node::Sym(0), Node::Sym(1)];
        let candidate = checked(
            &nodes,
            vec![(raw_at(0, 0), raw_at(2, 1)), (raw_at(0, 0), raw_at(1, 1))],
        );
        let mut actual = [
            Equation {
                left: proof_at(0, 0),
                right: proof_at(2, 1),
            },
            Equation {
                left: proof_at(0, 0),
                right: proof_at(1, 1),
            },
        ];
        assert!(candidate.check(&nodes, &actual));
        actual[0].right = proof_at(1, 1);
        assert!(!candidate.check(&nodes, &actual));
    }

    #[test]
    fn reuses_actual_occurs_hops_and_children_across_pauses() {
        let nodes = [Node::Var(0), Node::Sym(0), Node::App(1, 0)];
        let candidate = checked(
            &nodes,
            vec![(raw_at(0, 0), raw_at(2, 1)), (raw_at(2, 0), raw_at(0, 1))],
        );
        let actual = [
            Equation {
                left: proof_at(0, 0),
                right: proof_at(2, 1),
            },
            Equation {
                left: proof_at(2, 0),
                right: proof_at(0, 1),
            },
        ];
        assert!(candidate.check(&nodes, &actual));
        assert_eq!(
            candidate
                .path
                .iter()
                .filter(|link| matches!(link.movement, Move::Equal(_)))
                .count(),
            2
        );
        assert_eq!(
            candidate
                .path
                .iter()
                .filter(|link| matches!(link.movement, Move::Argument))
                .count(),
            2
        );
    }
}
