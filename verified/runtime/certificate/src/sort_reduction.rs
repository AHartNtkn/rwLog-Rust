//! Bounded search over shared variable states in normalized sort guards.

use crate::ground::{self, Automaton, Scope};
use crate::machine::Row;
use crate::span_match::{sort_requirement, PatternArena};
use rwlog_term::Node;

#[derive(Clone, Copy)]
struct Anchor {
    slot: usize,
    column: usize,
}

#[derive(Clone, Copy)]
enum Projection {
    Argument(usize),
    Function(usize),
}

impl Projection {
    fn rejects(self, automaton: &Automaton, column: usize, candidate: usize) -> bool {
        let output = match self {
            Self::Argument(function) => ground::application_state(automaton, function, candidate),
            Self::Function(argument) => ground::application_state(automaton, candidate, argument),
        };
        let Some(state) = output else {
            return false;
        };
        matches!(ground::column_member(automaton, column, state), Some(false))
    }
}

#[derive(Clone, Copy)]
enum Phase {
    Anchors,
    Start(usize),
    Nodes(usize),
    Guards(usize, usize),
    Project(usize, usize, Projection, usize, usize),
}

pub struct RowSortReduction {
    pub(crate) row: Row,
    first_node: usize,
    end_node: usize,
    anchor: usize,
    ranks: Vec<Option<usize>>,
    anchors: Vec<Anchor>,
    candidates: Vec<usize>,
    states: Vec<Option<usize>>,
    phase: Phase,
}

pub enum ReductionStep {
    Pending,
    Refuted,
    Possible,
}

impl RowSortReduction {
    pub fn new(row: Row, first_node: usize, end_node: usize) -> Option<Self> {
        let Some(guards) = row.end_guard.checked_sub(row.first_guard) else {
            return None;
        };
        if guards < 2 || first_node > end_node {
            return None;
        }
        Some(Self {
            row,
            first_node,
            end_node,
            anchor: row.first_guard,
            ranks: Vec::new(),
            anchors: Vec::new(),
            candidates: Vec::new(),
            states: Vec::new(),
            phase: Phase::Anchors,
        })
    }

    fn cached(&self, term: usize) -> Option<usize> {
        let Some(index) = term.checked_sub(self.first_node) else {
            return None;
        };
        match self.states.get(index) {
            Some(&state) => state,
            None => None,
        }
    }

    fn assigned(&self, depth: usize, slot: usize) -> Option<usize> {
        let Some(&Some(rank)) = self.ranks.get(slot) else {
            return None;
        };
        if rank > depth {
            return None;
        }
        match (self.anchors.get(rank), self.candidates.get(rank)) {
            (Some(anchor), Some(&state)) if anchor.slot == slot => Some(state),
            _ => None,
        }
    }

    fn node_state(&self, automaton: &Automaton, node: Node, depth: usize) -> Option<usize> {
        match node {
            Node::Var(slot) => self.assigned(depth, slot),
            Node::Sym(symbol) => ground::atom_state(automaton, symbol),
            Node::App(left, right) => match (self.cached(left), self.cached(right)) {
                (Some(left), Some(right)) => ground::application_state(automaton, left, right),
                _ => None,
            },
        }
    }

    fn anchor_slot(&self, automaton: &Automaton, nodes: &[Node], guard: usize) -> Option<Anchor> {
        let Some((argument, column)) =
            sort_requirement(automaton, PatternArena::Generated(nodes), guard)
        else {
            return None;
        };
        match nodes.get(argument) {
            Some(&Node::Var(slot)) if slot < self.row.width => Some(Anchor { slot, column }),
            _ => None,
        }
    }

    fn excludes(&self, automaton: &Automaton, nodes: &[Node], guard: usize) -> bool {
        let Some((argument, column)) =
            sort_requirement(automaton, PatternArena::Generated(nodes), guard)
        else {
            return false;
        };
        let Some(state) = self.cached(argument) else {
            return false;
        };
        matches!(ground::column_member(automaton, column, state), Some(false))
    }

    fn project(
        &self,
        automaton: &Automaton,
        nodes: &[Node],
        guard: usize,
    ) -> Option<(Projection, usize)> {
        let Some((argument, column)) =
            sort_requirement(automaton, PatternArena::Generated(nodes), guard)
        else {
            return None;
        };
        let Some(&Node::App(function, argument)) = nodes.get(argument) else {
            return None;
        };
        match (self.cached(function), self.cached(argument)) {
            (Some(state), None) => Some((Projection::Argument(state), column)),
            (None, Some(state)) => Some((Projection::Function(state), column)),
            _ => None,
        }
    }

    // Deeper candidates remain allocated when backtracking and are reset before use.
    fn open(&mut self, depth: usize) -> ReductionStep {
        if depth == self.candidates.len() {
            self.candidates.push(0);
        } else if depth < self.candidates.len() {
            self.candidates[depth] = 0;
        } else {
            return ReductionStep::Possible;
        }
        self.phase = Phase::Start(depth);
        ReductionStep::Pending
    }

    fn advance(&mut self, depth: usize) -> ReductionStep {
        let Some(&state) = self.candidates.get(depth) else {
            return ReductionStep::Possible;
        };
        let Some(next) = state.checked_add(1) else {
            return ReductionStep::Possible;
        };
        self.candidates[depth] = next;
        self.phase = Phase::Start(depth);
        ReductionStep::Pending
    }

    /// Check one anchor, candidate, arena node, or guard per step.
    pub fn step(&mut self, scope: Scope<'_>, nodes: &[Node], guards: &[usize]) -> ReductionStep {
        match self.phase {
            Phase::Anchors => {
                if self.anchor >= self.row.end_guard {
                    return if self.anchors.is_empty() {
                        ReductionStep::Possible
                    } else {
                        self.open(0)
                    };
                }
                let Some(&handle) = guards.get(self.anchor) else {
                    return ReductionStep::Possible;
                };
                if let Some(anchor) = self.anchor_slot(scope.automaton, nodes, handle) {
                    if anchor.slot >= self.ranks.len() {
                        self.ranks.push(None);
                        return ReductionStep::Pending;
                    }
                    if self.ranks[anchor.slot].is_none() {
                        self.ranks[anchor.slot] = Some(self.anchors.len());
                        self.anchors.push(anchor);
                    }
                }
                self.anchor += 1;
            }
            Phase::Start(depth) => {
                let (Some(&state), Some(anchor)) =
                    (self.candidates.get(depth), self.anchors.get(depth))
                else {
                    return ReductionStep::Possible;
                };
                if state >= scope.automaton.width {
                    return if depth == 0 {
                        ReductionStep::Refuted
                    } else {
                        self.advance(depth - 1)
                    };
                }
                if matches!(
                    ground::column_member(scope.automaton, anchor.column, state),
                    Some(false)
                ) {
                    return self.advance(depth);
                }
                self.states = Vec::new();
                self.phase = Phase::Nodes(depth);
            }
            Phase::Nodes(depth) => {
                let Some(next) = self.first_node.checked_add(self.states.len()) else {
                    return ReductionStep::Possible;
                };
                if next >= self.end_node {
                    self.phase = Phase::Guards(depth, self.row.first_guard);
                } else {
                    let Some(&node) = nodes.get(next) else {
                        return ReductionStep::Possible;
                    };
                    let value = self.node_state(scope.automaton, node, depth);
                    self.states.push(value);
                }
            }
            Phase::Guards(depth, index) => {
                if index >= self.row.end_guard {
                    let next = depth + 1;
                    return if next >= self.anchors.len() {
                        ReductionStep::Possible
                    } else {
                        self.open(next)
                    };
                }
                let Some(&handle) = guards.get(index) else {
                    return ReductionStep::Possible;
                };
                if self.excludes(scope.automaton, nodes, handle) {
                    return self.advance(depth);
                }
                self.phase = match self.project(scope.automaton, nodes, handle) {
                    Some((projection, column)) => {
                        Phase::Project(depth, index, projection, column, 0)
                    }
                    None => Phase::Guards(depth, index + 1),
                };
            }
            Phase::Project(depth, index, projection, column, candidate) => {
                if candidate >= scope.automaton.width {
                    return self.advance(depth);
                }
                self.phase = if projection.rejects(scope.automaton, column, candidate) {
                    Phase::Project(depth, index, projection, column, candidate + 1)
                } else {
                    Phase::Guards(depth, index + 1)
                };
            }
        }
        ReductionStep::Pending
    }
}
