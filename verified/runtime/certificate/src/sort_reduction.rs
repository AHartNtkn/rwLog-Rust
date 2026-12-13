//! Propagate a shared variable state through normalized sort guards.

use crate::ground::{self, Automaton, Scope};
use crate::machine::Row;
use crate::span_match::{sort_requirement, PatternArena};
use rwlog_term::Node;

#[derive(Clone, Copy)]
enum Phase {
    Anchor,
    Start(usize, usize),
    Nodes(usize, usize),
    Guards(usize, usize, usize),
}

pub struct RowSortReduction {
    pub(crate) row: Row,
    first_node: usize,
    end_node: usize,
    anchor: usize,
    selected: Vec<bool>,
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
            selected: Vec::new(),
            states: Vec::new(),
            phase: Phase::Anchor,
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

    fn node_state(
        &self,
        automaton: &Automaton,
        node: Node,
        slot: usize,
        state: usize,
    ) -> Option<usize> {
        match node {
            Node::Var(variable) if variable == slot => Some(state),
            Node::Var(_) => None,
            Node::Sym(symbol) => ground::atom_state(automaton, symbol),
            Node::App(left, right) => match (self.cached(left), self.cached(right)) {
                (Some(left), Some(right)) => ground::application_state(automaton, left, right),
                _ => None,
            },
        }
    }

    fn anchor_slot(&self, automaton: &Automaton, nodes: &[Node], guard: usize) -> Option<usize> {
        let Some((argument, _)) =
            sort_requirement(automaton, PatternArena::Generated(nodes), guard)
        else {
            return None;
        };
        match nodes.get(argument) {
            Some(&Node::Var(slot)) if slot < self.row.width => Some(slot),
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

    /// Spend one credit on an anchor, an arena node, or a checked guard.
    pub fn step(&mut self, scope: Scope<'_>, nodes: &[Node], guards: &[usize]) -> ReductionStep {
        match self.phase {
            Phase::Anchor => {
                if self.anchor >= self.row.end_guard {
                    return ReductionStep::Possible;
                }
                let Some(&handle) = guards.get(self.anchor) else {
                    return ReductionStep::Possible;
                };
                if let Some(slot) = self.anchor_slot(scope.automaton, nodes, handle) {
                    if slot >= self.selected.len() {
                        self.selected.push(false);
                        return ReductionStep::Pending;
                    }
                    if !self.selected[slot] {
                        self.selected[slot] = true;
                        self.phase = Phase::Start(slot, 0);
                    }
                }
                self.anchor += 1;
            }
            Phase::Start(slot, state) => {
                if state >= scope.automaton.width {
                    return ReductionStep::Refuted;
                }
                self.states = Vec::new();
                self.phase = Phase::Nodes(slot, state);
            }
            Phase::Nodes(slot, state) => {
                let Some(next) = self.first_node.checked_add(self.states.len()) else {
                    return ReductionStep::Possible;
                };
                if next >= self.end_node {
                    self.phase = Phase::Guards(slot, state, self.row.first_guard);
                } else {
                    let Some(&node) = nodes.get(next) else {
                        return ReductionStep::Possible;
                    };
                    let value = self.node_state(scope.automaton, node, slot, state);
                    self.states.push(value);
                }
            }
            Phase::Guards(slot, state, index) => {
                if index >= self.row.end_guard {
                    // This state is consistent with what we could decide for the current slot.
                    self.phase = Phase::Anchor;
                } else {
                    let Some(&handle) = guards.get(index) else {
                        return ReductionStep::Possible;
                    };
                    self.phase = if self.excludes(scope.automaton, nodes, handle) {
                        Phase::Start(slot, state + 1)
                    } else {
                        Phase::Guards(slot, state, index + 1)
                    };
                }
            }
        }
        ReductionStep::Pending
    }
}
