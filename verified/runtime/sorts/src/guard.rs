//! Constraint dispatch over the root shape read by the runtime.

use crate::filter::GuardStep;

/// A unary observation uses a checked column index when its name is declared.
/// The Boolean in a binary observation records the literal disequality head.
pub enum GuardHeadObservation {
    Open,
    Atom,
    Unary(Option<usize>, usize),
    EmptyUnary(usize),
    Binary(bool, usize, usize),
    OverApplied,
}

pub enum GuardRouteDecision {
    Residual,
    Refuted,
    Sort(usize, usize),
    Different(usize, usize),
}

pub fn classify(head: GuardHeadObservation) -> GuardRouteDecision {
    match head {
        GuardHeadObservation::Open => GuardRouteDecision::Residual,
        GuardHeadObservation::Atom
        | GuardHeadObservation::OverApplied
        | GuardHeadObservation::Unary(None, _)
        | GuardHeadObservation::EmptyUnary(_) => GuardRouteDecision::Refuted,
        GuardHeadObservation::Unary(Some(column), argument) => {
            GuardRouteDecision::Sort(column, argument)
        }
        GuardHeadObservation::Binary(is_disequality, left, right) => {
            if is_disequality && left != right {
                GuardRouteDecision::Different(left, right)
            } else {
                GuardRouteDecision::Refuted
            }
        }
    }
}

#[derive(Clone, Copy)]
pub enum GroundCheck {
    Sort { column: usize, argument: usize },
    Different { left: usize, right: usize },
}

#[derive(Clone, Copy)]
pub enum GuardPhase<Scan> {
    Head(Scan),
    Ground(GroundCheck),
    Ready(GuardStep),
}

pub enum HeadStep<Scan> {
    Pending(Scan),
    Observed(GuardHeadObservation),
}

pub trait GuardWork<Scan, Error> {
    fn inspect(&self, scan: Scan) -> Result<HeadStep<Scan>, Error>;
    fn seed(&mut self, check: GroundCheck) -> Result<(), Error>;
    fn ground(&mut self, check: GroundCheck) -> Result<Option<GuardStep>, Error>;
}

/// Advance the current constraint by one inspection or ground traversal frame.
pub fn step<Scan: Copy, Error, Host: GuardWork<Scan, Error>>(
    phase: &mut GuardPhase<Scan>,
    host: &mut Host,
) -> Result<(), Error> {
    match *phase {
        GuardPhase::Head(scan) => {
            let check = match host.inspect(scan)? {
                HeadStep::Pending(next) => {
                    *phase = GuardPhase::Head(next);
                    return Ok(());
                }
                HeadStep::Observed(head) => match classify(head) {
                    GuardRouteDecision::Residual => {
                        *phase = GuardPhase::Ready(GuardStep::Residual);
                        return Ok(());
                    }
                    GuardRouteDecision::Refuted => {
                        *phase = GuardPhase::Ready(GuardStep::Holds(false));
                        return Ok(());
                    }
                    GuardRouteDecision::Sort(column, argument) => {
                        GroundCheck::Sort { column, argument }
                    }
                    GuardRouteDecision::Different(left, right) => {
                        GroundCheck::Different { left, right }
                    }
                },
            };
            host.seed(check)?;
            *phase = GuardPhase::Ground(check);
        }
        GuardPhase::Ground(check) => {
            if let Some(result) = host.ground(check)? {
                *phase = GuardPhase::Ready(result);
            }
        }
        GuardPhase::Ready(_) => {}
    }
    Ok(())
}

/// Read the accepting bit at a checked ground automaton state.
pub fn ground_sort(column: &[bool], state: usize) -> bool {
    column[state]
}

/// Read the application transition of the checked row-major table.
pub fn ground_application(table: &[usize], width: usize, left: usize, right: usize) -> usize {
    crate::tree_automata::application_state(table, width, left, right)
}

/// Every source term lands in a state of its checked sort table.
pub fn column_empty(column: &[bool]) -> bool {
    let mut state = 0;
    while state < column.len() {
        if column[state] {
            return false;
        }
        state += 1;
    }
    true
}

/// Ground term handles in the calling arena are interned by syntax.
pub fn ground_different(left: usize, right: usize) -> bool {
    left != right
}

#[derive(Clone, Copy)]
pub enum HiddenGroupStep {
    Continue { state: usize, guard: usize },
    Witness,
    Empty,
    Invalid,
}

/// Test one sort membership bit for one hidden variable's intersection.
pub fn hidden_group_step(
    members: &[Vec<bool>],
    columns: &[usize],
    width: usize,
    state: usize,
    test: usize,
) -> HiddenGroupStep {
    if state >= width {
        return HiddenGroupStep::Empty;
    }
    let Some(&column) = columns.get(test) else {
        return HiddenGroupStep::Invalid;
    };
    let Some(row) = members.get(column) else {
        return HiddenGroupStep::Invalid;
    };
    let Some(&accepted) = row.get(state) else {
        return HiddenGroupStep::Invalid;
    };
    if !accepted {
        return HiddenGroupStep::Continue {
            state: state + 1,
            guard: 0,
        };
    }
    let next = test + 1;
    if next == columns.len() {
        HiddenGroupStep::Witness
    } else {
        HiddenGroupStep::Continue { state, guard: next }
    }
}
