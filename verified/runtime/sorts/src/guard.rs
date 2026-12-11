//! Constraint dispatch over the root shape read by the runtime.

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
