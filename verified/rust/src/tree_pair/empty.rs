//! Emptiness when the endpoint machines share one transition layout.

use super::{allows, decided, Expr, Report};
use crate::tree_automata::{self, Machine, Reachability, SymbolRow};

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Emptiness {
    Exact {
        empty: bool,
        reached: usize,
        transition_pairs: usize,
        remaining: usize,
    },
    DifferentLayout,
    SeedLimit,
    TransitionLimit,
    FrontierLimit,
    WorkLimit,
}

impl Report<'_> {
    /// Decide emptiness using a shared checked transition layout. Accepting
    /// states may vary per endpoint. Work covers layout checks, individual
    /// rows, and circuit nodes visited for each candidate state pair.
    pub fn is_empty_on(
        &self,
        carrier: Machine<'_>,
        seeds: usize,
        transitions: usize,
        work: usize,
    ) -> Emptiness {
        let (matches, work) = check_layout(&self.expression, carrier, work);
        match matches {
            None => return Emptiness::WorkLimit,
            Some(false) => return Emptiness::DifferentLayout,
            Some(true) => {}
        }
        match tree_automata::reachable_states(carrier, seeds, transitions) {
            Reachability::SeedLimit => Emptiness::SeedLimit,
            Reachability::PairLimit => Emptiness::TransitionLimit,
            Reachability::Exact { states, pairs } => {
                // The two state scans are recursive. Keep their combined stack bounded.
                if states.len() > 64 {
                    return Emptiness::FrontierLimit;
                }
                let (accepted, remaining) = any_pair(&self.expression, &states, work, 0);
                match accepted {
                    None => Emptiness::WorkLimit,
                    Some(yes) => Emptiness::Exact {
                        empty: !yes,
                        reached: states.len(),
                        transition_pairs: pairs,
                        remaining,
                    },
                }
            }
        }
    }
}

fn symbol_matches(a: &SymbolRow, b: &SymbolRow) -> bool {
    a.symbol == b.symbol && a.destination == b.destination
}

fn compare_symbols(a: &[SymbolRow], b: &[SymbolRow], mut work: usize) -> (Option<bool>, usize) {
    let mut index = 0;
    while index < a.len() {
        if work == 0 {
            return (None, work);
        }
        work -= 1;
        if !symbol_matches(&a[index], &b[index]) {
            return (Some(false), work);
        }
        index += 1;
    }
    (Some(true), work)
}

fn compare_applications(a: &[usize], b: &[usize], mut work: usize) -> (Option<bool>, usize) {
    let mut index = 0;
    while index < a.len() {
        if work == 0 {
            return (None, work);
        }
        work -= 1;
        if a[index] != b[index] {
            return (Some(false), work);
        }
        index += 1;
    }
    (Some(true), work)
}

fn same_layout(a: Machine<'_>, b: Machine<'_>, work: usize) -> (Option<bool>, usize) {
    if work == 0 {
        return (None, work);
    }
    let work = work - 1;
    let (asym, adefault, aapp, aaccept) = tree_automata::parts(a);
    let (bsym, bdefault, bapp, baccept) = tree_automata::parts(b);
    if adefault != bdefault
        || aaccept.len() != baccept.len()
        || asym.len() != bsym.len()
        || aapp.len() != bapp.len()
    {
        return (Some(false), work);
    }
    let (matches, work) = compare_symbols(asym, bsym, work);
    match matches {
        Some(true) => compare_applications(aapp, bapp, work),
        _ => (matches, work),
    }
}

fn check_leaf(
    a: Machine<'_>,
    b: Machine<'_>,
    carrier: Machine<'_>,
    work: usize,
) -> (Option<bool>, usize) {
    let (matches, work) = same_layout(a, carrier, work);
    match matches {
        Some(true) => same_layout(b, carrier, work),
        _ => (matches, work),
    }
}

fn check_layout(expression: &Expr, carrier: Machine<'_>, work: usize) -> (Option<bool>, usize) {
    if work == 0 {
        return (None, work);
    }
    let work = work - 1;
    match expression {
        Expr::Empty => (Some(true), work),
        Expr::Leaf(_, a, b) => check_leaf(a.view(), b.view(), carrier, work),
        Expr::Gate(_, a, b) => {
            let (matches, work) = check_layout(a, carrier, work);
            match matches {
                Some(true) => check_layout(b, carrier, work),
                _ => (matches, work),
            }
        }
    }
}

fn accepting(machine: Machine<'_>, state: usize) -> bool {
    let (_, _, _, accepting) = tree_automata::parts(machine);
    accepting[state]
}

fn evaluate_states(
    expression: &Expr,
    left: usize,
    right: usize,
    work: usize,
) -> (Option<bool>, usize) {
    if work == 0 {
        return (None, work);
    }
    let work = work - 1;
    match expression {
        Expr::Empty => (Some(false), work),
        Expr::Leaf(mode, a, b) => {
            let accepted =
                allows(mode, left == right) && accepting(a.view(), left) && accepting(b.view(), right);
            (Some(accepted), work)
        }
        Expr::Gate(operation, a, b) => {
            let (result, work) = evaluate_states(a, left, right, work);
            let Some(accepted) = result else {
                return (result, work);
            };
            if decided(operation, accepted) {
                (result, work)
            } else {
                evaluate_states(b, left, right, work)
            }
        }
    }
}

fn any_right(
    expression: &Expr,
    left: usize,
    states: &[usize],
    work: usize,
    index: usize,
) -> (Option<bool>, usize) {
    if index >= states.len() {
        return (Some(false), work);
    }
    let (accepted, work) = evaluate_states(expression, left, states[index], work);
    match accepted {
        Some(false) => any_right(expression, left, states, work, index + 1),
        _ => (accepted, work),
    }
}

fn any_pair(
    expression: &Expr,
    states: &[usize],
    work: usize,
    index: usize,
) -> (Option<bool>, usize) {
    if index >= states.len() {
        return (Some(false), work);
    }
    let (accepted, work) = any_right(expression, states[index], states, work, 0);
    match accepted {
        Some(false) => any_pair(expression, states, work, index + 1),
        _ => (accepted, work),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tree_automata::validate;
    use crate::tree_pair::{Combination, Mode};

    fn mask(accepting: &[bool; 2]) -> Machine<'_> {
        const SYMBOLS: [SymbolRow; 1] = [SymbolRow {
            symbol: 7,
            destination: 1,
        }];
        validate(&SYMBOLS, 0, &[0, 0, 0, 0], accepting, 1, 2).unwrap()
    }

    #[test]
    fn linked_and_independent_alternatives_have_different_joint_emptiness() {
        let other_atom = mask(&[true, false]);
        let marked_atom = mask(&[false, true]);
        let accept_all = mask(&[true, true]);
        let impossible = Report::clause(Mode::Linked, other_atom, marked_atom);
        let feasible = Report::clause(Mode::Independent, other_atom, marked_atom);
        assert!(matches!(
            impossible.is_empty_on(accept_all, 2, 4, 96),
            Emptiness::Exact {
                empty: true,
                reached: 2,
                transition_pairs: 4,
                ..
            }
        ));
        assert!(matches!(
            feasible.is_empty_on(accept_all, 2, 4, 96),
            Emptiness::Exact {
                empty: false,
                reached: 2,
                transition_pairs: 4,
                ..
            }
        ));
        let Combination::Exact(mixed) = impossible.union(feasible, 3) else {
            panic!("both alternatives fit");
        };
        let diagonal = Report::clause(Mode::Linked, accept_all, accept_all);
        let Combination::Exact(restricted) = mixed.intersection(diagonal, 5) else {
            panic!("the additional restriction fits");
        };
        assert!(matches!(
            restricted.is_empty_on(accept_all, 2, 4, 96),
            Emptiness::Exact {
                empty: true,
                reached: 2,
                transition_pairs: 4,
                ..
            }
        ));
    }

    #[test]
    fn resource_and_layout_refusals_leave_the_report_usable() {
        let yes = mask(&[true, true]);
        let square = Report::clause(Mode::Independent, yes, yes);
        let different = validate(&[], 0, &[0], &[true], 0, 1).unwrap();
        assert_eq!(
            square.is_empty_on(different, 2, 4, 64),
            Emptiness::DifferentLayout
        );
        assert_eq!(square.is_empty_on(yes, 1, 4, 64), Emptiness::SeedLimit);
        assert_eq!(
            square.is_empty_on(yes, 2, 3, 64),
            Emptiness::TransitionLimit
        );
        assert_eq!(square.is_empty_on(yes, 2, 4, 1), Emptiness::WorkLimit);
        assert_eq!(square.is_empty_on(yes, 2, 4, 13), Emptiness::WorkLimit);
        assert_eq!(
            square.is_empty_on(yes, 2, 4, 14),
            Emptiness::Exact {
                empty: false,
                reached: 2,
                transition_pairs: 4,
                remaining: 0
            }
        );
    }

    #[test]
    fn the_frontier_limit_keeps_state_scans_on_a_bounded_stack() {
        let symbols: Vec<_> = (0..64)
            .map(|symbol| SymbolRow {
                symbol,
                destination: symbol as usize + 1,
            })
            .collect();
        let layout = validate(&symbols, 0, &[0; 65 * 65], &[true; 65], 64, 65).unwrap();
        let empty = Report::empty();
        assert_eq!(
            empty.is_empty_on(layout, 65, 65 * 65, 1),
            Emptiness::FrontierLimit
        );
        assert_eq!(
            empty.is_empty_on(mask(&[true, true]), 2, 4, 5),
            Emptiness::Exact {
                empty: true,
                reached: 2,
                transition_pairs: 4,
                remaining: 0
            }
        );
    }
}
