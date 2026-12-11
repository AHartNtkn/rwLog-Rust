//! Validated deterministic bottom-up automata for source symbols and applications.

const MAX_STATES: usize = isize::MAX as usize / usize::BITS as usize;

pub struct SymbolRow {
    pub symbol: u32,
    pub destination: usize,
}

#[derive(Clone, Copy)]
pub struct Machine<'a> {
    pub(crate) symbols: &'a [SymbolRow],
    default: usize,
    application: &'a [usize],
    pub(crate) accepting: &'a [bool],
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum TableError {
    Capacity,
    Invalid,
}

fn valid_symbol(row: &SymbolRow, previous: Option<u32>, states: usize) -> bool {
    if row.destination >= states {
        return false;
    }
    match previous {
        None => true,
        Some(key) => key < row.symbol,
    }
}

fn valid_symbols(rows: &[SymbolRow], states: usize) -> bool {
    let mut index = 0;
    let mut previous = None;
    while index < rows.len() {
        let row = &rows[index];
        if !valid_symbol(row, previous, states) {
            return false;
        }
        previous = Some(row.symbol);
        index += 1;
    }
    true
}

fn valid_application(rows: &[usize], states: usize) -> bool {
    let mut index = 0;
    while index < rows.len() {
        if rows[index] >= states {
            return false;
        }
        index += 1;
    }
    true
}

/// Check ascending distinct symbol codes, all state indices, and the
/// dimensions of the dense application and acceptance tables.
pub fn validate<'a>(
    symbols: &'a [SymbolRow],
    default: usize,
    application: &'a [usize],
    accepting: &'a [bool],
    symbol_limit: usize,
    state_limit: usize,
) -> Result<Machine<'a>, TableError> {
    let states = accepting.len();
    if symbols.len() > symbol_limit || states > state_limit || states > MAX_STATES {
        return Err(TableError::Capacity);
    }
    let Some(cells) = states.checked_mul(states) else {
        return Err(TableError::Capacity);
    };
    if default >= states || application.len() != cells {
        return Err(TableError::Invalid);
    }
    if !valid_symbols(symbols, states) || !valid_application(application, states) {
        return Err(TableError::Invalid);
    }
    Ok(Machine {
        symbols,
        default,
        application,
        accepting,
    })
}

pub(crate) fn parts(machine: Machine<'_>) -> (&[SymbolRow], usize, &[usize], &[bool]) {
    (
        machine.symbols,
        machine.default,
        machine.application,
        machine.accepting,
    )
}

pub(crate) fn application_state(rows: &[usize], states: usize, left: usize, right: usize) -> usize {
    rows[left * states + right]
}

fn contains_state(states: &[usize], state: usize) -> bool {
    let mut index = 0;
    while index < states.len() {
        if states[index] == state {
            return true;
        }
        index += 1;
    }
    false
}

fn record(states: &mut Vec<usize>, state: usize) {
    if !contains_state(states, state) {
        states.push(state);
    }
}

fn seeds(rows: &[SymbolRow], default: usize) -> Vec<usize> {
    let mut states = Vec::new();
    states.push(default);
    let mut index = 0;
    while index < rows.len() {
        record(&mut states, rows[index].destination);
        index += 1;
    }
    states
}

fn expand(
    application: &[usize],
    count: usize,
    states: &mut Vec<usize>,
    cursor: usize,
    mut work: usize,
) -> (bool, usize) {
    let state = states[cursor];
    let mut earlier = 0;
    while earlier < cursor {
        if work < 2 {
            return (false, work);
        }
        let partner = states[earlier];
        record(
            states,
            application_state(application, count, state, partner),
        );
        record(
            states,
            application_state(application, count, partner, state),
        );
        work -= 2;
        earlier += 1;
    }
    if work == 0 {
        return (false, work);
    }
    record(states, application_state(application, count, state, state));
    (true, work - 1)
}

fn rejecting(accepting: &[bool], states: &[usize]) -> bool {
    let mut index = 0;
    while index < states.len() {
        if accepting[states[index]] {
            return false;
        }
        index += 1;
    }
    true
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Emptiness {
    Exact {
        empty: bool,
        reached: usize,
        pairs: usize,
    },
    SeedLimit,
    PairLimit,
}

/// Saturate reachable states, visiting each ordered pair at the later
/// discovery index. Only application transitions count against pair_limit.
/// The separate seed allowance covers the default and all symbol rows.
pub fn is_empty(machine: Machine<'_>, seed_limit: usize, pair_limit: usize) -> Emptiness {
    if machine.symbols.len() >= seed_limit {
        return Emptiness::SeedLimit;
    }
    let mut states = seeds(machine.symbols, machine.default);
    let application = machine.application;
    let accepting = machine.accepting;
    let count = accepting.len();
    let mut cursor = 0;
    let mut work = pair_limit;
    while cursor < states.len() {
        let (advanced, remaining) = expand(application, count, &mut states, cursor, work);
        if !advanced {
            return Emptiness::PairLimit;
        }
        work = remaining;
        cursor += 1;
    }
    Emptiness::Exact {
        empty: rejecting(accepting, &states),
        reached: states.len(),
        pairs: pair_limit - work,
    }
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Reachability {
    Exact { states: Vec<usize>, pairs: usize },
    SeedLimit,
    PairLimit,
}

/// Compute the finite productive-state frontier of an already checked
/// automaton. A state is recorded once, and every ordered application of
/// recorded states is charged at the later discovery index.
pub fn reachable_states(
    machine: Machine<'_>,
    seed_limit: usize,
    pair_limit: usize,
) -> Reachability {
    if machine.symbols.len() >= seed_limit {
        return Reachability::SeedLimit;
    }
    let mut states = seeds(machine.symbols, machine.default);
    let application = machine.application;
    let count = machine.accepting.len();
    let mut cursor = 0;
    let mut work = pair_limit;
    while cursor < states.len() {
        let (advanced, remaining) = expand(application, count, &mut states, cursor, work);
        if !advanced {
            return Reachability::PairLimit;
        }
        work = remaining;
        cursor += 1;
    }
    Reachability::Exact {
        states,
        pairs: pair_limit - work,
    }
}

#[cfg(test)]
pub(crate) mod testing {
    use super::Machine;
    use crate::guard;

    pub(crate) fn atom(machine: Machine<'_>, symbol: u32) -> usize {
        machine
            .symbols
            .iter()
            .find(|row| row.symbol == symbol)
            .map_or(machine.default, |row| row.destination)
    }

    pub(crate) fn apply(machine: Machine<'_>, left: usize, right: usize) -> usize {
        guard::ground_application(machine.application, machine.accepting.len(), left, right)
    }

    pub(crate) fn state_accepts(machine: Machine<'_>, state: usize) -> bool {
        guard::ground_sort(machine.accepting, state)
    }
}

#[cfg(test)]
mod tests {
    use super::testing::{apply, atom, state_accepts};
    use super::*;

    const XOR: [usize; 4] = [0, 1, 1, 0];

    #[test]
    fn reachable_states_retains_the_exact_frontier_and_pair_budget() {
        let tracked = [SymbolRow {
            symbol: 42,
            destination: 1,
        }];
        let mut applications = [0; 16];
        applications[4] = 2;
        applications[10] = 1;
        let table = validate(&tracked, 0, &applications, &[false; 4], 1, 4).unwrap();
        assert_eq!(reachable_states(table, 1, 9), Reachability::SeedLimit);
        assert_eq!(reachable_states(table, 2, 8), Reachability::PairLimit);
        assert_eq!(
            reachable_states(table, 2, 9),
            Reachability::Exact {
                states: vec![0, 1, 2],
                pairs: 9,
            }
        );
    }

    #[test]
    fn validates_checked_tables_and_reads_open_signature_terms() {
        let symbol = [SymbolRow {
            symbol: u32::MAX,
            destination: 1,
        }];
        let checked = validate(&symbol, 0, &XOR, &[true, false], 1, 2).unwrap();
        let mark = atom(checked, u32::MAX);
        let untracked = atom(checked, 3_719_208_035);
        let single = apply(checked, mark, untracked);
        let double = apply(checked, mark, single);
        assert!(state_accepts(checked, untracked));
        assert!(!state_accepts(checked, single));
        assert!(state_accepts(checked, double));
        let duplicate = [
            SymbolRow {
                symbol: u32::MAX,
                destination: 1,
            },
            SymbolRow {
                symbol: u32::MAX,
                destination: 0,
            },
        ];
        assert!(matches!(
            validate(&duplicate, 0, &XOR, &[true, false], 2, 2),
            Err(TableError::Invalid)
        ));
        let invalid = [0, 2, 1, 0];
        assert!(matches!(
            validate(&symbol, 0, &invalid, &[true, false], 1, 2),
            Err(TableError::Invalid)
        ));
    }

    #[test]
    fn reaches_a_state_only_through_an_ordered_application_pair() {
        let rows = [0, 2, 0, 1, 1, 1, 2, 2, 2];
        let symbol = [SymbolRow {
            symbol: 33,
            destination: 1,
        }];
        let live = validate(&symbol, 0, &rows, &[false, false, true], 1, 3).unwrap();
        let empty = validate(&symbol, 0, &rows, &[false, false, false], 1, 3).unwrap();
        assert_eq!(is_empty(live, 1, 9), Emptiness::SeedLimit);
        assert_eq!(is_empty(live, 2, 8), Emptiness::PairLimit);
        assert_eq!(
            is_empty(live, 2, 9),
            Emptiness::Exact {
                empty: false,
                reached: 3,
                pairs: 9
            }
        );
        assert_eq!(
            is_empty(empty, 2, 9),
            Emptiness::Exact {
                empty: true,
                reached: 3,
                pairs: 9
            }
        );
    }
}
