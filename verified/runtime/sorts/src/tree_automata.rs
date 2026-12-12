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
