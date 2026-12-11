//! Validated deterministic bottom-up automata for source symbols and applications.

#[cfg(feature = "legacy-adapters")]
use crate::store::{Node, Store, TermId};

const MAX_STATES: usize = isize::MAX as usize / usize::BITS as usize;
pub const DEPTH_LIMIT: usize = 128;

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

#[cfg(feature = "legacy-adapters")]
pub(crate) struct OwnedMachine {
    symbols: Vec<SymbolRow>,
    default: usize,
    application: Vec<usize>,
    accepting: Vec<bool>,
}

#[cfg(feature = "legacy-adapters")]
fn snapshot_symbols(symbols: &[SymbolRow]) -> Vec<SymbolRow> {
    let mut copied = Vec::new();
    let mut index = 0;
    while index < symbols.len() {
        let row = &symbols[index];
        copied.push(SymbolRow {
            symbol: row.symbol,
            destination: row.destination,
        });
        index += 1;
    }
    copied
}

#[cfg(feature = "legacy-adapters")]
impl OwnedMachine {
    pub(crate) fn snapshot(machine: Machine<'_>) -> Self {
        Self {
            symbols: snapshot_symbols(machine.symbols),
            default: machine.default,
            application: machine.application.to_vec(),
            accepting: machine.accepting.to_vec(),
        }
    }

    pub(crate) fn view(&self) -> Machine<'_> {
        Machine {
            symbols: &self.symbols,
            default: self.default,
            application: &self.application,
            accepting: &self.accepting,
        }
    }
}

#[cfg(feature = "legacy-adapters")]
fn symbol_state(rows: &[SymbolRow], default: usize, symbol: u32) -> usize {
    let mut index = 0;
    while index < rows.len() {
        let row = &rows[index];
        if row.symbol == symbol {
            return row.destination;
        }
        index += 1;
    }
    default
}

pub(crate) fn application_state(rows: &[usize], states: usize, left: usize, right: usize) -> usize {
    rows[left * states + right]
}

#[cfg(feature = "legacy-adapters")]
impl Machine<'_> {
    pub(crate) fn transition_symbol(self, symbol: u32) -> usize {
        symbol_state(self.symbols, self.default, symbol)
    }

    pub(crate) fn transition_application(self, left: usize, right: usize) -> usize {
        application_state(self.application, self.accepting.len(), left, right)
    }
}

#[cfg(feature = "legacy-adapters")]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum TermError {
    Malformed,
    VisitLimit,
    DepthLimit,
}

#[cfg(feature = "legacy-adapters")]
fn run(
    machine: Machine<'_>,
    arena: &mut Store,
    term: TermId,
    depth: usize,
    visits: usize,
) -> (Result<usize, TermError>, usize) {
    if visits == 0 {
        return (Err(TermError::VisitLimit), visits);
    }
    if depth == 0 {
        return (Err(TermError::DepthLimit), visits);
    }
    let visits = visits - 1;
    match arena.inspect(term) {
        Some(Node::Sym(code)) => (
            Ok(symbol_state(machine.symbols, machine.default, code)),
            visits,
        ),
        Some(Node::App(left, right)) => {
            let (result, visits) = run(machine, arena, left, depth - 1, visits);
            let Ok(left_state) = result else {
                return (result, visits);
            };
            let (result, visits) = run(machine, arena, right, depth - 1, visits);
            let Ok(right_state) = result else {
                return (result, visits);
            };
            (
                Ok(application_state(
                    machine.application,
                    machine.accepting.len(),
                    left_state,
                    right_state,
                )),
                visits,
            )
        }
        Some(Node::V0 | Node::VL(_) | Node::VR(_) | Node::Nil) | None => {
            (Err(TermError::Malformed), visits)
        }
    }
}

/// Decide membership for a ground term with a bounded number of Store
/// inspections. Each symbol visit searches at most the checked symbol count.
#[cfg(feature = "legacy-adapters")]
pub fn accepts(
    machine: Machine<'_>,
    arena: &mut Store,
    term: TermId,
    visits: usize,
) -> (Result<bool, TermError>, usize) {
    let (result, remaining) = run(machine, arena, term, DEPTH_LIMIT, visits);
    match result {
        Ok(state) => (Ok(machine.accepting[state]), remaining),
        Err(error) => (Err(error), remaining),
    }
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

#[cfg(all(test, feature = "legacy-adapters"))]
mod tests {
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
        let mut arena = Store::new();
        let mark = arena.alloc(Node::Sym(u32::MAX));
        let untracked = arena.alloc(Node::Sym(3_719_208_035));
        let single = arena.alloc(Node::App(mark, untracked));
        let double = arena.alloc(Node::App(mark, single));
        assert_eq!(accepts(checked, &mut arena, untracked, 1), (Ok(true), 0));
        assert_eq!(accepts(checked, &mut arena, single, 3), (Ok(false), 0));
        assert_eq!(accepts(checked, &mut arena, double, 5), (Ok(true), 0));
        assert_eq!(
            accepts(checked, &mut arena, double, 4).0,
            Err(TermError::VisitLimit)
        );
        let variable = arena.root();
        assert_eq!(
            accepts(checked, &mut arena, variable, 1).0,
            Err(TermError::Malformed)
        );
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
