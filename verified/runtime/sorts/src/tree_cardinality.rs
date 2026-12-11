//! Check cardinality certificates for a validated dense tree automaton.

use crate::tree_automata::{self, Machine, SymbolRow};

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Grade {
    Empty,
    One,
    FiniteMany,
    Infinite,
}

#[derive(Clone, Copy)]
pub enum Production {
    Tracked(usize),
    Other,
    Application(usize, usize),
}

#[derive(Clone, Copy)]
pub enum Evidence {
    None,
    Distinct(Production),
    Branch(usize, usize),
}

pub struct StateWitness {
    pub grade: Grade,
    /// A production whose children have strictly smaller reach ranks.
    pub origin: Production,
    pub reach_rank: usize,
    /// A productive application into a finite state decreases this rank
    /// in both children.
    pub finite_rank: usize,
    pub evidence: Evidence,
}

pub struct Limits {
    pub states: usize,
    pub symbols: usize,
    pub pairs: usize,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Failure {
    Invalid,
    Capacity,
}

pub struct Checked<'a> {
    pub(crate) rows: &'a [StateWitness],
}

pub(crate) fn productive(grade: Grade) -> bool {
    match grade {
        Grade::Empty => false,
        _ => true,
    }
}

pub(crate) fn one(grade: Grade) -> bool {
    match grade {
        Grade::One => true,
        _ => false,
    }
}

fn many(grade: Grade) -> bool {
    match grade {
        Grade::FiniteMany => true,
        _ => false,
    }
}

pub(crate) fn infinite(grade: Grade) -> bool {
    match grade {
        Grade::Infinite => true,
        _ => false,
    }
}

pub(crate) fn same(left: Production, right: Production) -> bool {
    match (left, right) {
        (Production::Tracked(a), Production::Tracked(b)) => a == b,
        (Production::Other, Production::Other) => true,
        (Production::Application(a, b), Production::Application(c, d)) => a == c && b == d,
        _ => false,
    }
}

fn app_produces(
    rows: &[StateWitness],
    applications: &[usize],
    target: usize,
    left: usize,
    right: usize,
) -> bool {
    let states = rows.len();
    if left >= states || right >= states {
        return false;
    }
    productive(rows[left].grade)
        && productive(rows[right].grade)
        && applications[left * states + right] == target
}

fn produces(
    symbols: &[SymbolRow],
    default: usize,
    applications: &[usize],
    rows: &[StateWitness],
    target: usize,
    production: Production,
) -> bool {
    match production {
        Production::Tracked(index) => index < symbols.len() && symbols[index].destination == target,
        Production::Other => target == default,
        Production::Application(left, right) => {
            app_produces(rows, applications, target, left, right)
        }
    }
}

fn ranks_descend(rows: &[StateWitness], origin: Production, rank: usize) -> bool {
    match origin {
        Production::Application(left, right) => {
            rows[left].reach_rank < rank && rows[right].reach_rank < rank
        }
        _ => true,
    }
}

fn singleton_children(rows: &[StateWitness], origin: Production) -> bool {
    match origin {
        Production::Application(left, right) => one(rows[left].grade) && one(rows[right].grade),
        _ => true,
    }
}

fn branch_child(grade: Grade, need_infinite: bool) -> bool {
    if need_infinite {
        infinite(grade)
    } else {
        many(grade)
    }
}

fn branch(
    rows: &[StateWitness],
    applications: &[usize],
    state: usize,
    left: usize,
    right: usize,
    need_infinite: bool,
) -> bool {
    app_produces(rows, applications, state, left, right)
        && (branch_child(rows[left].grade, need_infinite)
            || branch_child(rows[right].grade, need_infinite))
}

fn check_state(
    symbols: &[SymbolRow],
    default: usize,
    applications: &[usize],
    rows: &[StateWitness],
    state: usize,
) -> bool {
    let witness = &rows[state];
    if !productive(witness.grade) {
        return true;
    }
    if !produces(symbols, default, applications, rows, state, witness.origin) {
        return false;
    }
    if !ranks_descend(rows, witness.origin, witness.reach_rank) {
        return false;
    }
    match witness.grade {
        Grade::Empty => false,
        Grade::One => singleton_children(rows, witness.origin),
        Grade::FiniteMany => match witness.evidence {
            Evidence::Distinct(second) => {
                !same(witness.origin, second)
                    && produces(symbols, default, applications, rows, state, second)
            }
            Evidence::Branch(left, right) => branch(rows, applications, state, left, right, false),
            Evidence::None => false,
        },
        Grade::Infinite => {
            if state == default {
                return true;
            }
            match witness.evidence {
                Evidence::Branch(left, right) => {
                    branch(rows, applications, state, left, right, true)
                }
                _ => false,
            }
        }
    }
}

fn check_states(
    symbols: &[SymbolRow],
    default: usize,
    applications: &[usize],
    rows: &[StateWitness],
) -> bool {
    let mut state = 0;
    while state < rows.len() {
        if !check_state(symbols, default, applications, rows, state) {
            return false;
        }
        state += 1;
    }
    true
}

fn check_symbols(symbols: &[SymbolRow], default: usize, rows: &[StateWitness]) -> bool {
    if !infinite(rows[default].grade) {
        return false;
    }
    let mut index = 0;
    while index < symbols.len() {
        let row = &rows[symbols[index].destination];
        if !productive(row.grade)
            || (one(row.grade) && !same(row.origin, Production::Tracked(index)))
        {
            return false;
        }
        index += 1;
    }
    true
}

fn check_pair(rows: &[StateWitness], left: usize, right: usize, target: usize) -> bool {
    let l = &rows[left];
    let r = &rows[right];
    if !productive(l.grade) || !productive(r.grade) {
        return true;
    }
    let row = &rows[target];
    if infinite(row.grade) {
        return true;
    }
    productive(row.grade)
        && !infinite(l.grade)
        && !infinite(r.grade)
        && l.finite_rank < row.finite_rank
        && r.finite_rank < row.finite_rank
        && (!one(row.grade) || same(row.origin, Production::Application(left, right)))
}

fn check_pairs(rows: &[StateWitness], applications: &[usize]) -> bool {
    let states = rows.len();
    let mut index = 0;
    while index < applications.len() {
        if !check_pair(rows, index / states, index % states, applications[index]) {
            return false;
        }
        index += 1;
    }
    true
}

/// Verify the submitted grade for every state with at most one scan of
/// the state, tracked-symbol, and ordered application tables.
pub fn check<'a>(
    machine: Machine<'_>,
    rows: &'a [StateWitness],
    limits: Limits,
) -> Result<Checked<'a>, Failure> {
    let (symbols, default, applications, accepting) = tree_automata::parts(machine);
    if accepting.len() > limits.states
        || symbols.len() > limits.symbols
        || applications.len() > limits.pairs
    {
        return Err(Failure::Capacity);
    }
    if rows.len() != accepting.len() {
        return Err(Failure::Invalid);
    }
    if !check_symbols(symbols, default, rows) || !check_pairs(rows, applications) {
        return Err(Failure::Invalid);
    }
    if !check_states(symbols, default, applications, rows) {
        return Err(Failure::Invalid);
    }
    Ok(Checked { rows })
}

fn merge(left: Grade, right: Grade) -> Grade {
    match (left, right) {
        (Grade::Infinite, _) | (_, Grade::Infinite) => Grade::Infinite,
        (Grade::Empty, value) | (value, Grade::Empty) => value,
        _ => Grade::FiniteMany,
    }
}

/// Classify an acceptance mask on the checked states.
pub fn classify(checked: Checked<'_>, accepting: &[bool]) -> Result<Grade, Failure> {
    if accepting.len() != checked.rows.len() {
        return Err(Failure::Invalid);
    }
    let mut state = 0;
    let mut grade = Grade::Empty;
    while state < accepting.len() {
        if accepting[state] {
            grade = merge(grade, checked.rows[state].grade);
        }
        state += 1;
    }
    Ok(grade)
}

fn symbol_origin(symbols: &[SymbolRow], target: usize) -> Option<Production> {
    let mut index = 0;
    while index < symbols.len() {
        if symbols[index].destination == target {
            return Some(Production::Tracked(index));
        }
        index += 1;
    }
    None
}

fn earlier_pair(
    applications: &[usize],
    width: usize,
    states: &[usize],
    target: usize,
    rank: usize,
    pairs: usize,
) -> Result<Option<Production>, Failure> {
    let mut index = 0;
    while index < pairs {
        let left = states[index / rank];
        let right = states[index % rank];
        if left >= width || right >= width {
            return Err(Failure::Invalid);
        }
        if tree_automata::application_state(applications, width, left, right) == target {
            return Ok(Some(Production::Application(left, right)));
        }
        index += 1;
    }
    Ok(None)
}

/// Reconstruct one ranked origin using a prefix of the discovered states.
/// A successful application origin uses strictly earlier left and right
/// states. Returning no origin does not certify lack of productive terms;
/// it records that the supplied prefix has no suitable producer.
pub fn productive_origin(
    machine: Machine<'_>,
    states: &[usize],
    rank: usize,
    symbol_limit: usize,
    pair_limit: usize,
) -> Result<Option<Production>, Failure> {
    let (symbols, default, applications, accepting) = tree_automata::parts(machine);
    if rank >= states.len() {
        return Err(Failure::Invalid);
    }
    let target = states[rank];
    let width = accepting.len();
    if target >= width {
        return Err(Failure::Invalid);
    }
    if target == default {
        return Ok(Some(Production::Other));
    }
    if symbols.len() > symbol_limit {
        return Err(Failure::Capacity);
    }
    if let Some(origin) = symbol_origin(symbols, target) {
        return Ok(Some(origin));
    }
    if rank == 0 {
        return Ok(None);
    }
    if pair_limit / rank < rank {
        return Err(Failure::Capacity);
    }
    earlier_pair(applications, width, states, target, rank, rank * rank)
}

pub enum OriginBatchFailure {
    Missing(usize),
    Check(Failure),
}

/// Construct an origin for every state in discovery order. The total
/// ordered-pair allowance is divided equally among the origin searches.
pub fn productive_origins(
    machine: Machine<'_>,
    states: &[usize],
    symbol_limit: usize,
    pair_allowance: usize,
) -> Result<Vec<Production>, OriginBatchFailure> {
    let mut origins = Vec::new();
    if states.is_empty() {
        return Ok(origins);
    }
    let pair_limit = pair_allowance / states.len();
    let mut rank = 0;
    loop {
        if rank < states.len() {
            match productive_origin(machine, states, rank, symbol_limit, pair_limit) {
                Ok(Some(production)) => origins.push(production),
                Ok(None) => break Err(OriginBatchFailure::Missing(rank)),
                Err(reason) => break Err(OriginBatchFailure::Check(reason)),
            }
            rank += 1;
        } else {
            break Ok(origins);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reconstructs_an_origin_only_with_earlier_productive_children() {
        let tracked = [SymbolRow {
            symbol: 42,
            destination: 1,
        }];
        let mut applications = [0; 16];
        applications[4] = 2;
        let table = tree_automata::validate(&tracked, 0, &applications, &[false; 4], 1, 4).unwrap();
        assert!(matches!(
            productive_origin(table, &[0, 1, 2], 0, 0, 0),
            Ok(Some(Production::Other))
        ));
        assert!(matches!(
            productive_origin(table, &[0, 1, 2], 1, 1, 0),
            Ok(Some(Production::Tracked(0)))
        ));
        assert!(matches!(
            productive_origin(table, &[0, 1, 2], 2, 1, 4),
            Ok(Some(Production::Application(1, 0)))
        ));
        assert!(matches!(
            productive_origin(table, &[0, 1, 2], 2, 1, 3),
            Err(Failure::Capacity)
        ));
        assert!(matches!(
            productive_origin(table, &[0, 2, 1], 1, 1, 4),
            Ok(None)
        ));
        let origins = productive_origins(table, &[0, 1, 2], 1, 12).ok().unwrap();
        assert!(matches!(
            origins.as_slice(),
            [
                Production::Other,
                Production::Tracked(0),
                Production::Application(1, 0)
            ]
        ));
        assert!(matches!(
            productive_origins(table, &[0, 1, 2], 1, 11),
            Err(OriginBatchFailure::Check(Failure::Capacity))
        ));
        assert!(matches!(
            productive_origins(table, &[0, 2, 1], 1, 12),
            Err(OriginBatchFailure::Missing(1))
        ));
    }

    #[test]
    fn checks_open_and_pumping_infinity_and_finite_ambiguity() {
        let symbols = [
            SymbolRow {
                symbol: 10,
                destination: 1,
            },
            SymbolRow {
                symbol: 11,
                destination: 2,
            },
            SymbolRow {
                symbol: 12,
                destination: 2,
            },
            SymbolRow {
                symbol: 13,
                destination: 3,
            },
        ];
        let mut applications = [0; 25];
        applications[6] = 2;
        applications[16] = 3;
        let machine = match tree_automata::validate(&symbols, 0, &applications, &[false; 5], 4, 5) {
            Ok(machine) => machine,
            Err(error) => panic!("invalid fixture: {error:?}"),
        };
        let mut rows = [
            StateWitness {
                grade: Grade::Infinite,
                origin: Production::Other,
                reach_rank: 0,
                finite_rank: 0,
                evidence: Evidence::None,
            },
            StateWitness {
                grade: Grade::One,
                origin: Production::Tracked(0),
                reach_rank: 0,
                finite_rank: 0,
                evidence: Evidence::None,
            },
            StateWitness {
                grade: Grade::FiniteMany,
                origin: Production::Tracked(1),
                reach_rank: 0,
                finite_rank: 1,
                evidence: Evidence::Distinct(Production::Tracked(2)),
            },
            StateWitness {
                grade: Grade::Infinite,
                origin: Production::Tracked(3),
                reach_rank: 0,
                finite_rank: 0,
                evidence: Evidence::Branch(3, 1),
            },
            StateWitness {
                grade: Grade::Empty,
                origin: Production::Other,
                reach_rank: 0,
                finite_rank: 0,
                evidence: Evidence::None,
            },
        ];
        let limits = |pairs| Limits {
            states: 5,
            symbols: 4,
            pairs,
        };
        assert!(matches!(
            check(machine, &rows, limits(24)),
            Err(Failure::Capacity)
        ));
        let grading = |mask: [bool; 5]| classify(check(machine, &rows, limits(25)).unwrap(), &mask);
        assert_eq!(
            grading([false, false, false, false, true]),
            Ok(Grade::Empty)
        );
        assert_eq!(grading([false, true, false, false, true]), Ok(Grade::One));
        assert_eq!(
            grading([false, false, true, false, false]),
            Ok(Grade::FiniteMany)
        );
        assert_eq!(
            grading([false, false, false, true, false]),
            Ok(Grade::Infinite)
        );
        assert_eq!(
            grading([true, false, false, false, false]),
            Ok(Grade::Infinite)
        );

        rows[3].grade = Grade::One;
        assert!(matches!(
            check(machine, &rows, limits(25)),
            Err(Failure::Invalid)
        ));
    }
}
