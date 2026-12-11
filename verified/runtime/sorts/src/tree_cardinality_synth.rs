//! Generate finite and infinite evidence for a checked automaton.

use crate::{
    tree_automata::{self, Machine, SymbolRow},
    tree_cardinality::{self, Evidence, Grade, Production, StateWitness},
};

pub struct Limits {
    pub verify: tree_cardinality::Limits,
    /// Includes the last sweep that confirms no state changed.
    pub sweeps: usize,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Failure {
    Capacity,
    Frontier,
    MissingInfiniteBranch,
    Rejected(tree_cardinality::Failure),
}

struct Finite {
    grade: Grade,
    rank: usize,
    evidence: Evidence,
}

fn position(states: &[usize], target: usize) -> usize {
    let mut index = 0;
    while index < states.len() {
        if states[index] == target {
            return index;
        }
        index += 1;
    }
    index
}

fn empty() -> StateWitness {
    StateWitness {
        grade: Grade::Empty,
        origin: Production::Other,
        reach_rank: 0,
        finite_rank: 0,
        evidence: Evidence::None,
    }
}

fn copy_row(row: &StateWitness) -> StateWitness {
    StateWitness {
        grade: row.grade,
        origin: row.origin,
        reach_rank: row.reach_rank,
        finite_rank: row.finite_rank,
        evidence: row.evidence,
    }
}

fn initial(states: &[usize], origins: &[Production], width: usize) -> Vec<StateWitness> {
    let mut rows = Vec::new();
    let mut state = 0;
    while state < width {
        let rank = position(states, state);
        let row = if rank < origins.len() {
            StateWitness {
                grade: Grade::Infinite,
                origin: origins[rank],
                reach_rank: rank,
                finite_rank: 0,
                evidence: Evidence::None,
            }
        } else {
            empty()
        };
        rows.push(row);
        state += 1;
    }
    rows
}

fn another_symbol(symbols: &[SymbolRow], state: usize, origin: Production) -> Evidence {
    let mut i = 0;
    while i < symbols.len() {
        let candidate = Production::Tracked(i);
        if symbols[i].destination == state && !tree_cardinality::same(origin, candidate) {
            return Evidence::Distinct(candidate);
        }
        i += 1;
    }
    Evidence::None
}

fn evidence_grade(evidence: Evidence) -> Grade {
    match evidence {
        Evidence::None => Grade::One,
        _ => Grade::FiniteMany,
    }
}

fn many(grade: Grade) -> bool {
    match grade {
        Grade::FiniteMany => true,
        _ => false,
    }
}

fn max_rank(left: usize, right: usize) -> usize {
    if left > right {
        left
    } else {
        right
    }
}

fn promote(
    symbols: &[SymbolRow],
    applications: &[usize],
    rows: &[StateWitness],
    state: usize,
    origin: Production,
) -> Option<Finite> {
    let mut evidence = another_symbol(symbols, state, origin);
    let mut rank = 0;
    let mut i = 0;
    let width = rows.len();
    while i < applications.len() {
        if applications[i] == state {
            let left = i / width;
            let right = i % width;
            let a = &rows[left];
            let b = &rows[right];
            if tree_cardinality::productive(a.grade) && tree_cardinality::productive(b.grade) {
                if tree_cardinality::infinite(a.grade) || tree_cardinality::infinite(b.grade) {
                    return None;
                }
                let largest = max_rank(a.finite_rank, b.finite_rank);
                let next_rank = if largest == usize::MAX {
                    largest
                } else {
                    largest + 1
                };
                rank = max_rank(rank, next_rank);
                let candidate = Production::Application(left, right);
                if !tree_cardinality::same(origin, candidate) {
                    evidence = Evidence::Distinct(candidate);
                } else if matches!(evidence, Evidence::None) && (many(a.grade) || many(b.grade)) {
                    evidence = Evidence::Branch(left, right);
                }
            }
        }
        i += 1;
    }
    Some(Finite {
        grade: evidence_grade(evidence),
        rank,
        evidence,
    })
}

fn sweep_row(
    machine: Machine<'_>,
    rows: &[StateWitness],
    state: usize,
    row: &StateWitness,
) -> (StateWitness, bool) {
    let (symbols, default, applications, _) = tree_automata::parts(machine);
    if state != default && tree_cardinality::infinite(row.grade) {
        if let Some(finite) = promote(symbols, applications, rows, state, row.origin) {
            return (
                StateWitness {
                    grade: finite.grade,
                    origin: row.origin,
                    reach_rank: row.reach_rank,
                    finite_rank: finite.rank,
                    evidence: finite.evidence,
                },
                true,
            );
        }
    }
    (copy_row(row), false)
}

fn sweep(machine: Machine<'_>, rows: &[StateWitness]) -> (Vec<StateWitness>, bool) {
    let mut changed = false;
    let mut next = Vec::new();
    let mut state = 0;
    while state < rows.len() {
        let (row, promoted) = sweep_row(machine, rows, state, &rows[state]);
        changed = changed || promoted;
        next.push(row);
        state += 1;
    }
    (next, changed)
}

fn infinite_branch(
    applications: &[usize],
    rows: &[StateWitness],
    state: usize,
) -> Option<Evidence> {
    let width = rows.len();
    let mut i = 0;
    while i < applications.len() {
        if applications[i] == state {
            let left = i / width;
            let right = i % width;
            let a = rows[left].grade;
            let b = rows[right].grade;
            if (tree_cardinality::infinite(a) && tree_cardinality::productive(b))
                || (tree_cardinality::infinite(b) && tree_cardinality::productive(a))
            {
                return Some(Evidence::Branch(left, right));
            }
        }
        i += 1;
    }
    None
}

fn finish_row(
    machine: Machine<'_>,
    rows: &[StateWitness],
    state: usize,
    row: &StateWitness,
) -> Result<StateWitness, Failure> {
    let (_, default, applications, _) = tree_automata::parts(machine);
    if state != default && tree_cardinality::infinite(row.grade) {
        match infinite_branch(applications, rows, state) {
            Some(evidence) => Ok(StateWitness {
                grade: row.grade,
                origin: row.origin,
                reach_rank: row.reach_rank,
                finite_rank: row.finite_rank,
                evidence,
            }),
            None => Err(Failure::MissingInfiniteBranch),
        }
    } else {
        Ok(copy_row(row))
    }
}

fn finish(machine: Machine<'_>, rows: &[StateWitness]) -> Result<Vec<StateWitness>, Failure> {
    let mut result = Vec::new();
    let mut state = 0;
    loop {
        if state < rows.len() {
            match finish_row(machine, rows, state, &rows[state]) {
                Ok(row) => result.push(row),
                Err(reason) => break Err(reason),
            }
            state += 1;
        } else {
            break Ok(result);
        }
    }
}

fn generate(
    machine: Machine<'_>,
    origins: Vec<StateWitness>,
    sweeps: usize,
) -> Result<Vec<StateWitness>, Failure> {
    let mut rows = origins;
    let mut used = 0;
    loop {
        if used >= sweeps {
            break Err(Failure::Capacity);
        }
        let (next, changed) = sweep(machine, &rows);
        if !changed {
            break finish(machine, &next);
        }
        rows = next;
        used += 1;
    }
}

/// Construct and check one complete cardinality certificate. The reached
/// states and their origins are in the same discovery order.
pub fn synthesize(
    machine: Machine<'_>,
    states: &[usize],
    origins: &[Production],
    limits: Limits,
) -> Result<Vec<StateWitness>, Failure> {
    let (symbols, _, applications, accepting) = tree_automata::parts(machine);
    if states.len() != origins.len() || states.len() > accepting.len() {
        return Err(Failure::Frontier);
    }
    if accepting.len() > limits.verify.states
        || symbols.len() > limits.verify.symbols
        || applications.len() > limits.verify.pairs
    {
        return Err(Failure::Capacity);
    }
    let rows = match generate(
        machine,
        initial(states, origins, accepting.len()),
        limits.sweeps,
    ) {
        Ok(rows) => rows,
        Err(reason) => return Err(reason),
    };
    match tree_cardinality::check(machine, &rows, limits.verify) {
        Ok(_) => Ok(rows),
        Err(reason) => Err(Failure::Rejected(reason)),
    }
}

/// Construct the certificate and classify the checked acceptance mask.
pub fn synthesize_classify(
    machine: Machine<'_>,
    states: &[usize],
    origins: &[Production],
    limits: Limits,
) -> Result<Grade, Failure> {
    let (_, _, _, accepting) = tree_automata::parts(machine);
    match synthesize(machine, states, origins, limits) {
        Ok(rows) => {
            match tree_cardinality::classify(tree_cardinality::Checked { rows: &rows }, accepting) {
                Ok(grade) => Ok(grade),
                Err(reason) => Err(Failure::Rejected(reason)),
            }
        }
        Err(reason) => Err(reason),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tree_automata::Reachability;

    fn limits(sweeps: usize) -> Limits {
        Limits {
            verify: tree_cardinality::Limits {
                states: 6,
                symbols: 4,
                pairs: 36,
            },
            sweeps,
        }
    }

    #[test]
    fn generates_a_pumping_cycle_and_all_finite_grades() {
        let symbols = [
            SymbolRow {
                symbol: 10,
                destination: 3,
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
                destination: 4,
            },
        ];
        let mut applications = [0; 36];
        applications[3 * 6 + 3] = 1;
        applications[4 * 6 + 3] = 4;
        let mask = [false, true, false, false, false, false];
        let machine = tree_automata::validate(&symbols, 0, &applications, &mask, 4, 6).unwrap();
        let states = match tree_automata::reachable_states(machine, 5, 25) {
            Reachability::Exact { states, pairs: 25 } => states,
            _ => panic!("expected five reachable states"),
        };
        let origins = tree_cardinality::productive_origins(machine, &states, 4, 80)
            .ok()
            .unwrap();
        let rows = synthesize(machine, &states, &origins, limits(3)).unwrap();
        assert_eq!(rows[0].grade, Grade::Infinite);
        assert_eq!(rows[1].grade, Grade::One);
        assert_eq!(rows[2].grade, Grade::FiniteMany);
        assert_eq!(rows[3].grade, Grade::One);
        assert_eq!(rows[4].grade, Grade::Infinite);
        assert!(matches!(rows[4].evidence, Evidence::Branch(4, 3)));
        assert_eq!(rows[5].grade, Grade::Empty);
        assert_eq!(
            synthesize_classify(machine, &states, &origins, limits(3)),
            Ok(Grade::One)
        );
        assert!(matches!(
            synthesize(machine, &states, &origins, limits(2)),
            Err(Failure::Capacity)
        ));
        assert!(matches!(
            synthesize(machine, &states, &origins[..4], limits(3)),
            Err(Failure::Frontier)
        ));
        let mut bad = origins;
        bad[1] = Production::Other;
        assert!(matches!(
            synthesize(machine, &states, &bad, limits(3)),
            Err(Failure::Rejected(tree_cardinality::Failure::Invalid))
        ));
    }
}
