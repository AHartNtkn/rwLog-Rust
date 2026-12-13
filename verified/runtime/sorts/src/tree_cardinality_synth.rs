//! Generate finite and infinite evidence for a checked automaton.

use crate::{
    tree_automata::{self, Machine},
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

fn empty() -> StateWitness {
    StateWitness {
        grade: Grade::Empty,
        origin: Production::Other,
        reach_rank: 0,
        finite_rank: 0,
        evidence: Evidence::None,
    }
}

fn initial(states: &[usize], origins: &[Production], width: usize) -> Vec<StateWitness> {
    let mut rows: Vec<_> = (0..width).map(|_| empty()).collect();
    for (reach_rank, (&state, &origin)) in states.iter().zip(origins).enumerate() {
        if let Some(row) = rows.get_mut(state) {
            if !tree_cardinality::productive(row.grade) {
                *row = StateWitness {
                    grade: Grade::Infinite,
                    origin,
                    reach_rank,
                    finite_rank: 0,
                    evidence: Evidence::None,
                };
            }
        }
    }
    rows
}

fn generate(
    machine: Machine<'_>,
    mut rows: Vec<StateWitness>,
    sweeps: usize,
) -> Result<Vec<StateWitness>, Failure> {
    if sweeps == 0 {
        return Err(Failure::Capacity);
    }
    let (symbols, default, applications, _) = tree_automata::parts(machine);
    let width = rows.len();
    let mut parents = vec![Vec::new(); width];
    let mut unresolved = vec![0usize; width];

    for (index, symbol) in symbols.iter().enumerate() {
        let row = &mut rows[symbol.destination];
        let production = Production::Tracked(index);
        if !tree_cardinality::same(row.origin, production) {
            row.evidence = Evidence::Distinct(production);
        }
    }

    // A productive application keeps its target unresolved until both children
    // become finite. Repeated children contribute both occurrences.
    for (index, &target) in applications.iter().enumerate() {
        let left = index / width;
        let right = index % width;
        if target == default
            || !tree_cardinality::productive(rows[target].grade)
            || !tree_cardinality::productive(rows[left].grade)
            || !tree_cardinality::productive(rows[right].grade)
        {
            continue;
        }
        parents[left].push(index);
        parents[right].push(index);
        unresolved[target] += 2;
        let production = Production::Application(left, right);
        if !tree_cardinality::same(rows[target].origin, production) {
            rows[target].evidence = Evidence::Distinct(production);
        }
    }

    let mut ready: Vec<_> = (0..width)
        .filter(|&state| {
            state != default
                && tree_cardinality::productive(rows[state].grade)
                && unresolved[state] == 0
        })
        .collect();
    while let Some(state) = ready.pop() {
        let row = &mut rows[state];
        let rank = row.finite_rank;
        // Rank zero states were promoted in the first sweep. The old limit
        // also included a last sweep that confirms no more promotions.
        if rank >= sweeps - 1 {
            return Err(Failure::Capacity);
        }
        row.grade = match row.evidence {
            Evidence::None => Grade::One,
            _ => Grade::FiniteMany,
        };
        let many = matches!(row.grade, Grade::FiniteMany);

        for &index in &parents[state] {
            let target = applications[index];
            let parent = &mut rows[target];
            parent.finite_rank = parent.finite_rank.max(rank + 1);
            if many && matches!(parent.evidence, Evidence::None) {
                parent.evidence = Evidence::Branch(index / width, index % width);
            }
            unresolved[target] -= 1;
            if unresolved[target] == 0 {
                ready.push(target);
            }
        }
    }

    // Any remaining productive state has an infinite child on an unresolved
    // application. Record that edge as the pumping witness.
    for (child, uses) in parents.into_iter().enumerate() {
        if tree_cardinality::infinite(rows[child].grade) {
            for index in uses {
                let target = applications[index];
                rows[target].evidence = Evidence::Branch(index / width, index % width);
            }
        }
    }
    for (state, row) in rows.iter().enumerate() {
        if state != default
            && tree_cardinality::infinite(row.grade)
            && !matches!(row.evidence, Evidence::Branch(_, _))
        {
            return Err(Failure::MissingInfiniteBranch);
        }
    }
    Ok(rows)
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
    use crate::tree_automata::{Reachability, SymbolRow};

    fn limits(sweeps: usize) -> Limits {
        Limits {
            verify: tree_cardinality::Limits {
                states: 7,
                symbols: 4,
                pairs: 49,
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
        let mut applications = [0; 49];
        applications[3 * 7 + 3] = 1;
        applications[4 * 7 + 3] = 4;
        // A single production with two occurrences of a finite-many child.
        applications[2 * 7 + 2] = 6;
        let mask = [false, true, false, false, false, false, false];
        let machine = tree_automata::validate(&symbols, 0, &applications, &mask, 4, 7).unwrap();
        let states = match tree_automata::reachable_states(machine, 6, 36) {
            Reachability::Exact { states, pairs: 36 } => states,
            _ => panic!("expected six reachable states"),
        };
        let origins = tree_cardinality::productive_origins(machine, &states, 4, 216)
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
        assert_eq!(rows[6].grade, Grade::FiniteMany);
        assert!(matches!(rows[6].evidence, Evidence::Branch(2, 2)));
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
