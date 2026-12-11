//! Construct a sort-grade certificate while retaining the ordinary search.

use crate::{
    search::Search,
    sort_automata::{CheckError, Shape},
    sort_decision::Declaration,
    sort_mutual_automata::{Candidate, DeclarationColumn},
    sort_regular_automata::{self, DefaultColumn},
    tree_automata::{Reachability, SymbolRow},
    tree_cardinality::{self, Grade},
    tree_cardinality_synth::{self, Limits},
};

pub struct Budget {
    pub table: sort_regular_automata::Limits,
    pub reach_seeds: usize,
    pub reach_pairs: usize,
    pub origin_symbols: usize,
    pub origin_pairs: usize,
    pub cardinality: Limits,
}

pub enum Failure {
    Unsupported,
    Table(CheckError),
    ReachSeeds,
    ReachPairs,
    Origin(tree_cardinality::OriginBatchFailure),
    Cardinality(tree_cardinality_synth::Failure),
}

pub enum Attempt {
    Exact(Search, Grade),
    Refused(Search, Failure),
}

fn classify_source(
    sorts: &[Declaration],
    query: u32,
    candidate: Candidate<'_>,
    common: &[DefaultColumn],
    budget: Budget,
) -> Result<Grade, Failure> {
    let (machine, frontier) = match sort_regular_automata::discover(
        sorts,
        query,
        candidate,
        common,
        budget.table,
        budget.reach_seeds,
        budget.reach_pairs,
    ) {
        Ok(discovered) => discovered,
        Err(reason) => return Err(Failure::Table(reason)),
    };
    let states = match frontier {
        Reachability::Exact { states, .. } => states,
        Reachability::SeedLimit => return Err(Failure::ReachSeeds),
        Reachability::PairLimit => return Err(Failure::ReachPairs),
    };
    let origins = match tree_cardinality::productive_origins(
        machine,
        &states,
        budget.origin_symbols,
        budget.origin_pairs,
    ) {
        Ok(origins) => origins,
        Err(reason) => return Err(Failure::Origin(reason)),
    };
    match tree_cardinality_synth::synthesize_classify(
        machine,
        &states,
        &origins,
        budget.cardinality,
    ) {
        Ok(grade) => Ok(grade),
        Err(reason) => Err(Failure::Cardinality(reason)),
    }
}

/// Classify a named sort while keeping the existing search at the same depth.
/// The transition table is checked against the supplied declarations first.
pub fn classify(
    cursor: Search,
    sorts: &[Declaration],
    query: u32,
    candidate: Candidate<'_>,
    common: &[DefaultColumn],
    budget: Budget,
) -> Attempt {
    match classify_source(sorts, query, candidate, common, budget) {
        Ok(grade) => Attempt::Exact(cursor, grade),
        Err(reason) => Attempt::Refused(cursor, reason),
    }
}

fn single_exclusion(sorts: &[Declaration]) -> Option<(u32, u32)> {
    if sorts.len() != 1 {
        return None;
    }
    let sort = &sorts[0];
    if !sort.cases.is_empty() {
        return None;
    }
    match &sort.default {
        Some(default) => match default.child_sort {
            Some(child) if child == sort.name && default.excluded.len() == 1 => {
                let (constructor, arity) = default.excluded[0];
                if arity == 0 {
                    Some((sort.name, constructor))
                } else {
                    None
                }
            }
            _ => None,
        },
        None => None,
    }
}

fn copy_bits(bits: &[bool]) -> Vec<bool> {
    let mut result = Vec::new();
    let mut i = 0;
    while i < bits.len() {
        result.push(bits[i]);
        i += 1;
    }
    result
}

/// Compile a self-recursive default sort with one excluded atom and no
/// explicit cases. The checked table distinguishes the excluded head from
/// the open class, and tracks whether all applied arguments belong to the sort.
pub fn classify_single_exclusion(
    cursor: Search,
    sorts: &[Declaration],
    query: u32,
    budget: Budget,
) -> Attempt {
    let (name, excluded) = match single_exclusion(sorts) {
        Some(recognized) => recognized,
        None => return Attempt::Refused(cursor, Failure::Unsupported),
    };
    let symbols = [SymbolRow {
        symbol: excluded,
        destination: 0,
    }];
    let shapes = [
        Shape { root: 0, arity: 0 },
        Shape { root: 0, arity: 1 },
        Shape { root: 0, arity: 1 },
        Shape { root: 1, arity: 0 },
        Shape { root: 1, arity: 1 },
        Shape { root: 1, arity: 1 },
    ];
    let applications = [
        2, 1, 2, 1, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 5, 4, 5, 4, 4, 5, 5, 4, 5, 4, 4, 5,
        5, 5, 5, 5, 5, 5,
    ];
    let member = [false, true, false, true, true, false];
    let uniform = [true, true, false, true, true, false];
    let accepting = if name == query { member } else { [false; 6] };
    let columns = [DeclarationColumn {
        passed: Vec::new(),
        member: copy_bits(&member),
    }];
    let common = [DefaultColumn {
        uniform: copy_bits(&uniform),
    }];
    let candidate = Candidate {
        symbols: &symbols,
        default: 3,
        applications: &applications,
        shapes: &shapes,
        accepting: &accepting,
        columns: &columns,
    };
    classify(cursor, sorts, query, candidate, &common, budget)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{Expr, Unfolding},
        search::SearchStep,
        sort_decision::DefaultCase,
        store::Store,
    };

    fn cursor() -> Search {
        Search::new(Unfolding::new(Store::new(), Vec::new()), Expr::Zero)
    }

    fn budget() -> Budget {
        Budget {
            table: sort_regular_automata::Limits {
                states: 6,
                symbols: 1,
                declarations: 1,
                cases: 0,
                exclusions: 1,
                pairs: 36,
                arity: 1,
            },
            reach_seeds: 2,
            reach_pairs: 36,
            origin_symbols: 1,
            origin_pairs: 150,
            cardinality: Limits {
                verify: tree_cardinality::Limits {
                    states: 6,
                    symbols: 1,
                    pairs: 36,
                },
                sweeps: 3,
            },
        }
    }

    #[test]
    fn compiles_the_recursive_default_and_retains_every_cursor() {
        let sorts = [Declaration {
            name: 7,
            cases: Vec::new(),
            default: Some(DefaultCase {
                excluded: vec![(u32::MAX, 0)],
                child_sort: Some(7),
            }),
        }];
        let valid = classify_single_exclusion(cursor(), &sorts, 7, budget());
        match valid {
            Attempt::Exact(retained, Grade::Infinite) => assert!(matches!(
                retained.advance_pinned(),
                SearchStep::Complete { depth: 0, .. }
            )),
            _ => panic!("the recursive default accepts infinitely many terms"),
        }
        assert!(matches!(
            classify_single_exclusion(cursor(), &sorts, 9, budget()),
            Attempt::Exact(_, Grade::Empty)
        ));

        let mut low = budget();
        low.reach_pairs = 35;
        match classify_single_exclusion(cursor(), &sorts, 7, low) {
            Attempt::Refused(retained, Failure::ReachPairs) => assert!(matches!(
                retained.advance_pinned(),
                SearchStep::Complete { depth: 0, .. }
            )),
            _ => panic!("the frontier requires all 36 ordered pairs"),
        }
        let mut low = budget();
        low.origin_pairs = 149;
        assert!(matches!(
            classify_single_exclusion(cursor(), &sorts, 7, low),
            Attempt::Refused(
                _,
                Failure::Origin(tree_cardinality::OriginBatchFailure::Check(
                    tree_cardinality::Failure::Capacity
                ))
            )
        ));
        let mut low = budget();
        low.cardinality.sweeps = 1;
        assert!(matches!(
            classify_single_exclusion(cursor(), &sorts, 7, low),
            Attempt::Refused(
                _,
                Failure::Cardinality(tree_cardinality_synth::Failure::Capacity)
            )
        ));
        assert!(matches!(
            classify_single_exclusion(cursor(), &[], 7, budget()),
            Attempt::Refused(_, Failure::Unsupported)
        ));
    }
}
