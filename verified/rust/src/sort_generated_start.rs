//! Start an ordinary checked search using generated source sort evidence.

use crate::{
    eval::{Expr, Unfolding},
    search::{Search, SearchInit},
    sort_decision::Declaration,
    sort_synthesis::{self, Attempt, Budget, Failure},
    tree_cardinality::Grade,
};

pub enum Startup {
    Ready(Search),
    Invalid(Unfolding),
    IllFormed(Search),
    Declined(Search, Failure),
}

fn classify_start(cursor: Search, sorts: &[Declaration], budget: Budget) -> Startup {
    if sorts.len() != 1 {
        return Startup::Declined(cursor, Failure::Unsupported);
    }
    let name = sorts[0].name;
    match sort_synthesis::classify_single_exclusion(cursor, sorts, name, budget) {
        Attempt::Exact(cursor, Grade::FiniteMany) => Startup::IllFormed(cursor),
        Attempt::Exact(cursor, _) => Startup::Ready(cursor),
        Attempt::Refused(cursor, reason) => Startup::Declined(cursor, reason),
    }
}

/// Check structural validity once and decide well-formedness using the
/// generated grade for the only declared sort. A declined compilation
/// returns the cursor produced by ordinary structural validation.
pub fn start_single_exclusion(
    unfolding: Unfolding,
    query: Expr,
    sorts: &[Declaration],
    budget: Budget,
) -> Startup {
    match Search::new_checked(unfolding, query) {
        SearchInit::Ready(cursor) => classify_start(cursor, sorts, budget),
        SearchInit::Invalid(snapshot) => Startup::Invalid(snapshot),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        search::SearchStep, sort_decision::DefaultCase, sort_regular_automata, store::Store,
        tree_cardinality, tree_cardinality_synth,
    };

    fn unfolding() -> Unfolding {
        Unfolding::new(Store::new(), Vec::new())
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
            cardinality: tree_cardinality_synth::Limits {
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
    fn generated_start_checks_structure_and_keeps_the_ordinary_cursor_on_decline() {
        let sorts = [Declaration {
            name: 7,
            cases: Vec::new(),
            default: Some(DefaultCase {
                excluded: vec![(u32::MAX, 0)],
                child_sort: Some(7),
            }),
        }];
        match start_single_exclusion(unfolding(), Expr::Zero, &sorts, budget()) {
            Startup::Ready(cursor) => {
                assert!(matches!(
                    cursor.advance_pinned(),
                    SearchStep::Complete { depth: 0, .. }
                ));
            }
            _ => panic!("the generated source sort evidence should start the cursor"),
        }
        assert!(matches!(
            start_single_exclusion(unfolding(), Expr::Call(9), &sorts, budget()),
            Startup::Invalid(_)
        ));
        let mut low = budget();
        low.reach_pairs = 35;
        match start_single_exclusion(unfolding(), Expr::Zero, &sorts, low) {
            Startup::Declined(cursor, Failure::ReachPairs) => {
                assert!(matches!(
                    cursor.advance_pinned(),
                    SearchStep::Complete { depth: 0, .. }
                ));
            }
            _ => panic!("a pair cap should preserve the ordinary cursor"),
        }
        assert!(matches!(
            start_single_exclusion(unfolding(), Expr::Zero, &[], budget()),
            Startup::Declined(_, Failure::Unsupported)
        ));
    }

    #[test]
    fn agrees_with_the_supplied_checker_on_the_same_default_sort() {
        use crate::{
            sort_automata::Shape,
            sort_mutual_automata::{Candidate, DeclarationColumn},
            sort_regular_automata::DefaultColumn,
            sort_wellformed::{self, Certificate},
            tree_automata::SymbolRow,
            tree_cardinality::{Evidence, Production, StateWitness},
        };
        let sorts = [Declaration {
            name: 7,
            cases: Vec::new(),
            default: Some(DefaultCase {
                excluded: vec![(11, 0)],
                child_sort: Some(7),
            }),
        }];
        let symbols = [SymbolRow {
            symbol: 11,
            destination: 0,
        }];
        let shapes: Vec<_> = (0..6)
            .map(|i| Shape {
                root: i / 3,
                arity: usize::from(i % 3 != 0),
            })
            .collect();
        let applications = [
            2, 1, 2, 1, 1, 2, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 2, 2, 5, 4, 5, 4, 4, 5, 5, 4, 5, 4, 4,
            5, 5, 5, 5, 5, 5, 5,
        ];
        let accepting = [false, true, false, true, true, false];
        let columns = [DeclarationColumn {
            passed: Vec::new(),
            member: accepting.to_vec(),
        }];
        let defaults = [DefaultColumn {
            uniform: vec![true, true, false, true, true, false],
        }];
        let rows = [
            (Grade::One, Production::Tracked(0), 0, Evidence::None),
            (
                Grade::Infinite,
                Production::Application(0, 3),
                1,
                Evidence::Branch(0, 3),
            ),
            (
                Grade::Infinite,
                Production::Application(0, 0),
                1,
                Evidence::Branch(2, 0),
            ),
            (Grade::Infinite, Production::Other, 0, Evidence::None),
            (
                Grade::Infinite,
                Production::Application(3, 3),
                1,
                Evidence::Branch(3, 3),
            ),
            (
                Grade::Infinite,
                Production::Application(3, 0),
                1,
                Evidence::Branch(3, 0),
            ),
        ]
        .map(|(grade, origin, reach_rank, evidence)| StateWitness {
            grade,
            origin,
            reach_rank,
            evidence,
            finite_rank: 0,
        });
        let certificate = Certificate {
            states: Candidate {
                symbols: &symbols,
                default: 3,
                applications: &applications,
                accepting: &accepting,
                shapes: &shapes,
                columns: &columns,
            },
            defaults: &defaults,
            cardinalities: &rows,
            anchor: 7,
        };
        let supplied = sort_wellformed::start(
            unfolding(),
            Expr::Zero,
            &sorts,
            certificate,
            sort_wellformed::Limits {
                sorts: budget().table,
                triples: 216,
            },
        );
        let generated = start_single_exclusion(unfolding(), Expr::Zero, &sorts, budget());
        assert!(matches!(
            supplied,
            sort_wellformed::Startup::Checked(SearchInit::Ready(_))
        ));
        assert!(matches!(generated, Startup::Ready(_)));
    }
}
