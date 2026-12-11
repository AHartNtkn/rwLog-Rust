//! Check the source sort condition against a supplied finite certificate.

use crate::{
    sort_automata::CheckError,
    sort_decision::Declaration,
    sort_mutual_automata::{Candidate, DeclarationColumn},
    sort_regular_automata::{self, DefaultColumn},
    tree_cardinality::{self, StateWitness},
};

pub struct Certificate<'a> {
    pub states: Candidate<'a>,
    pub defaults: &'a [DefaultColumn],
    pub cardinalities: &'a [StateWitness],
    /// The name represented by the candidate's acceptance column.
    pub anchor: u32,
}

pub struct Limits {
    pub sorts: sort_regular_automata::Limits,
    /// Bounds the number of ordered (left, right, possible cover) triples.
    pub triples: usize,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Failure {
    SortCertificate(CheckError),
    Cardinality(tree_cardinality::Failure),
    Capacity,
}

fn covers(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    left: usize,
    right: usize,
    cover: usize,
) -> bool {
    let mut index = 0;
    while index < sorts.len() {
        let key = Some(sorts[index].name);
        if sort_regular_automata::satisfies(sorts, columns, key, left)
            && sort_regular_automata::satisfies(sorts, columns, key, right)
            && !sort_regular_automata::satisfies(sorts, columns, key, cover)
        {
            return false;
        }
        index += 1;
    }
    true
}

fn find_cover(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    rows: &[StateWitness],
    left: usize,
    right: usize,
) -> bool {
    let mut state = 0;
    while state < rows.len() {
        if tree_cardinality::infinite(rows[state].grade)
            && covers(sorts, columns, left, right, state)
        {
            return true;
        }
        state += 1;
    }
    false
}

fn needs_cover(rows: &[StateWitness], left: usize, right: usize) -> bool {
    let l = rows[left].grade;
    let r = rows[right].grade;
    tree_cardinality::productive(l)
        && tree_cardinality::productive(r)
        && (left != right || !tree_cardinality::one(l))
}

fn check_pairs(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    rows: &[StateWitness],
    pairs: usize,
) -> bool {
    let states = rows.len();
    let mut index = 0;
    while index < pairs {
        let left = index / states;
        let right = index % states;
        if needs_cover(rows, left, right) && !find_cover(sorts, columns, rows, left, right) {
            return false;
        }
        index += 1;
    }
    true
}

/// Check every conjunction of source sorts through the common sorts of
/// pairs of productive states.
pub fn check(
    sorts: &[Declaration],
    certificate: Certificate<'_>,
    limits: Limits,
) -> Result<bool, Failure> {
    if sorts.is_empty() {
        return Ok(true);
    }
    let states = certificate.states.shapes.len();
    let pairs = certificate.states.applications.len();
    let Some(triples) = pairs.checked_mul(states) else {
        return Err(Failure::Capacity);
    };
    if triples > limits.triples {
        return Err(Failure::Capacity);
    }
    let cardinality_limits = tree_cardinality::Limits {
        states: limits.sorts.states,
        symbols: limits.sorts.symbols,
        pairs: limits.sorts.pairs,
    };
    let machine = match sort_regular_automata::check(
        sorts,
        certificate.anchor,
        certificate.states,
        certificate.defaults,
        limits.sorts,
    ) {
        Ok(machine) => machine,
        Err(reason) => return Err(Failure::SortCertificate(reason)),
    };
    let checked =
        match tree_cardinality::check(machine, certificate.cardinalities, cardinality_limits) {
            Ok(checked) => checked,
            Err(reason) => return Err(Failure::Cardinality(reason)),
        };
    Ok(check_pairs(
        sorts,
        certificate.states.columns,
        checked.rows,
        pairs,
    ))
}

fn all_inhabited(rows: &[StateWitness]) -> bool {
    let mut state = 0;
    while state < rows.len() {
        if !tree_cardinality::productive(rows[state].grade) {
            return false;
        }
        state += 1;
    }
    true
}

/// Check the certificate for a prepared table whose states can be used as
/// witnesses by hidden-sort projection.
pub fn check_prepared(
    sorts: &[Declaration],
    certificate: Certificate<'_>,
    limits: Limits,
) -> Result<bool, Failure> {
    let cardinalities = certificate.cardinalities;
    let accepted = check(sorts, certificate, limits)?;
    if accepted && !sorts.is_empty() && !all_inhabited(cardinalities) {
        return Err(Failure::Cardinality(tree_cardinality::Failure::Invalid));
    }
    Ok(accepted)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        sort_automata::Shape,
        sort_decision::Case,
        tree_automata::SymbolRow,
        tree_cardinality::{Evidence, Grade, Production},
    };

    fn example(two: bool, triples: usize) -> Result<bool, Failure> {
        let mut cases = vec![Case {
            constructor: 10,
            children: vec![],
        }];
        if two {
            cases.push(Case {
                constructor: 11,
                children: vec![],
            });
        }
        let width = cases.len();
        let sorts = [Declaration {
            name: 7,
            cases,
            default: None,
        }];
        let symbols = [
            SymbolRow {
                symbol: 10,
                destination: 0,
            },
            SymbolRow {
                symbol: 11,
                destination: 2,
            },
        ];
        let shapes: Vec<_> = (0..6)
            .map(|state| Shape {
                root: state / 2,
                arity: state % 2,
            })
            .collect();
        let applications: Vec<_> = (0..6)
            .flat_map(|left| (0..6).map(move |_| left / 2 * 2 + 1))
            .collect();
        let accepting = [true, false, two, false, false, false];
        let columns = [DeclarationColumn {
            passed: vec![true; 6 * width],
            member: accepting.to_vec(),
        }];
        let common = [DefaultColumn {
            uniform: vec![true; 6],
        }];
        let cardinalities: Vec<_> = (0..6)
            .map(|state| {
                let (grade, origin, reach_rank, evidence) = match state {
                    0 | 2 => (
                        Grade::One,
                        Production::Tracked(state / 2),
                        0,
                        Evidence::None,
                    ),
                    4 => (Grade::Infinite, Production::Other, 0, Evidence::None),
                    _ => (
                        Grade::Infinite,
                        Production::Application(state - 1, 4),
                        1,
                        Evidence::Branch(state - 1, 4),
                    ),
                };
                StateWitness {
                    grade,
                    origin,
                    reach_rank,
                    finite_rank: 0,
                    evidence,
                }
            })
            .collect();
        let certificate = || Certificate {
            anchor: 7,
            states: Candidate {
                symbols: &symbols,
                default: 4,
                applications: &applications,
                shapes: &shapes,
                accepting: &accepting,
                columns: &columns,
            },
            defaults: &common,
            cardinalities: &cardinalities,
        };
        let limits = || Limits {
            sorts: sort_regular_automata::Limits {
                states: 6,
                symbols: 2,
                declarations: 1,
                cases: width,
                exclusions: 0,
                pairs: 36,
                arity: 1,
            },
            triples,
        };
        check(&sorts, certificate(), limits())
    }

    #[test]
    fn detects_finite_intersection_across_singleton_fibers() {
        assert_eq!(example(true, 216), Ok(false));
        assert_eq!(example(false, 216), Ok(true));
        assert_eq!(example(false, 215), Err(Failure::Capacity));
    }
}
