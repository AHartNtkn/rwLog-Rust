//! Check the source sort condition against a supplied finite certificate.

use crate::{
    sort_automata::{CheckError, Shape},
    sort_decision::Declaration,
    sort_mutual_automata::{Candidate, DeclarationColumn},
    sort_regular_automata::{self, DefaultColumn},
    tree_automata::SymbolRow,
    tree_cardinality::{self, StateWitness},
};

pub struct Certificate<'a> {
    pub states: Candidate<'a>,
    pub defaults: &'a [DefaultColumn],
    pub cardinalities: &'a [StateWitness],
    /// The name represented by the candidate's acceptance column.
    pub anchor: u32,
}

/// Candidate storage transferred to the startup checker.
pub struct OwnedCertificate {
    pub symbols: Vec<SymbolRow>,
    pub shapes: Vec<Shape>,
    pub applications: Vec<usize>,
    pub columns: Vec<DeclarationColumn>,
    pub defaults: Vec<DefaultColumn>,
    pub witnesses: Vec<StateWitness>,
    pub anchor: u32,
}

impl OwnedCertificate {
    pub fn view<'a>(&'a self, accepting: &'a [bool]) -> Certificate<'a> {
        Certificate {
            states: Candidate {
                symbols: &self.symbols,
                default: 0,
                applications: &self.applications,
                accepting,
                shapes: &self.shapes,
                columns: &self.columns,
            },
            defaults: &self.defaults,
            cardinalities: &self.witnesses,
            anchor: self.anchor,
        }
    }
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
