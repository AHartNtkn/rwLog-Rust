//! Checked operations on equality-linked or independent binary-word pairs.

use crate::{
    store::{Store, TermId},
    word_automata::{
        classify_source, intersection_reachable, scan_reachable, Alphabet, CapacityError, Dfa,
        SourceObservation,
    },
};

#[derive(Clone, Copy)]
pub enum Mode {
    Independent,
    Linked,
}

#[derive(Clone, Copy)]
pub enum Endpoint {
    Left,
    Right,
}

/// Each endpoint has its own automaton. A link requires the same word in
/// both positions, even when their automata happen to differ.
pub struct Report<'a> {
    mode: Mode,
    alphabet: Alphabet,
    left: Dfa<'a>,
    right: Dfa<'a>,
}

/// A linked decision uses one synchronized queue, recorded in `first_visits`.
/// An independent decision records the two endpoint queue lengths separately.
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Check {
    pub empty: bool,
    pub first_visits: usize,
    pub second_visits: usize,
}

pub fn report<'a>(mode: Mode, alphabet: Alphabet, left: Dfa<'a>, right: Dfa<'a>) -> Report<'a> {
    Report {
        mode,
        alphabet,
        left,
        right,
    }
}

fn mode_allows(mode: Mode, arena: &mut Store, left: TermId, right: TermId) -> bool {
    match mode {
        Mode::Independent => true,
        Mode::Linked => arena.same(left, right),
    }
}

fn accepts_term(dfa: Dfa<'_>, alphabet: Alphabet, arena: &mut Store, term: TermId) -> bool {
    matches!(
        classify_source(dfa, alphabet, arena, term),
        SourceObservation::Classified(true)
    )
}

fn scan(left: Dfa<'_>, right: Dfa<'_>, capacity: usize) -> Result<(bool, usize), CapacityError> {
    let reached = intersection_reachable(left, right, capacity)?;
    let visits = reached.len();
    Ok((scan_reachable(left, right, reached), visits))
}

impl Report<'_> {
    /// Test canonical ground term identifiers in their source arena.
    pub fn contains(&self, arena: &mut Store, left: TermId, right: TermId) -> bool {
        mode_allows(self.mode, arena, left, right)
            && accepts_term(self.left, self.alphabet, arena, left)
            && accepts_term(self.right, self.alphabet, arena, right)
    }

    /// Saturate reachable states, independently or on a shared word. The
    /// capacity applies to each retained queue. Exhaustion is undecided.
    pub fn check(&self, capacity: usize) -> Result<Check, CapacityError> {
        match self.mode {
            Mode::Linked => {
                let (empty, visits) = scan(self.left, self.right, capacity)?;
                Ok(Check {
                    empty,
                    first_visits: visits,
                    second_visits: 0,
                })
            }
            Mode::Independent => {
                let (left_empty, left_visits) = scan(self.left, self.left, capacity)?;
                let (right_empty, right_visits) = scan(self.right, self.right, capacity)?;
                Ok(Check {
                    empty: left_empty || right_empty,
                    first_visits: left_visits,
                    second_visits: right_visits,
                })
            }
        }
    }
}

/// A borrowed projection keeps the selected endpoint and the other
/// endpoint's domain, including the link mode.
pub struct Projection<'a> {
    mode: Mode,
    alphabet: Alphabet,
    here: Dfa<'a>,
    there: Dfa<'a>,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Membership {
    pub accepted: bool,
    pub remote_visits: usize,
}

pub fn project(report: Report<'_>, endpoint: Endpoint) -> Projection<'_> {
    let (here, there) = match endpoint {
        Endpoint::Left => (report.left, report.right),
        Endpoint::Right => (report.right, report.left),
    };
    Projection {
        mode: report.mode,
        alphabet: report.alphabet,
        here,
        there,
    }
}

impl Projection<'_> {
    /// Check a projected word. For independent references the remote
    /// endpoint must have an accepted word. Linked references constrain
    /// the requested word itself, so they need no reachability scan here.
    pub fn contains(
        &self,
        arena: &mut Store,
        term: TermId,
        capacity: usize,
    ) -> Result<Membership, CapacityError> {
        match self.mode {
            Mode::Linked => {
                let accepted = accepts_term(self.here, self.alphabet, arena, term)
                    && accepts_term(self.there, self.alphabet, arena, term);
                Ok(Membership {
                    accepted,
                    remote_visits: 0,
                })
            }
            Mode::Independent => {
                let (empty, remote_visits) = scan(self.there, self.there, capacity)?;
                let accepted = !empty && accepts_term(self.here, self.alphabet, arena, term);
                Ok(Membership {
                    accepted,
                    remote_visits,
                })
            }
        }
    }

    /// Existential projection is empty exactly when its pair report is empty.
    pub fn check(&self, capacity: usize) -> Result<Check, CapacityError> {
        report(self.mode, self.alphabet, self.here, self.there).check(capacity)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        store::Node,
        word_automata::{alphabet, validate, Row},
    };

    const NIL: u32 = 11;
    const ZERO: u32 = 12;
    const ONE: u32 = 13;

    fn encode(arena: &mut Store, word: &[bool]) -> TermId {
        let mut tail = arena.alloc(Node::Sym(NIL));
        for value in word.iter().rev() {
            let name = if *value { ONE } else { ZERO };
            let bit = arena.alloc(Node::Sym(name));
            tail = arena.alloc(Node::App(bit, tail));
        }
        tail
    }

    #[test]
    fn independent_choices_keep_unequal_long_words() {
        let rows = [
            Row {
                zero: 0,
                one: 1,
                accepting: true,
            },
            Row {
                zero: 1,
                one: 0,
                accepting: false,
            },
        ];
        let even = validate(0, &rows).unwrap();
        let alphabet = alphabet(NIL, ZERO, ONE).unwrap();
        let independent = report(Mode::Independent, alphabet, even, even);
        let linked = report(Mode::Linked, alphabet, even, even);
        let mut arena = Store::new();
        let a = encode(&mut arena, &[false; 96]);
        let b = encode(&mut arena, &[false; 97]);
        assert!(independent.contains(&mut arena, a, b));
        assert!(!linked.contains(&mut arena, a, b));
        assert!(linked.contains(&mut arena, a, a));
        assert_eq!(
            independent.check(2).unwrap(),
            Check {
                empty: false,
                first_visits: 2,
                second_visits: 2
            }
        );
        assert_eq!(
            linked.check(2).unwrap(),
            Check {
                empty: false,
                first_visits: 2,
                second_visits: 0
            }
        );
        assert_eq!(linked.check(1), Err(CapacityError::PairLimit));
        let foreign = arena.alloc(Node::Sym(42));
        assert!(!independent.contains(&mut arena, a, foreign));
    }

    #[test]
    fn disjoint_endpoints_empty_only_the_linked_relation() {
        let rows = [
            Row {
                zero: 0,
                one: 1,
                accepting: true,
            },
            Row {
                zero: 1,
                one: 0,
                accepting: false,
            },
        ];
        let even = validate(0, &rows).unwrap();
        let odd = validate(1, &rows).unwrap();
        let alphabet = alphabet(NIL, ZERO, ONE).unwrap();
        let linked = report(Mode::Linked, alphabet, even, odd);
        let independent = report(Mode::Independent, alphabet, even, odd);
        assert_eq!(
            linked.check(2).unwrap(),
            Check {
                empty: true,
                first_visits: 2,
                second_visits: 0
            }
        );
        assert_eq!(
            independent.check(2).unwrap(),
            Check {
                empty: false,
                first_visits: 2,
                second_visits: 2
            }
        );
    }
}
