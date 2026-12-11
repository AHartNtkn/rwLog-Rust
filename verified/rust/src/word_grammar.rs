//! An ordered, checked finite family of binary right-linear word definitions.

use crate::{
    eval::Expr,
    store::{Store, TermId},
    word_automata::{
        alphabet, validate_intersection, Alphabet, CapacityError, Intersection, Row,
        SourceObservation,
    },
    word_plan::{read_seed, reads_prefix_span, WordSymbols},
};

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Decision {
    DecidedEmpty(bool),
    Unsupported,
    StateLimit,
    ProductLimit,
}

// A row contains two indices and one accepting bit. The conservative
// bound leaves headroom for the vector's geometric growth.
pub(crate) const MAX_ROWS: usize = isize::MAX as usize / usize::BITS as usize;

pub(crate) fn position(states: &[usize], id: usize) -> usize {
    let mut index = 0;
    while index < states.len() {
        if states[index] == id {
            break;
        }
        index += 1;
    }
    index
}

pub(crate) fn valid_states(states: &[usize], definitions: usize) -> bool {
    let mut index = 0;
    while index < states.len() {
        let id = states[index];
        if id >= definitions || position(states, id) != index {
            break;
        }
        index += 1;
    }
    index == states.len()
}

fn read_prefix(arena: &mut Store, states: &[usize], symbol: u32, clause: &Expr) -> Option<usize> {
    let Expr::Seq(call, output) = clause else {
        return None;
    };
    let Expr::Call(target) = &**call else {
        return None;
    };
    let Expr::Span(span) = &**output else {
        return None;
    };
    if !reads_prefix_span(arena, *span, symbol) {
        return None;
    }
    let index = position(states, *target);
    if index < states.len() {
        Some(index)
    } else {
        None
    }
}

fn read_row(arena: &mut Store, states: &[usize], symbols: WordSymbols, body: &Expr) -> Option<Row> {
    let Expr::Or(seed, branches) = body else {
        return None;
    };
    let Expr::Or(zero, one) = &**branches else {
        return None;
    };
    let Some(accepting) = read_seed(arena, symbols.nil, seed) else {
        return None;
    };
    let Some(zero) = read_prefix(arena, states, symbols.zero, zero) else {
        return None;
    };
    let Some(one) = read_prefix(arena, states, symbols.one, one) else {
        return None;
    };
    Some(Row {
        zero,
        one,
        accepting,
    })
}

fn read_rows(
    arena: &mut Store,
    definitions: &[Expr],
    states: &[usize],
    symbols: WordSymbols,
) -> Vec<Row> {
    let mut rows = Vec::new();
    while rows.len() < states.len() {
        let body = &definitions[states[rows.len()]];
        let Some(row) = read_row(arena, states, symbols, body) else {
            break;
        };
        rows.push(row);
    }
    rows
}

pub(crate) enum DfaCompilation {
    Exact { start: usize, rows: Vec<Row> },
    Unsupported,
    StateLimit,
}

/// Check one ordered word grammar with a designated source start.
pub(crate) fn try_dfa(
    arena: &mut Store,
    definitions: &[Expr],
    start: usize,
    states: &[usize],
    symbols: WordSymbols,
    row_limit: usize,
) -> DfaCompilation {
    if states.len() > row_limit || states.len() > MAX_ROWS {
        return DfaCompilation::StateLimit;
    }
    if alphabet(symbols.nil, symbols.zero, symbols.one).is_none()
        || !valid_states(states, definitions.len())
    {
        return DfaCompilation::Unsupported;
    }
    let index = position(states, start);
    if index >= states.len() {
        return DfaCompilation::Unsupported;
    }
    let rows = read_rows(arena, definitions, states, symbols);
    if rows.len() == states.len() {
        DfaCompilation::Exact { start: index, rows }
    } else {
        DfaCompilation::Unsupported
    }
}

/// A complete symbolic answer for the intersection of checked source
/// calls. The input is fixed to nil, and the output is a common word.
pub struct Report {
    language: Intersection,
    alphabet: Alphabet,
}

impl Report {
    pub(crate) fn views(&self) -> (Alphabet, crate::word_automata::Dfa<'_>, crate::word_automata::Dfa<'_>) {
        (self.alphabet, self.language.first_dfa(), self.language.second_dfa())
    }

    pub fn accepts_word(&self, word: &[bool]) -> bool {
        self.language.accepts(word)
    }

    pub fn classify_output(&self, arena: &mut Store, output: TermId) -> SourceObservation {
        self.language.classify(self.alphabet, arena, output)
    }

    pub fn is_empty(&self, pair_limit: usize) -> Result<bool, CapacityError> {
        self.language.is_empty(pair_limit)
    }
}

pub enum Compilation {
    Exact(Report),
    Unsupported,
    StateLimit,
}

/// Compile a shared table for two source starts after checking every
/// candidate definition. Construction uses the row limit alone; the
/// independent product limit applies only to an emptiness observation.
pub fn try_report(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    states: &[usize],
    symbols: WordSymbols,
    row_limit: usize,
) -> Compilation {
    if states.len() > row_limit || states.len() > MAX_ROWS {
        return Compilation::StateLimit;
    }
    let Some(alphabet) = alphabet(symbols.nil, symbols.zero, symbols.one) else {
        return Compilation::Unsupported;
    };
    let Expr::And(left, right) = query else {
        return Compilation::Unsupported;
    };
    let (Expr::Call(first), Expr::Call(second)) = (&**left, &**right) else {
        return Compilation::Unsupported;
    };
    if !valid_states(states, definitions.len()) {
        return Compilation::Unsupported;
    }
    let first_position = position(states, *first);
    let second_position = position(states, *second);
    if first_position >= states.len() || second_position >= states.len() {
        return Compilation::Unsupported;
    }
    let rows = read_rows(arena, definitions, states, symbols);
    if rows.len() != states.len() {
        return Compilation::Unsupported;
    }
    match validate_intersection(rows, first_position, second_position) {
        Some(language) => Compilation::Exact(Report { language, alphabet }),
        None => Compilation::Unsupported,
    }
}

/// Decide the intersection using the compiled report. Product capacity
/// counts distinct reached pairs, and a resource result is undecided.
pub fn try_empty(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    states: &[usize],
    symbols: WordSymbols,
    row_limit: usize,
    pair_limit: usize,
) -> Decision {
    match try_report(arena, definitions, query, states, symbols, row_limit) {
        Compilation::Exact(report) => match report.is_empty(pair_limit) {
            Ok(empty) => Decision::DecidedEmpty(empty),
            Err(_) => Decision::ProductLimit,
        },
        Compilation::Unsupported => Decision::Unsupported,
        Compilation::StateLimit => Decision::StateLimit,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        span::Span,
        store::{Node, TermId},
    };

    fn prefix(arena: &mut Store, bit: u32, target: usize) -> Expr {
        let var = arena.root();
        let sym = arena.alloc(Node::Sym(bit));
        let wrapped = arena.alloc(Node::App(sym, var));
        let nil = arena.alloc(Node::Nil);
        Expr::Seq(
            Box::new(Expr::Call(target)),
            Box::new(Expr::Span(Span {
                l: var,
                r: wrapped,
                c: nil,
            })),
        )
    }

    fn literal_seed(arena: &mut Store, literal: TermId) -> Expr {
        let nil = arena.alloc(Node::Nil);
        Expr::Span(Span {
            l: literal,
            r: literal,
            c: nil,
        })
    }

    fn source(arena: &mut Store, seed: Expr, zero: usize, one: usize) -> Expr {
        let left = prefix(arena, 11, zero);
        let right = prefix(arena, 12, one);
        Expr::Or(
            Box::new(seed),
            Box::new(Expr::Or(Box::new(left), Box::new(right))),
        )
    }

    fn cycle() -> (Store, [Expr; 3]) {
        let mut arena = Store::new();
        let literal_nil = arena.alloc(Node::Sym(10));
        let seed = literal_seed(&mut arena, literal_nil);
        let defs = [
            source(&mut arena, seed, 0, 1),
            source(&mut arena, Expr::Zero, 1, 2),
            source(&mut arena, Expr::Zero, 2, 0),
        ];
        (arena, defs)
    }

    fn query(left: usize, right: usize) -> Expr {
        Expr::And(Box::new(Expr::Call(left)), Box::new(Expr::Call(right)))
    }

    const SYMBOLS: WordSymbols = WordSymbols {
        nil: 10,
        zero: 11,
        one: 12,
    };

    #[test]
    fn optimized_search_uses_the_checked_state_list() {
        use crate::{
            eval::{Answers, Unfolding},
            optimization_plan::{Config, WordConfig},
            search::{Search, SearchInit, SearchStep},
        };

        let (arena, defs) = cycle();
        let SearchInit::Ready(search) =
            Search::new_checked(Unfolding::new(arena, Vec::from(defs)), query(0, 1))
        else {
            panic!("the word grammar has valid source structure");
        };
        let config = Config {
            root_fuel: 8,
            pair_capacity: 3,
            boolean: None,
            word: Some(WordConfig::Grammar {
                symbols: SYMBOLS,
                states: &[2, 0, 1],
                state_capacity: 3,
            }),
        };
        assert!(matches!(
            search.advance_optimized(&[], config),
            SearchStep::Complete { depth: 0, answers: Answers::Nil, .. }
        ));
    }

    #[test]
    fn compiles_a_three_state_cycle_in_the_given_order() {
        let (mut arena, defs) = cycle();
        let states = [2, 0, 1];
        let rows = read_rows(&mut arena, &defs, &states, SYMBOLS);
        assert_eq!(
            rows.iter().map(|row| row.one).collect::<Vec<_>>(),
            [1, 2, 0]
        );
        assert_eq!(
            try_empty(&mut arena, &defs, &query(0, 1), &states, SYMBOLS, 3, 3),
            Decision::DecidedEmpty(true)
        );
        assert_eq!(
            try_empty(&mut arena, &defs, &query(2, 2), &states, SYMBOLS, 3, 3),
            Decision::DecidedEmpty(false)
        );
        assert_eq!(
            try_empty(&mut arena, &defs, &query(0, 1), &states, SYMBOLS, 3, 2),
            Decision::ProductLimit
        );
    }

    #[test]
    fn separates_malformed_grammars_from_resource_caps() {
        let (mut arena, defs) = cycle();
        let q = query(0, 1);
        assert_eq!(
            try_empty(&mut arena, &defs, &q, &[0, 1], SYMBOLS, 1, 0),
            Decision::StateLimit
        );
        for bad in [&[0, 1][..], &[0, 0, 1], &[0, 1, 3], &[1, 2]] {
            assert_eq!(
                try_empty(&mut arena, &defs, &q, bad, SYMBOLS, 3, 0),
                Decision::Unsupported
            );
        }
        assert_eq!(
            try_empty(&mut arena, &defs, &query(0, 3), &[0, 1, 2], SYMBOLS, 3, 0),
            Decision::Unsupported
        );
    }

    #[test]
    fn symbolic_report_keeps_infinite_answers_when_emptiness_hits_its_cap() {
        let mut arena = Store::new();
        let literal_nil = arena.alloc(Node::Sym(SYMBOLS.nil));
        let any_seed = literal_seed(&mut arena, literal_nil);
        let even_seed = literal_seed(&mut arena, literal_nil);
        let defs = [
            source(&mut arena, any_seed, 0, 0),
            source(&mut arena, even_seed, 1, 2),
            source(&mut arena, Expr::Zero, 2, 1),
        ];
        let q = query(0, 1);
        let Compilation::Exact(report) = try_report(&mut arena, &defs, &q, &[2, 0, 1], SYMBOLS, 3)
        else {
            panic!("checked parity intersection did not compile");
        };
        assert_eq!(report.is_empty(1), Err(CapacityError::PairLimit));
        assert_eq!(report.is_empty(2), Ok(false));
        assert!(report.accepts_word(&[false; 257]));
        assert!(!report.accepts_word(&[true]));
        assert!(report.accepts_word(&[true, true]));
        let nil = arena.alloc(Node::Sym(SYMBOLS.nil));
        let zero = arena.alloc(Node::Sym(SYMBOLS.zero));
        let one = arena.alloc(Node::Sym(SYMBOLS.one));
        let accepted = arena.alloc(Node::App(zero, nil));
        let rejected = arena.alloc(Node::App(one, nil));
        assert_eq!(
            report.classify_output(&mut arena, accepted),
            SourceObservation::Classified(true)
        );
        assert_eq!(
            report.classify_output(&mut arena, rejected),
            SourceObservation::Classified(false)
        );
        assert_eq!(
            report.classify_output(&mut arena, zero),
            SourceObservation::OutsideAlphabet
        );
        assert_eq!(
            report.classify_output(&mut Store::new(), accepted),
            SourceObservation::InvalidTerm
        );
    }
}
