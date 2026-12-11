//! Checked word-automaton recognition for a two-state source grammar.

use crate::{
    eval::Expr,
    span::Span,
    store::{Node, Store, TermId},
    word_automata::{alphabet, intersection_is_empty, validate, Row},
};

/// The symbol codes for the nullary terminator and unary bit constructors.
#[derive(Clone, Copy)]
pub struct WordSymbols {
    pub nil: u32,
    pub zero: u32,
    pub one: u32,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Decision {
    DecidedEmpty(bool),
    Unsupported,
    CapacityLimit,
}

pub(crate) fn reads_symbol(arena: &mut Store, term: TermId, code: u32) -> bool {
    matches!(arena.inspect(term), Some(Node::Sym(symbol)) if symbol == code)
}

pub(crate) fn read_seed(arena: &mut Store, nil: u32, query: &Expr) -> Option<bool> {
    match query {
        Expr::Zero => Some(false),
        Expr::Span(Span { l, r, c }) => {
            if reads_symbol(arena, *l, nil)
                && reads_symbol(arena, *r, nil)
                && empty_constraints(arena, *c)
            {
                Some(true)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(crate) fn var_zero(arena: &mut Store, term: TermId) -> bool {
    matches!(arena.inspect(term), Some(Node::V0))
}

pub(crate) fn empty_constraints(arena: &mut Store, term: TermId) -> bool {
    matches!(arena.inspect(term), Some(Node::Nil))
}

pub(crate) fn reads_prefix_span(arena: &mut Store, value: Span, symbol: u32) -> bool {
    if !var_zero(arena, value.l) || !empty_constraints(arena, value.c) {
        return false;
    }
    let Some(Node::App(constructor, argument)) = arena.inspect(value.r) else {
        return false;
    };
    if !reads_symbol(arena, constructor, symbol) {
        return false;
    }
    var_zero(arena, argument)
}

fn read_prefix(
    arena: &mut Store,
    first: usize,
    second: usize,
    symbol: u32,
    query: &Expr,
) -> Option<usize> {
    let Expr::Seq(call, span) = query else {
        return None;
    };
    let Expr::Call(successor) = &**call else {
        return None;
    };
    let Expr::Span(value) = &**span else {
        return None;
    };
    if !reads_prefix_span(arena, *value, symbol) {
        return None;
    }
    if *successor == first {
        Some(0)
    } else if *successor == second {
        Some(1)
    } else {
        None
    }
}

fn read_row(
    arena: &mut Store,
    first: usize,
    second: usize,
    symbols: WordSymbols,
    body: &Expr,
) -> Option<Row> {
    let Expr::Or(seed, cases) = body else {
        return None;
    };
    let Expr::Or(zero_case, one_case) = &**cases else {
        return None;
    };
    let Some(accepting) = read_seed(arena, symbols.nil, seed) else {
        return None;
    };
    let Some(zero) = read_prefix(arena, first, second, symbols.zero, zero_case) else {
        return None;
    };
    let Some(one) = read_prefix(arena, first, second, symbols.one, one_case) else {
        return None;
    };
    Some(Row {
        zero,
        one,
        accepting,
    })
}

/// Compile an intersection of two distinct named states using exactly the
/// supplied three-symbol representation. Both definitions must contain
/// only the optional terminator seed and the two checked recursive clauses.
pub fn try_empty(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    symbols: WordSymbols,
    pair_limit: usize,
) -> Decision {
    if alphabet(symbols.nil, symbols.zero, symbols.one).is_none() {
        return Decision::Unsupported;
    }
    let Expr::And(left, right) = query else {
        return Decision::Unsupported;
    };
    let (Expr::Call(first), Expr::Call(second)) = (&**left, &**right) else {
        return Decision::Unsupported;
    };
    if *first == *second || *first >= definitions.len() || *second >= definitions.len() {
        return Decision::Unsupported;
    }
    let Some(first_row) = read_row(arena, *first, *second, symbols, &definitions[*first]) else {
        return Decision::Unsupported;
    };
    let Some(second_row) = read_row(arena, *first, *second, symbols, &definitions[*second]) else {
        return Decision::Unsupported;
    };
    let rows = [first_row, second_row];
    let Ok(left) = validate(0, &rows) else {
        return Decision::Unsupported;
    };
    let Ok(right) = validate(1, &rows) else {
        return Decision::Unsupported;
    };
    match intersection_is_empty(left, right, pair_limit) {
        Ok(empty) => Decision::DecidedEmpty(empty),
        Err(_) => Decision::CapacityLimit,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prefix(arena: &mut Store, bit: u32, successor: usize) -> Expr {
        let root = arena.root();
        let symbol = arena.alloc(Node::Sym(bit));
        let target = arena.alloc(Node::App(symbol, root));
        let constraints = arena.alloc(Node::Nil);
        Expr::Seq(
            Box::new(Expr::Call(successor)),
            Box::new(Expr::Span(Span {
                l: root,
                r: target,
                c: constraints,
            })),
        )
    }

    fn state(arena: &mut Store, seed: Expr, zero: usize, one: usize) -> Expr {
        let cases = Expr::Or(
            Box::new(prefix(arena, 1, zero)),
            Box::new(prefix(arena, 2, one)),
        );
        Expr::Or(Box::new(seed), Box::new(cases))
    }

    fn seed(arena: &mut Store, atom: TermId) -> Expr {
        let constraints = arena.alloc(Node::Nil);
        Expr::Span(Span {
            l: atom,
            r: atom,
            c: constraints,
        })
    }

    #[test]
    fn parity_compiles_without_enumerating_any_words() {
        let mut arena = Store::new();
        let atom = arena.alloc(Node::Sym(0));
        let terminal = seed(&mut arena, atom);
        let even = state(&mut arena, terminal, 0, 1);
        let odd = state(&mut arena, Expr::Zero, 1, 0);
        let definitions = [even, odd];
        let query = Expr::And(Box::new(Expr::Call(0)), Box::new(Expr::Call(1)));
        let symbols = WordSymbols {
            nil: 0,
            zero: 1,
            one: 2,
        };
        assert_eq!(
            try_empty(&mut arena, &definitions, &query, symbols, 2),
            Decision::DecidedEmpty(true)
        );
        assert_eq!(
            try_empty(&mut arena, &definitions, &query, symbols, 1),
            Decision::CapacityLimit
        );
        let wrong = WordSymbols {
            nil: 0,
            zero: 2,
            one: 1,
        };
        assert_eq!(
            try_empty(&mut arena, &definitions, &query, wrong, 2),
            Decision::Unsupported
        );
    }

    #[test]
    fn two_accepting_starts_have_a_common_empty_word() {
        let mut arena = Store::new();
        let atom = arena.alloc(Node::Sym(0));
        let first_seed = seed(&mut arena, atom);
        let second_seed = seed(&mut arena, atom);
        let first = state(&mut arena, first_seed, 0, 1);
        let second = state(&mut arena, second_seed, 1, 0);
        let query = Expr::And(Box::new(Expr::Call(0)), Box::new(Expr::Call(1)));
        let symbols = WordSymbols {
            nil: 0,
            zero: 1,
            one: 2,
        };
        assert_eq!(
            try_empty(&mut arena, &[first, second], &query, symbols, 2),
            Decision::DecidedEmpty(false)
        );
    }

    fn search(both_seeds: bool) -> crate::search::Search {
        use crate::{
            eval::Unfolding,
            search::{Search, SearchInit},
        };

        let mut arena = Store::new();
        let atom = arena.alloc(Node::Sym(0));
        let even_seed = seed(&mut arena, atom);
        let other_seed = if both_seeds {
            seed(&mut arena, atom)
        } else {
            Expr::Zero
        };
        let even = state(&mut arena, even_seed, 0, 1);
        let other = state(&mut arena, other_seed, 1, 0);
        let query = Expr::And(Box::new(Expr::Call(0)), Box::new(Expr::Call(1)));
        let SearchInit::Ready(search) =
            Search::new_checked(Unfolding::new(arena, vec![even, other]), query)
        else {
            panic!("the word grammar is well formed");
        };
        search
    }

    const SYMBOLS: WordSymbols = WordSymbols {
        nil: 0,
        zero: 1,
        one: 2,
    };

    #[test]
    fn word_search_completes_parity_and_resumes_when_the_pair_limit_is_reached() {
        use crate::{eval::Answers, search::SearchStep};

        assert!(matches!(
            search(false).advance_word(SYMBOLS, 2),
            SearchStep::Complete {
                depth: 0,
                answers: Answers::Nil,
                ..
            }
        ));
        let SearchStep::Emitted {
            depth: 0,
            answers: Answers::Nil,
            next,
        } = search(false).advance_word(SYMBOLS, 1)
        else {
            panic!("capacity exhaustion should leave the planned search open");
        };
        assert!(matches!(
            next.advance_word(SYMBOLS, 2),
            SearchStep::Emitted { depth: 1, .. }
        ));
    }

    #[test]
    fn word_search_preserves_a_nonempty_intersection() {
        use crate::{eval::Answers, search::SearchStep};

        let SearchStep::Emitted {
            depth: 0,
            answers: Answers::Nil,
            next,
        } = search(true).advance_word(SYMBOLS, 2)
        else {
            panic!("a common word should leave the planned search to emit answers");
        };
        assert!(matches!(
            next.advance_word(SYMBOLS, 2),
            SearchStep::Emitted {
                depth: 1,
                answers: Answers::Cons(..),
                ..
            }
        ));
    }
}
