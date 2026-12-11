//! An ordered, checked finite family of binary right-linear word definitions.

use crate::{
    eval::Expr,
    store::Store,
    word_automata::{alphabet, intersection_is_empty, validate, Row},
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
const MAX_ROWS: usize = isize::MAX as usize / usize::BITS as usize;

fn position(states: &[usize], id: usize) -> usize {
    let mut index = 0;
    while index < states.len() {
        if states[index] == id {
            break;
        }
        index += 1;
    }
    index
}

fn valid_states(states: &[usize], definitions: usize) -> bool {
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

/// Decide the intersection of two source calls whose start states are
/// entries in `states`. Every listed definition must have the checked bit
/// grammar shape and stay in the list. Other outcomes leave the query to
/// the general evaluator. Product capacity counts distinct reached pairs.
pub fn try_empty(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    states: &[usize],
    symbols: WordSymbols,
    row_limit: usize,
    pair_limit: usize,
) -> Decision {
    if states.len() > row_limit || states.len() > MAX_ROWS {
        return Decision::StateLimit;
    }
    if alphabet(symbols.nil, symbols.zero, symbols.one).is_none() {
        return Decision::Unsupported;
    }
    let Expr::And(left, right) = query else {
        return Decision::Unsupported;
    };
    let (Expr::Call(first), Expr::Call(second)) = (&**left, &**right) else {
        return Decision::Unsupported;
    };
    if !valid_states(states, definitions.len()) {
        return Decision::Unsupported;
    }
    let first_position = position(states, *first);
    let second_position = position(states, *second);
    if first_position >= states.len() || second_position >= states.len() {
        return Decision::Unsupported;
    }
    let rows = read_rows(arena, definitions, states, symbols);
    if rows.len() != states.len() {
        return Decision::Unsupported;
    }
    let Ok(left) = validate(first_position, &rows) else {
        return Decision::Unsupported;
    };
    let Ok(right) = validate(second_position, &rows) else {
        return Decision::Unsupported;
    };
    match intersection_is_empty(left, right, pair_limit) {
        Ok(empty) => Decision::DecidedEmpty(empty),
        Err(_) => Decision::ProductLimit,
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

    fn cycle() -> (Store, [Expr; 3]) {
        let mut arena = Store::new();
        let literal_nil = arena.alloc(Node::Sym(10));
        let seed = literal_seed(&mut arena, literal_nil);
        let mut source = |seed, zero, one| {
            let left = prefix(&mut arena, 11, zero);
            let right = prefix(&mut arena, 12, one);
            Expr::Or(
                Box::new(seed),
                Box::new(Expr::Or(Box::new(left), Box::new(right))),
            )
        };
        let defs = [
            source(seed, 0, 1),
            source(Expr::Zero, 1, 2),
            source(Expr::Zero, 2, 0),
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
}
