//! Source compilation for exact binary-word pairs.

use crate::{
    eval::Expr,
    store::{Store, TermId},
    word_automata::{
        accepting_state, intersection_reachable, start_state, step, validate_intersection,
        Alphabet, CapacityError, Dfa, Intersection, ProductState, Row,
    },
    word_grammar::{self, MAX_ROWS},
    word_pair::{self, Check, Mode},
    word_plan::{empty_constraints, var_zero, WordSymbols},
};

pub enum Compilation {
    Exact(Report),
    Unsupported,
    StateLimit,
    ProductLimit,
}

/// Each endpoint retains only its reached, checked rows.
pub struct Report {
    mode: Mode,
    alphabet: Alphabet,
    left: Intersection,
    right: Intersection,
}

impl Report {
    pub fn view(&self) -> word_pair::Report<'_> {
        word_pair::report(
            self.mode,
            self.alphabet,
            self.left.first_dfa(),
            self.right.first_dfa(),
        )
    }

    pub fn contains(&self, arena: &mut Store, left: TermId, right: TermId) -> bool {
        self.view().contains(arena, left, right)
    }

    pub fn check(&self, capacity: usize) -> Result<Check, CapacityError> {
        self.view().check(capacity)
    }
}

fn position(queue: &[ProductState], state: ProductState) -> usize {
    let mut index = 0;
    while index < queue.len() {
        let found = queue[index];
        if state.0 == found.0 && state.1 == found.1 {
            break;
        }
        index += 1;
    }
    index
}

fn successor(left: Dfa<'_>, right: Dfa<'_>, state: ProductState, bit: bool) -> ProductState {
    (step(left, state.0, bit), step(right, state.1, bit))
}

fn read_rows(left: Dfa<'_>, right: Dfa<'_>, queue: &[ProductState]) -> Vec<Row> {
    let mut rows = Vec::new();
    while rows.len() < queue.len() {
        let state = queue[rows.len()];
        let zero = position(queue, successor(left, right, state, false));
        let one = position(queue, successor(left, right, state, true));
        if zero >= queue.len() || one >= queue.len() {
            break;
        }
        rows.push(Row {
            zero,
            one,
            accepting: accepting_state(left, state.0) && accepting_state(right, state.1),
        });
    }
    rows
}

/// Reachability never enumerates words or unattached Cartesian states.
/// The bounded row conversion uses at most two scans of its reached list
/// per emitted row to recover the destination row numbers.
fn materialize(
    left: Dfa<'_>,
    right: Dfa<'_>,
    capacity: usize,
) -> Result<Intersection, CapacityError> {
    let reached = intersection_reachable(left, right, capacity)?;
    if reached.len() > MAX_ROWS {
        return Err(CapacityError::IndexLimit);
    }
    let start = position(&reached, (start_state(left), start_state(right)));
    let rows = read_rows(left, right, &reached);
    if start >= reached.len() || rows.len() != reached.len() {
        return Err(CapacityError::IndexLimit);
    }
    match validate_intersection(rows, start, start) {
        Some(output) => Ok(output),
        None => Err(CapacityError::IndexLimit),
    }
}

fn read_source<'a>(arena: &mut Store, query: &'a Expr) -> Option<(Mode, &'a Expr, &'a Expr)> {
    let (core, mode) = match query {
        Expr::And(core, guard) => {
            let Expr::Span(span) = &**guard else {
                return None;
            };
            if !var_zero(arena, span.l)
                || !var_zero(arena, span.r)
                || !empty_constraints(arena, span.c)
            {
                return None;
            }
            (&**core, Mode::Linked)
        }
        other => (other, Mode::Independent),
    };
    let Expr::Seq(left, right) = core else {
        return None;
    };
    let Expr::Conv(left) = &**left else {
        return None;
    };
    Some((mode, &**left, &**right))
}

/// Compile the canonical composition of two checked word generators, with
/// an optional identity-span link between their words.
pub fn try_report(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    states: &[usize],
    symbols: WordSymbols,
    row_limit: usize,
    pair_limit: usize,
) -> Compilation {
    let Some((mode, left_source, right_source)) = read_source(arena, query) else {
        return Compilation::Unsupported;
    };
    let left =
        match word_grammar::try_report(arena, definitions, left_source, states, symbols, row_limit)
        {
            word_grammar::Compilation::Exact(report) => report,
            word_grammar::Compilation::Unsupported => return Compilation::Unsupported,
            word_grammar::Compilation::StateLimit => return Compilation::StateLimit,
        };
    let right = match word_grammar::try_report(
        arena,
        definitions,
        right_source,
        states,
        symbols,
        row_limit,
    ) {
        word_grammar::Compilation::Exact(report) => report,
        word_grammar::Compilation::Unsupported => return Compilation::Unsupported,
        word_grammar::Compilation::StateLimit => return Compilation::StateLimit,
    };
    let (alphabet, first, second) = left.views();
    let left = match materialize(first, second, pair_limit) {
        Ok(report) => report,
        Err(_) => return Compilation::ProductLimit,
    };
    let (_, first, second) = right.views();
    let right = match materialize(first, second, pair_limit) {
        Ok(report) => report,
        Err(_) => return Compilation::ProductLimit,
    };
    Compilation::Exact(Report {
        mode,
        alphabet,
        left,
        right,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{span::Span, store::Node};

    const SYMBOLS: WordSymbols = WordSymbols {
        nil: 11,
        zero: 12,
        one: 13,
    };

    fn span(arena: &mut Store, left: TermId, right: TermId) -> Expr {
        let nil = arena.alloc(Node::Nil);
        Expr::Span(Span {
            l: left,
            r: right,
            c: nil,
        })
    }

    fn bit(arena: &mut Store, word: TermId, bit: bool) -> TermId {
        let head = arena.alloc(Node::Sym(if bit { SYMBOLS.one } else { SYMBOLS.zero }));
        arena.alloc(Node::App(head, word))
    }

    fn prefix(arena: &mut Store, target: usize, value: bool) -> Expr {
        let root = arena.root();
        let wrapped = bit(arena, root, value);
        Expr::Seq(
            Box::new(Expr::Call(target)),
            Box::new(span(arena, root, wrapped)),
        )
    }

    fn body(arena: &mut Store, accepting: bool, zero: usize, one: usize) -> Expr {
        let seed = if accepting {
            let nil = arena.alloc(Node::Sym(SYMBOLS.nil));
            span(arena, nil, nil)
        } else {
            Expr::Zero
        };
        let zero = prefix(arena, zero, false);
        let one = prefix(arena, one, true);
        Expr::Or(
            Box::new(seed),
            Box::new(Expr::Or(Box::new(zero), Box::new(one))),
        )
    }

    fn generator(first: usize, second: usize) -> Expr {
        Expr::And(Box::new(Expr::Call(first)), Box::new(Expr::Call(second)))
    }

    #[test]
    fn checked_source_keeps_unequal_endpoints_only_when_independent() {
        let mut arena = Store::new();
        let definitions = [
            body(&mut arena, true, 0, 0),
            body(&mut arena, true, 1, 2),
            body(&mut arena, false, 2, 1),
        ];
        let pair = Expr::Seq(
            Box::new(Expr::Conv(Box::new(generator(0, 1)))),
            Box::new(generator(0, 2)),
        );
        let root = arena.root();
        let identity = span(&mut arena, root, root);
        let states = [2, 0, 1];
        assert!(matches!(
            try_report(&mut arena, &definitions, &pair, &states, SYMBOLS, 3, 1),
            Compilation::ProductLimit
        ));
        assert!(matches!(
            try_report(&mut arena, &definitions, &pair, &states, SYMBOLS, 2, 2),
            Compilation::StateLimit
        ));
        let Compilation::Exact(independent) =
            try_report(&mut arena, &definitions, &pair, &states, SYMBOLS, 3, 2)
        else {
            panic!("the ordered right-linear source compiles");
        };
        let linked = Expr::And(Box::new(pair), Box::new(identity));
        let Compilation::Exact(linked) =
            try_report(&mut arena, &definitions, &linked, &states, SYMBOLS, 3, 2)
        else {
            panic!("the identity guard compiles");
        };
        let nil = arena.alloc(Node::Sym(SYMBOLS.nil));
        let one = bit(&mut arena, nil, true);
        let mut left = nil;
        for _ in 0..100 {
            left = bit(&mut arena, left, false);
        }
        assert!(independent.contains(&mut arena, left, one));
        assert!(!linked.contains(&mut arena, left, one));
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
                empty: true,
                first_visits: 2,
                second_visits: 0
            }
        );
    }
}
