//! Source compilation for exact binary-word pairs.

use crate::{
    eval::Expr,
    store::{Store, TermId},
    word_automata::{
        accepting_state, intersection_reachable, start_state, step, validate_intersection,
        Alphabet, CapacityError, Dfa, Intersection, ProductState, Row,
    },
    word_grammar::{self, MAX_ROWS},
    word_pair::{self, Check, Endpoint, Mode},
    word_plan::{empty_constraints, var_zero, WordSymbols},
};

pub enum Compilation {
    Exact(Report),
    Unsupported,
    StateLimit,
    ProductLimit,
}

/// The source attempt is separate from the search event it informed.
pub enum Attempt {
    NotAttempted,
    Unsupported,
    StateLimit,
    ProductLimit,
    Checked(Check),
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

pub enum Restriction {
    Exact(Report),
    Limited(Report, CapacityError),
}

impl Report {
    /// Intersect an endpoint with a checked binary automaton. The other
    /// endpoint and the link survive the refinement. A limited conversion
    /// returns ownership of the original report.
    pub fn restrict(self, endpoint: Endpoint, guard: Dfa<'_>, capacity: usize) -> Restriction {
        let target = match endpoint {
            Endpoint::Left => self.left.first_dfa(),
            Endpoint::Right => self.right.first_dfa(),
        };
        match materialize(target, guard, capacity) {
            Ok(refined) => {
                let report = match endpoint {
                    Endpoint::Left => Self {
                        left: refined,
                        ..self
                    },
                    Endpoint::Right => Self {
                        right: refined,
                        ..self
                    },
                };
                Restriction::Exact(report)
            }
            Err(error) => Restriction::Limited(self, error),
        }
    }

    /// Borrow either endpoint's exact existential projection.
    pub fn project(&self, endpoint: Endpoint) -> word_pair::Projection<'_> {
        word_pair::project(self.view(), endpoint)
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

/// Decide emptiness on the checked source family while recording the
/// reached-state queues for every completed decision.
pub(crate) fn try_empty(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    states: &[usize],
    symbols: WordSymbols,
    row_limit: usize,
    pair_limit: usize,
) -> Attempt {
    match try_report(
        arena,
        definitions,
        query,
        states,
        symbols,
        row_limit,
        pair_limit,
    ) {
        Compilation::Exact(report) => match report.check(pair_limit) {
            Ok(check) => Attempt::Checked(check),
            Err(_) => Attempt::ProductLimit,
        },
        Compilation::Unsupported => Attempt::Unsupported,
        Compilation::StateLimit => Attempt::StateLimit,
        Compilation::ProductLimit => Attempt::ProductLimit,
    }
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
    fn native_restriction_preserves_links_and_projects_both_endpoints() {
        use crate::word_automata::validate;
        use crate::word_pair::Membership;

        let states = [2, 1, 0];
        let mut arena = Store::new();
        let definitions = [
            body(&mut arena, true, 0, 0),
            body(&mut arena, true, 1, 2),
            body(&mut arena, false, 2, 1),
        ];
        let pair_query = || {
            Expr::Seq(
                Box::new(Expr::Conv(Box::new(generator(0, 1)))),
                Box::new(generator(0, 1)),
            )
        };
        let root = arena.root();
        let linked_query = Expr::And(
            Box::new(pair_query()),
            Box::new(span(&mut arena, root, root)),
        );
        let Compilation::Exact(independent) = try_report(
            &mut arena,
            &definitions,
            &pair_query(),
            &states,
            SYMBOLS,
            3,
            2,
        ) else {
            panic!("the independent pair is recognized");
        };
        let Compilation::Exact(linked) = try_report(
            &mut arena,
            &definitions,
            &linked_query,
            &states,
            SYMBOLS,
            3,
            2,
        ) else {
            panic!("the linked pair is recognized");
        };

        let nil = arena.alloc(Node::Sym(SYMBOLS.nil));
        let long = (0..81).fold(nil, |word, _| bit(&mut arena, word, false));
        let nil_rows = [
            Row {
                zero: 1,
                one: 1,
                accepting: true,
            },
            Row {
                zero: 1,
                one: 1,
                accepting: false,
            },
        ];
        let nonempty_rows = [
            Row {
                zero: 1,
                one: 1,
                accepting: false,
            },
            Row {
                zero: 1,
                one: 1,
                accepting: true,
            },
        ];
        let only_nil = validate(0, &nil_rows).unwrap();
        let nonempty = validate(0, &nonempty_rows).unwrap();

        let Restriction::Limited(linked, CapacityError::PairLimit) =
            linked.restrict(Endpoint::Left, only_nil, 1)
        else {
            panic!("limited restriction retains the exact original family");
        };
        assert!(linked.contains(&mut arena, long, long));
        let Restriction::Exact(linked) = linked.restrict(Endpoint::Left, only_nil, 3) else {
            panic!("nil restriction fits");
        };
        assert_eq!(
            linked
                .project(Endpoint::Right)
                .contains(&mut arena, long, 0)
                .unwrap(),
            Membership {
                accepted: false,
                remote_visits: 0
            }
        );
        assert!(
            linked
                .project(Endpoint::Right)
                .contains(&mut arena, nil, 0)
                .unwrap()
                .accepted
        );
        let Restriction::Exact(linked) = linked.restrict(Endpoint::Right, nonempty, 3) else {
            panic!("nonempty restriction fits");
        };
        assert!(linked.project(Endpoint::Right).check(3).unwrap().empty);

        let Restriction::Exact(independent) = independent.restrict(Endpoint::Left, only_nil, 3)
        else {
            panic!("nil restriction fits");
        };
        let Restriction::Exact(independent) = independent.restrict(Endpoint::Right, nonempty, 3)
        else {
            panic!("nonempty restriction fits");
        };
        assert!(independent.contains(&mut arena, nil, long));
        assert!(!independent.contains(&mut arena, long, long));
        assert_eq!(
            independent
                .project(Endpoint::Right)
                .contains(&mut arena, long, 3)
                .unwrap(),
            Membership {
                accepted: true,
                remote_visits: 3
            }
        );
        assert!(
            !independent
                .project(Endpoint::Left)
                .contains(&mut arena, long, 3)
                .unwrap()
                .accepted
        );
        assert!(
            independent
                .project(Endpoint::Left)
                .contains(&mut arena, nil, 3)
                .unwrap()
                .accepted
        );
        assert_eq!(
            independent
                .project(Endpoint::Right)
                .contains(&mut arena, long, 1),
            Err(CapacityError::PairLimit)
        );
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

    #[test]
    fn checked_search_finishes_a_refutation_and_preserves_pinned_fallback() {
        use crate::{
            eval::{Answers, Unfolding},
            search::{Search, SearchInit, SearchStep},
        };

        fn start(linked: bool) -> Search {
            let mut arena = Store::new();
            let definitions = vec![
                body(&mut arena, true, 0, 0),
                body(&mut arena, true, 1, 2),
                body(&mut arena, false, 2, 1),
            ];
            let pair = Expr::Seq(
                Box::new(Expr::Conv(Box::new(generator(0, 1)))),
                Box::new(generator(0, 2)),
            );
            let query = if linked {
                let root = arena.root();
                Expr::And(Box::new(pair), Box::new(span(&mut arena, root, root)))
            } else {
                pair
            };
            match Search::new_checked(Unfolding::new(arena, definitions), query) {
                SearchInit::Ready(state) => state,
                SearchInit::Invalid(_) => panic!("the checked word-pair source is valid"),
            }
        }

        let states = [2, 0, 1];
        let (event, attempt) = start(true).advance_word_pair(&states, SYMBOLS, 3, 2);
        assert!(matches!(
            event,
            SearchStep::Complete {
                depth: 0,
                answers: Answers::Nil,
                ..
            }
        ));
        assert!(matches!(
            attempt,
            Attempt::Checked(Check {
                empty: true,
                first_visits: 2,
                second_visits: 0
            })
        ));

        let (event, attempt) = start(true).advance_word_pair(&states, SYMBOLS, 3, 1);
        assert!(matches!(attempt, Attempt::ProductLimit));
        assert!(matches!(event, SearchStep::Emitted { depth: 0, .. }));

        let (event, attempt) = start(false).advance_word_pair(&states, SYMBOLS, 3, 2);
        assert!(matches!(
            attempt,
            Attempt::Checked(Check {
                empty: false,
                first_visits: 2,
                second_visits: 2
            })
        ));
        let SearchStep::Emitted { depth: 0, next, .. } = event else {
            panic!("the productive infinite pair continues its ordinary search");
        };
        let (_, attempt) = next.advance_word_pair(&states, SYMBOLS, 3, 2);
        assert!(matches!(attempt, Attempt::NotAttempted));
    }
}
