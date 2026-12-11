//! Cache exact bounded answers for one immutable program and query.

use crate::{
    eval::Expr,
    graded::{append, charge_call, converse, product, GradedAnswers, Operation},
    store::Store,
};

/// A completed result records its source budget and leaves proof grades intact.
enum CallMemo {
    Empty,
    Entry(usize, usize, GradedAnswers, Box<CallMemo>),
}

fn select_grade(budget: usize, answers: &GradedAnswers) -> GradedAnswers {
    match answers {
        GradedAnswers::Nil => GradedAnswers::Nil,
        GradedAnswers::Cons(grade, value, rest) => {
            let tail = select_grade(budget, rest);
            if *grade <= budget {
                GradedAnswers::Cons(*grade, *value, Box::new(tail))
            } else {
                tail
            }
        }
    }
}

fn lookup_call(memo: &CallMemo, index: usize, budget: usize) -> Option<GradedAnswers> {
    match memo {
        CallMemo::Empty => None,
        CallMemo::Entry(cached_index, cached_budget, answers, rest) => {
            if *cached_index == index && budget <= *cached_budget {
                Some(select_grade(budget, answers))
            } else {
                lookup_call(rest, index, budget)
            }
        }
    }
}

fn run(
    arena: &mut Store,
    definitions: &[Expr],
    budget: usize,
    query: &Expr,
    memo: CallMemo,
) -> (GradedAnswers, CallMemo) {
    match query {
        Expr::Zero => (GradedAnswers::Nil, memo),
        Expr::Span(value) => {
            if budget == 0 {
                (GradedAnswers::Nil, memo)
            } else {
                (
                    GradedAnswers::Cons(1, *value, Box::new(GradedAnswers::Nil)),
                    memo,
                )
            }
        }
        Expr::Or(left, right) => {
            let (first, memo) = run(arena, definitions, budget, left, memo);
            let (second, memo) = run(arena, definitions, budget, right, memo);
            (append(first, second), memo)
        }
        Expr::Seq(left, right) => {
            let (first, memo) = run(arena, definitions, budget, left, memo);
            let (second, memo) = run(arena, definitions, budget, right, memo);
            (
                product(arena, Operation::Compose, budget, &first, &second),
                memo,
            )
        }
        Expr::And(left, right) => {
            let (first, memo) = run(arena, definitions, budget, left, memo);
            let (second, memo) = run(arena, definitions, budget, right, memo);
            (
                product(arena, Operation::Meet, budget, &first, &second),
                memo,
            )
        }
        Expr::Conv(inner) => {
            let (answers, memo) = run(arena, definitions, budget, inner, memo);
            (converse(answers), memo)
        }
        Expr::Call(index) => {
            if budget == 0 || *index >= definitions.len() {
                (GradedAnswers::Nil, memo)
            } else if let Some(answers) = lookup_call(&memo, *index, budget) {
                (answers, memo)
            } else {
                let (body, memo) = run(arena, definitions, budget - 1, &definitions[*index], memo);
                let answers = charge_call(budget, body);
                let stored = select_grade(budget, &answers);
                let memo = CallMemo::Entry(*index, budget, stored, Box::new(memo));
                (answers, memo)
            }
        }
    }
}

fn lookup_root(root: &Option<(usize, GradedAnswers)>, budget: usize) -> Option<GradedAnswers> {
    match root {
        Some((known_budget, answers)) if budget <= *known_budget => {
            Some(select_grade(budget, answers))
        }
        _ => None,
    }
}

/// A query, its immutable definition table, and exact bounded memo results
/// whose term IDs belong to the retained arena.
pub struct GradedUnfolding {
    arena: Store,
    definitions: Vec<Expr>,
    query: Expr,
    root: Option<(usize, GradedAnswers)>,
    calls: CallMemo,
}

impl GradedUnfolding {
    /// All term IDs in the definitions and query must belong to `arena`.
    pub fn new(arena: Store, definitions: Vec<Expr>, query: Expr) -> Self {
        Self {
            arena,
            definitions,
            query,
            root: None,
            calls: CallMemo::Empty,
        }
    }

    /// Evaluate one source budget and retain the snapshot for subsequent requests.
    ///
    /// A smaller or equal request filters the largest completed root result in
    /// source order. A larger request reuses compatible completed calls but
    /// recomputes joins outside those calls.
    pub fn evaluate(self, budget: usize) -> (GradedAnswers, Self) {
        if let Some(answers) = lookup_root(&self.root, budget) {
            (answers, self)
        } else {
            let Self {
                mut arena,
                definitions,
                query,
                calls,
                ..
            } = self;
            let (answers, calls) = run(&mut arena, &definitions, budget, &query, calls);
            let stored = select_grade(budget, &answers);
            (
                answers,
                Self {
                    arena,
                    definitions,
                    query,
                    root: Some((budget, stored)),
                    calls,
                },
            )
        }
    }

    /// Arena operations charged so far. This excludes cache scans and list copies.
    pub fn ticks(&self) -> u64 {
        self.arena.ticks()
    }

    /// Close the snapshot and recover its term arena for answer inspection.
    pub fn into_arena(self) -> Store {
        self.arena
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        span::Span,
        store::{Node, TermId},
    };

    fn entries(mut answers: GradedAnswers) -> Vec<(usize, Span)> {
        let mut values = Vec::new();
        while let GradedAnswers::Cons(grade, value, rest) = answers {
            values.push((grade, value));
            answers = *rest;
        }
        values
    }

    fn grades(answers: GradedAnswers) -> Vec<usize> {
        entries(answers)
            .into_iter()
            .map(|(grade, _)| grade)
            .collect()
    }

    fn same_span(arena: &mut Store, a: Span, b: Span) -> bool {
        arena.same(a.l, b.l) && arena.same(a.r, b.r) && arena.same(a.c, b.c)
    }

    fn counting_program() -> (Store, Vec<Expr>, TermId, TermId, TermId) {
        let mut arena = Store::new();
        let zero = arena.alloc(Node::Sym(1));
        let succ = arena.alloc(Node::Sym(2));
        let variable = arena.root();
        let open_succ = arena.alloc(Node::App(succ, variable));
        let nil = arena.alloc(Node::Nil);
        let seed = Span {
            l: zero,
            r: zero,
            c: nil,
        };
        let advance = Span {
            l: variable,
            r: open_succ,
            c: nil,
        };
        let definitions = vec![Expr::Or(
            Box::new(Expr::Span(seed)),
            Box::new(Expr::Seq(
                Box::new(Expr::Call(0)),
                Box::new(Expr::Span(advance)),
            )),
        )];
        (arena, definitions, zero, succ, nil)
    }

    #[test]
    fn growing_budget_reuses_recursive_calls_and_reaches_new_answers() {
        let (arena, definitions, zero, succ, nil) = counting_program();
        let engine = GradedUnfolding::new(arena, definitions, Expr::Call(0));
        let (smaller, engine) = engine.evaluate(5);
        assert_eq!(grades(smaller), [2, 4]);

        let before_growth = engine.ticks();
        let (bigger, engine) = engine.evaluate(6);
        let growth_ticks = engine.ticks() - before_growth;

        let (fresh_arena, fresh_defs, ..) = counting_program();
        let fresh_engine = GradedUnfolding::new(fresh_arena, fresh_defs, Expr::Call(0));
        let start = fresh_engine.ticks();
        let (fresh, fresh_engine) = fresh_engine.evaluate(6);
        assert_eq!(grades(fresh), [2, 4, 6]);
        assert!(growth_ticks < fresh_engine.ticks() - start);

        let after_growth = engine.ticks();
        let (smaller_again, engine) = engine.evaluate(5);
        let (same, engine) = engine.evaluate(6);
        assert_eq!(engine.ticks(), after_growth);
        assert_eq!(grades(smaller_again), [2, 4]);
        assert_eq!(grades(same), [2, 4, 6]);

        let mut arena = engine.into_arena();
        let actual = entries(bigger);
        assert_eq!(actual.len(), 3);
        let mut expected = zero;
        for ((grade, value), expected_grade) in actual.into_iter().zip([2, 4, 6]) {
            assert_eq!(grade, expected_grade);
            assert!(same_span(
                &mut arena,
                value,
                Span {
                    l: zero,
                    r: expected,
                    c: nil
                }
            ));
            expected = arena.alloc(Node::App(succ, expected));
        }
    }

    #[test]
    fn smaller_request_keeps_only_proven_grades_and_source_order() {
        let mut arena = Store::new();
        let x = arena.alloc(Node::Sym(1));
        let y = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let expensive = Span { l: x, r: y, c: nil };
        let direct = Span { l: y, r: x, c: nil };
        let other = Span { l: x, r: x, c: nil };
        let definitions = vec![Expr::Span(expensive), Expr::Call(0)];
        let query = Expr::Or(
            Box::new(Expr::Call(1)),
            Box::new(Expr::Or(
                Box::new(Expr::Span(direct)),
                Box::new(Expr::Or(
                    Box::new(Expr::Span(other)),
                    Box::new(Expr::Span(direct)),
                )),
            )),
        );
        let engine = GradedUnfolding::new(arena, definitions, query);
        let (bigger, engine) = engine.evaluate(3);
        assert_eq!(grades(bigger), [3, 1, 1, 1]);

        let before = engine.ticks();
        let (lower, engine) = engine.evaluate(1);
        assert_eq!(before, engine.ticks());
        let mut arena = engine.into_arena();
        let actual = entries(lower);
        assert_eq!(actual.len(), 3);
        for ((grade, value), expected) in actual.into_iter().zip([direct, other, direct]) {
            assert_eq!(grade, 1);
            assert!(same_span(&mut arena, value, expected));
        }
    }

    #[test]
    fn composition_and_conjunction_keep_different_budget_allocations() {
        for sequential in [true, false] {
            let mut arena = Store::new();
            let nil = arena.alloc(Node::Nil);
            let x = arena.alloc(Node::Sym(1));
            let span = Span { l: x, r: x, c: nil };
            let left = Expr::Or(Box::new(Expr::Call(0)), Box::new(Expr::Span(span)));
            let right = Expr::Or(Box::new(Expr::Span(span)), Box::new(Expr::Call(0)));
            let query = if sequential {
                Expr::Seq(Box::new(left), Box::new(right))
            } else {
                Expr::And(Box::new(left), Box::new(right))
            };
            let engine = GradedUnfolding::new(arena, vec![Expr::Span(span)], query);

            let (bigger, engine) = engine.evaluate(3);
            assert_eq!(grades(bigger), [3, 2, 3]);
            let (smaller, _) = engine.evaluate(2);
            assert_eq!(grades(smaller), [2]);
        }
    }

    #[test]
    fn identical_spans_from_unboundedly_many_derivations_keep_distinct_grades() {
        let mut arena = Store::new();
        let nil = arena.alloc(Node::Nil);
        let x = arena.alloc(Node::Sym(1));
        let span = Span { l: x, r: x, c: nil };
        let definitions = vec![Expr::Or(
            Box::new(Expr::Span(span)),
            Box::new(Expr::Call(0)),
        )];
        let engine = GradedUnfolding::new(arena, definitions, Expr::Call(0));
        let (lower, engine) = engine.evaluate(5);
        assert_eq!(grades(lower), [2, 3, 4, 5]);
        let (higher, engine) = engine.evaluate(6);
        assert_eq!(grades(higher), [2, 3, 4, 5, 6]);
        let (lower_again, _) = engine.evaluate(4);
        assert_eq!(grades(lower_again), [2, 3, 4]);
    }
}
