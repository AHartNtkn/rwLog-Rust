//! Symbolic answers graded by span leaves and unfolded calls.

use crate::{
    eval::Expr,
    span::{compose, meet, Span},
    store::Store,
};

/// A list in source enumeration order. Each answer retains its source grade.
pub enum GradedAnswers {
    Nil,
    Cons(usize, Span, Box<GradedAnswers>),
}

pub(crate) fn append(left: GradedAnswers, right: GradedAnswers) -> GradedAnswers {
    match left {
        GradedAnswers::Nil => right,
        GradedAnswers::Cons(grade, value, rest) => {
            GradedAnswers::Cons(grade, value, Box::new(append(*rest, right)))
        }
    }
}

pub(crate) fn converse(answers: GradedAnswers) -> GradedAnswers {
    match answers {
        GradedAnswers::Nil => GradedAnswers::Nil,
        GradedAnswers::Cons(grade, value, rest) => GradedAnswers::Cons(
            grade,
            Span {
                l: value.r,
                r: value.l,
                c: value.c,
            },
            Box::new(converse(*rest)),
        ),
    }
}

pub(crate) fn charge_call(budget: usize, answers: GradedAnswers) -> GradedAnswers {
    match answers {
        GradedAnswers::Nil => GradedAnswers::Nil,
        GradedAnswers::Cons(grade, value, rest) => {
            let tail = charge_call(budget, *rest);
            if grade < budget {
                GradedAnswers::Cons(grade + 1, value, Box::new(tail))
            } else {
                tail
            }
        }
    }
}

fn joint_grade(budget: usize, left: usize, right: usize) -> Option<usize> {
    if left > budget {
        None
    } else if right > budget - left {
        None
    } else {
        // The preceding checks establish left + right <= budget.
        Some(left + right)
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Operation {
    Compose,
    Meet,
}

fn apply_operation(arena: &mut Store, op: Operation, first: Span, second: Span) -> Option<Span> {
    match op {
        Operation::Compose => compose(arena, first, second),
        Operation::Meet => meet(arena, first, second),
    }
}

fn row(
    arena: &mut Store,
    op: Operation,
    budget: usize,
    left_grade: usize,
    left: Span,
    right: &GradedAnswers,
) -> GradedAnswers {
    match right {
        GradedAnswers::Nil => GradedAnswers::Nil,
        GradedAnswers::Cons(right_grade, value, rest) => {
            match joint_grade(budget, left_grade, *right_grade) {
                None => row(arena, op, budget, left_grade, left, rest),
                Some(grade) => {
                    let candidate = apply_operation(arena, op, left, *value);
                    let tail = row(arena, op, budget, left_grade, left, rest);
                    match candidate {
                        None => tail,
                        Some(value) => GradedAnswers::Cons(grade, value, Box::new(tail)),
                    }
                }
            }
        }
    }
}

pub(crate) fn product(
    arena: &mut Store,
    op: Operation,
    budget: usize,
    left: &GradedAnswers,
    right: &GradedAnswers,
) -> GradedAnswers {
    match left {
        GradedAnswers::Nil => GradedAnswers::Nil,
        GradedAnswers::Cons(grade, value, rest) => {
            let head = row(arena, op, budget, *grade, *value, right);
            let tail = product(arena, op, budget, rest, right);
            append(head, tail)
        }
    }
}

/// Enumerate the source derivations within a total span-and-call budget.
/// All term IDs in the query and definitions must belong to `arena`.
pub fn graded_answers(
    arena: &mut Store,
    definitions: &[Expr],
    budget: usize,
    query: &Expr,
) -> GradedAnswers {
    match query {
        Expr::Zero => GradedAnswers::Nil,
        Expr::Span(value) => {
            if budget == 0 {
                GradedAnswers::Nil
            } else {
                GradedAnswers::Cons(1, *value, Box::new(GradedAnswers::Nil))
            }
        }
        Expr::Or(left, right) => {
            let first = graded_answers(arena, definitions, budget, left);
            let second = graded_answers(arena, definitions, budget, right);
            append(first, second)
        }
        Expr::Seq(left, right) => {
            let first = graded_answers(arena, definitions, budget, left);
            let second = graded_answers(arena, definitions, budget, right);
            product(arena, Operation::Compose, budget, &first, &second)
        }
        Expr::And(left, right) => {
            let first = graded_answers(arena, definitions, budget, left);
            let second = graded_answers(arena, definitions, budget, right);
            product(arena, Operation::Meet, budget, &first, &second)
        }
        Expr::Conv(inner) => converse(graded_answers(arena, definitions, budget, inner)),
        Expr::Call(index) => {
            if budget == 0 {
                GradedAnswers::Nil
            } else if *index < definitions.len() {
                let answers = graded_answers(arena, definitions, budget - 1, &definitions[*index]);
                charge_call(budget, answers)
            } else {
                GradedAnswers::Nil
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::Node;

    fn entries(mut answers: GradedAnswers) -> Vec<(usize, Span)> {
        let mut values = Vec::new();
        while let GradedAnswers::Cons(grade, value, rest) = answers {
            values.push((grade, value));
            answers = *rest;
        }
        values
    }

    #[test]
    fn recursive_derivations_include_the_call_and_both_composition_premises() {
        let mut arena = Store::new();
        let zero = arena.alloc(Node::Sym(1));
        let successor = arena.alloc(Node::Sym(2));
        let variable = arena.root();
        let open_successor = arena.alloc(Node::App(successor, variable));
        let one = arena.alloc(Node::App(successor, zero));
        let nil = arena.alloc(Node::Nil);
        let seed = Span {
            l: zero,
            r: zero,
            c: nil,
        };
        let advance = Span {
            l: variable,
            r: open_successor,
            c: nil,
        };
        let definitions = [Expr::Or(
            Box::new(Expr::Span(seed)),
            Box::new(Expr::Seq(
                Box::new(Expr::Call(0)),
                Box::new(Expr::Span(advance)),
            )),
        )];
        let query = Expr::Call(0);

        for (budget, expected) in [(1, vec![]), (2, vec![2]), (3, vec![2]), (4, vec![2, 4])] {
            let answers = entries(graded_answers(&mut arena, &definitions, budget, &query));
            assert_eq!(
                answers.iter().map(|(grade, _)| *grade).collect::<Vec<_>>(),
                expected
            );
            for ((_, value), target) in answers.into_iter().zip([zero, one]) {
                assert!(arena.same(value.l, zero));
                assert!(arena.same(value.r, target));
            }
        }
    }

    #[test]
    fn over_budget_pairs_never_run_span_operations() {
        let mut arena = Store::new();
        let z = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let a = Span { l: z, r: z, c: nil };
        let seq = Expr::Seq(Box::new(Expr::Span(a)), Box::new(Expr::Span(a)));
        let meet = Expr::And(Box::new(Expr::Span(a)), Box::new(Expr::Span(a)));

        for query in [&seq, &meet] {
            let before = arena.ticks();
            assert!(matches!(
                graded_answers(&mut arena, &[], 1, query),
                GradedAnswers::Nil
            ));
            assert_eq!(arena.ticks(), before);
            let answers = entries(graded_answers(&mut arena, &[], 2, query));
            assert_eq!(answers.len(), 1);
            assert_eq!(answers[0].0, 2);
            assert!(arena.ticks() > before);
        }
    }

    #[test]
    fn choice_order_survives_converse_and_repeated_answers() {
        let mut arena = Store::new();
        let x = arena.alloc(Node::Sym(1));
        let y = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let xy = Span { l: x, r: y, c: nil };
        let yx = Span { l: y, r: x, c: nil };
        let query = Expr::Conv(Box::new(Expr::Or(
            Box::new(Expr::Span(xy)),
            Box::new(Expr::Or(Box::new(Expr::Span(yx)), Box::new(Expr::Span(xy)))),
        )));

        let answers = entries(graded_answers(&mut arena, &[], 1, &query));
        assert_eq!(answers.len(), 3);
        for ((grade, answer), expected) in answers.into_iter().zip([yx, xy, yx]) {
            assert_eq!(grade, 1);
            assert!(arena.same(answer.l, expected.l));
            assert!(arena.same(answer.r, expected.r));
            assert!(arena.same(answer.c, nil));
        }
    }

    #[test]
    fn joint_grade_rejects_overflow_and_accepts_the_largest_exact_grade() {
        assert_eq!(joint_grade(usize::MAX, usize::MAX, 1), None);
        assert_eq!(joint_grade(usize::MAX, 1, usize::MAX), None);
        assert_eq!(joint_grade(usize::MAX, usize::MAX - 1, 1), Some(usize::MAX));
        assert_eq!(joint_grade(0, 1, 0), None);
    }
}
