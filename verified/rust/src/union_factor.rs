//! Check and factor a common left or right operand across an ordered union.

use crate::{
    eval::{self, Expr},
    revision_reuse,
    store::Store,
};

pub enum Direction {
    Prefix,
    Suffix,
}

pub enum Report {
    Changed(usize),
    Unsupported(usize),
    WorkLimit(usize),
    InvalidIndex,
}

enum Attempt {
    Candidate(Expr, usize),
    Unsupported(usize),
    WorkLimit,
}

pub(crate) fn count_nodes(query: &Expr, cap: usize) -> Option<usize> {
    if cap == 0 {
        return None;
    }
    let remaining = cap - 1;
    match query {
        Expr::Conv(child) => {
            let Some(child_count) = count_nodes(child, remaining) else {
                return None;
            };
            Some(1 + child_count)
        }
        Expr::Or(left, right) | Expr::Seq(left, right) | Expr::And(left, right) => {
            let Some(left_count) = count_nodes(left, remaining) else {
                return None;
            };
            let Some(right_count) = count_nodes(right, remaining - left_count) else {
                return None;
            };
            Some(1 + left_count + right_count)
        }
        Expr::Zero | Expr::Span(_) | Expr::Call(_) => Some(1),
    }
}

fn first_factor<'a>(source: &'a Expr, direction: &Direction) -> Option<&'a Expr> {
    match source {
        Expr::Or(left, _) => first_factor(left, direction),
        Expr::Seq(left, right) => match direction {
            Direction::Prefix => Some(left),
            Direction::Suffix => Some(right),
        },
        _ => None,
    }
}

fn residual(
    arena: &mut Store,
    source: &Expr,
    common: &Expr,
    direction: &Direction,
) -> Option<Expr> {
    match source {
        Expr::Or(left, right) => {
            let Some(first) = residual(arena, left, common, direction) else {
                return None;
            };
            let Some(second) = residual(arena, right, common, direction) else {
                return None;
            };
            Some(Expr::Or(Box::new(first), Box::new(second)))
        }
        Expr::Seq(left, right) => {
            let (factor, rest) = match direction {
                Direction::Prefix => (&**left, &**right),
                Direction::Suffix => (&**right, &**left),
            };
            if revision_reuse::same_expr(arena, factor, common) {
                Some(eval::copy_expr(rest))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn try_body(arena: &mut Store, source: &Expr, direction: &Direction, cap: usize) -> Attempt {
    let Some(checked) = count_nodes(source, cap) else {
        return Attempt::WorkLimit;
    };
    if !matches!(source, Expr::Or(_, _)) {
        return Attempt::Unsupported(checked);
    }
    let Some(common) = first_factor(source, direction) else {
        return Attempt::Unsupported(checked);
    };
    let Some(rest) = residual(arena, source, common, direction) else {
        return Attempt::Unsupported(checked);
    };
    let common = Box::new(eval::copy_expr(common));
    let rest = Box::new(rest);
    let result = match direction {
        Direction::Prefix => Expr::Seq(common, rest),
        Direction::Suffix => Expr::Seq(rest, common),
    };
    Attempt::Candidate(result, checked)
}

/// Factor one actual source definition before its evaluation cache is built.
/// Each union leaf must be a composition. The repeated operands are checked
/// structurally, including all span handles. A successful rewrite keeps the
/// residual union association and branch order. The cap bounds the inspected
/// body size. A declined edit keeps all definitions and existing term handles.
pub fn factor(
    arena: &mut Store,
    definitions: &mut Vec<Expr>,
    index: usize,
    direction: Direction,
    cap: usize,
) -> Report {
    if index >= definitions.len() {
        return Report::InvalidIndex;
    }
    match try_body(arena, &definitions[index], &direction, cap) {
        Attempt::Candidate(new_body, checked) => {
            definitions[index] = new_body;
            Report::Changed(checked)
        }
        Attempt::Unsupported(checked) => Report::Unsupported(checked),
        Attempt::WorkLimit => Report::WorkLimit(cap),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{span::Span, store::Node};

    fn seq(left: Expr, right: Expr) -> Expr {
        Expr::Seq(Box::new(left), Box::new(right))
    }

    fn union(left: Expr, right: Expr) -> Expr {
        Expr::Or(Box::new(left), Box::new(right))
    }

    fn prefix(row: usize) -> Expr {
        seq(Expr::Conv(Box::new(Expr::Call(0))), Expr::Call(row))
    }

    #[test]
    fn factors_three_ordered_rows_and_retains_the_recursive_call() {
        let mut arena = Store::new();
        let mut defs = vec![union(prefix(1), union(prefix(2), prefix(3)))];
        assert!(matches!(
            factor(&mut arena, &mut defs, 0, Direction::Prefix, 13),
            Report::WorkLimit(13)
        ));
        let from = arena.ticks();
        assert!(matches!(
            factor(&mut arena, &mut defs, 0, Direction::Prefix, 14),
            Report::Changed(14)
        ));
        assert_eq!(arena.ticks(), from);
        let Expr::Seq(common, rest) = &defs[0] else {
            panic!("expected a factored composition");
        };
        assert!(matches!(&**common, Expr::Conv(child) if matches!(&**child, Expr::Call(0))));
        let Expr::Or(first, tail) = &**rest else {
            panic!("expected the first row and ordered tail");
        };
        assert!(matches!(&**first, Expr::Call(1)));
        assert!(
            matches!(&**tail, Expr::Or(second, third) if matches!((&**second, &**third), (Expr::Call(2), Expr::Call(3))))
        );
    }

    #[test]
    fn evaluates_the_factored_calls_with_the_same_ground_pairs() {
        use crate::eval::{Answers, Unfolding};

        fn pairs(source: Unfolding) -> Vec<(u32, u32)> {
            let ((mut answers, complete), mut arena) = source.evaluate(4, &Expr::Call(0));
            assert!(complete);
            let mut pairs = Vec::new();
            while let Answers::Cons(span, tail) = answers {
                let (Some(Node::Sym(left)), Some(Node::Sym(right)), Some(Node::Nil)) = (
                    arena.inspect(span.l),
                    arena.inspect(span.r),
                    arena.inspect(span.c),
                ) else {
                    panic!("the compiled source must retain the same ground handles");
                };
                pairs.push((left, right));
                answers = *tail;
            }
            pairs.sort_unstable();
            pairs
        }

        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(0));
        let b = arena.alloc(Node::Sym(1));
        let c = arena.alloc(Node::Sym(2));
        let d = arena.alloc(Node::Sym(3));
        let nil = arena.alloc(Node::Nil);
        let row = |l, r| Expr::Span(Span { l, r, c: nil });
        let mut definitions = vec![
            union(
                seq(Expr::Call(1), Expr::Call(2)),
                seq(Expr::Call(1), Expr::Call(3)),
            ),
            row(a, b),
            row(b, c),
            row(b, d),
        ];
        let original = Unfolding::new(
            arena.fork(),
            definitions.iter().map(eval::copy_expr).collect(),
        );
        assert!(matches!(
            factor(&mut arena, &mut definitions, 0, Direction::Prefix, 7),
            Report::Changed(7)
        ));
        let compiled = Unfolding::new(arena, definitions);
        assert_eq!(pairs(original), vec![(0, 2), (0, 3)]);
        assert_eq!(pairs(compiled), vec![(0, 2), (0, 3)]);
    }

    #[test]
    fn suffix_matches_constraint_handles_and_refuses_a_different_constraint() {
        let mut arena = Store::new();
        let left = arena.alloc(Node::Sym(7));
        let right = arena.alloc(Node::Sym(8));
        let nil = arena.alloc(Node::Nil);
        let alternate = arena.alloc(Node::Sym(9));
        let row = |c| {
            Expr::Span(Span {
                l: left,
                r: right,
                c,
            })
        };
        let mut defs = vec![
            union(seq(Expr::Call(2), row(nil)), seq(Expr::Call(1), row(nil))),
            union(
                seq(Expr::Call(2), row(nil)),
                seq(Expr::Call(1), row(alternate)),
            ),
        ];
        let before = arena.ticks();
        assert!(matches!(
            factor(&mut arena, &mut defs, 0, Direction::Suffix, 7),
            Report::Changed(7)
        ));
        assert_eq!(arena.ticks() - before, 6);
        assert!(
            matches!(&defs[0], Expr::Seq(rest, suffix) if matches!(&**rest, Expr::Or(a,b) if matches!((&**a,&**b), (Expr::Call(2), Expr::Call(1)))) && matches!(&**suffix, Expr::Span(_)))
        );
        assert!(matches!(
            factor(&mut arena, &mut defs, 1, Direction::Suffix, 7),
            Report::Unsupported(7)
        ));
        assert!(matches!(&defs[1], Expr::Or(_, _)));
        assert!(matches!(
            factor(&mut arena, &mut defs, 2, Direction::Suffix, 7),
            Report::InvalidIndex
        ));
    }
}
