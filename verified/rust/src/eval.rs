//! Depth-bounded enumeration of symbolic spans.

use crate::{
    span::{compose, meet, Span},
    store::Store,
};

pub enum Expr {
    Zero,
    Span(Span),
    Or(Box<Expr>, Box<Expr>),
    Seq(Box<Expr>, Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Conv(Box<Expr>),
    Call(usize),
}

pub enum Answers {
    Nil,
    Cons(Span, Box<Answers>),
}

fn append(left: Answers, right: Answers) -> Answers {
    match left {
        Answers::Nil => right,
        Answers::Cons(value, rest) => Answers::Cons(value, Box::new(append(*rest, right))),
    }
}

fn converse(answers: Answers) -> Answers {
    match answers {
        Answers::Nil => Answers::Nil,
        Answers::Cons(value, rest) => Answers::Cons(
            Span {
                l: value.r,
                r: value.l,
                c: value.c,
            },
            Box::new(converse(*rest)),
        ),
    }
}

#[derive(Clone, Copy)]
enum Operation {
    Compose,
    Meet,
}

fn row(arena: &mut Store, op: Operation, left: Span, right: &Answers) -> Answers {
    match right {
        Answers::Nil => Answers::Nil,
        Answers::Cons(value, rest) => {
            let answer = match op {
                Operation::Compose => compose(arena, left, *value),
                Operation::Meet => meet(arena, left, *value),
            };
            let tail = row(arena, op, left, rest);
            match answer {
                None => tail,
                Some(value) => Answers::Cons(value, Box::new(tail)),
            }
        }
    }
}

fn product(arena: &mut Store, op: Operation, left: &Answers, right: &Answers) -> Answers {
    match left {
        Answers::Nil => Answers::Nil,
        Answers::Cons(value, rest) => {
            let head = row(arena, op, *value, right);
            let tail = product(arena, op, rest, right);
            append(head, tail)
        }
    }
}

/// Enumerate all spans at the given call depth. The flag is true when all
/// calls were explored. Each span's term IDs must belong to `arena`.
pub fn round(
    arena: &mut Store,
    definitions: &[Expr],
    depth: usize,
    query: &Expr,
) -> (Answers, bool) {
    match query {
        Expr::Zero => (Answers::Nil, true),
        Expr::Span(value) => (Answers::Cons(*value, Box::new(Answers::Nil)), true),
        Expr::Or(left, right) => {
            let (a, ac) = round(arena, definitions, depth, left);
            let (b, bc) = round(arena, definitions, depth, right);
            (append(a, b), ac && bc)
        }
        Expr::Seq(left, right) => {
            let (a, ac) = round(arena, definitions, depth, left);
            let (b, bc) = round(arena, definitions, depth, right);
            (product(arena, Operation::Compose, &a, &b), ac && bc)
        }
        Expr::And(left, right) => {
            let (a, ac) = round(arena, definitions, depth, left);
            let (b, bc) = round(arena, definitions, depth, right);
            (product(arena, Operation::Meet, &a, &b), ac && bc)
        }
        Expr::Conv(inner) => {
            let (answers, closed) = round(arena, definitions, depth, inner);
            (converse(answers), closed)
        }
        Expr::Call(index) => {
            if depth == 0 {
                (Answers::Nil, false)
            } else if *index < definitions.len() {
                round(arena, definitions, depth - 1, &definitions[*index])
            } else {
                (Answers::Nil, true)
            }
        }
    }
}
