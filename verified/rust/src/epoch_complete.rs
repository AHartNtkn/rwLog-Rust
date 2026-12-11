//! Bounded unfolding with the epoch-1 product normalization rules.

use crate::{
    eval::{Answers, Expr},
    span::{compose, meet, Span},
    store::Store,
};

enum Factor {
    Span(Span),
    Pending,
    Both(Box<Chain>, Box<Chain>),
}

enum Chain {
    Last(Factor),
    More(Factor, Box<Chain>),
}

enum Products {
    Nil,
    Cons(Chain, Box<Products>),
}

#[derive(Clone, Copy)]
enum Operation {
    Seq,
    And,
}

fn copy_factor(factor: &Factor) -> Factor {
    match factor {
        Factor::Span(span) => Factor::Span(*span),
        Factor::Pending => Factor::Pending,
        Factor::Both(left, right) => {
            Factor::Both(Box::new(copy_chain(left)), Box::new(copy_chain(right)))
        }
    }
}

fn copy_chain(chain: &Chain) -> Chain {
    match chain {
        Chain::Last(factor) => Chain::Last(copy_factor(factor)),
        Chain::More(factor, rest) => Chain::More(copy_factor(factor), Box::new(copy_chain(rest))),
    }
}

fn append(left: Products, right: Products) -> Products {
    match left {
        Products::Nil => right,
        Products::Cons(chain, rest) => Products::Cons(chain, Box::new(append(*rest, right))),
    }
}

// Inspect only the boundary. Reattaching the prefix performs no further fusion.
fn join_seq(arena: &mut Store, left: &Chain, right: &Chain) -> Option<Chain> {
    match (left, right) {
        (Chain::More(factor, rest), _) => match join_seq(arena, rest, right) {
            Some(joined) => Some(Chain::More(copy_factor(factor), Box::new(joined))),
            None => None,
        },
        (Chain::Last(Factor::Span(a)), Chain::Last(Factor::Span(b))) => {
            match compose(arena, *a, *b) {
                Some(span) => Some(Chain::Last(Factor::Span(span))),
                None => None,
            }
        }
        (Chain::Last(Factor::Span(a)), Chain::More(Factor::Span(b), rest)) => {
            match compose(arena, *a, *b) {
                Some(span) => Some(Chain::More(Factor::Span(span), Box::new(copy_chain(rest)))),
                None => None,
            }
        }
        (Chain::Last(factor), _) => Some(Chain::More(
            copy_factor(factor),
            Box::new(copy_chain(right)),
        )),
    }
}

fn mk_and(arena: &mut Store, left: &Chain, right: &Chain) -> Option<Chain> {
    match (left, right) {
        (Chain::Last(Factor::Span(a)), Chain::Last(Factor::Span(b))) => match meet(arena, *a, *b) {
            Some(span) => Some(Chain::Last(Factor::Span(span))),
            None => None,
        },
        _ => Some(Chain::Last(Factor::Both(
            Box::new(copy_chain(left)),
            Box::new(copy_chain(right)),
        ))),
    }
}

fn row(arena: &mut Store, op: Operation, left: &Chain, right: &Products) -> Products {
    match right {
        Products::Nil => Products::Nil,
        Products::Cons(chain, rest) => {
            let joined = match op {
                Operation::Seq => join_seq(arena, left, chain),
                Operation::And => mk_and(arena, left, chain),
            };
            let tail = row(arena, op, left, rest);
            match joined {
                Some(chain) => Products::Cons(chain, Box::new(tail)),
                None => tail,
            }
        }
    }
}

fn product(arena: &mut Store, op: Operation, left: &Products, right: &Products) -> Products {
    match left {
        Products::Nil => Products::Nil,
        Products::Cons(chain, rest) => {
            let head = row(arena, op, chain, right);
            let tail = product(arena, op, rest, right);
            append(head, tail)
        }
    }
}

fn normalize(
    arena: &mut Store,
    definitions: &[Expr],
    depth: usize,
    neg: bool,
    query: &Expr,
) -> Products {
    match query {
        Expr::Zero => Products::Nil,
        Expr::Span(span) => {
            let value = if neg {
                Span {
                    l: span.r,
                    r: span.l,
                    c: span.c,
                }
            } else {
                *span
            };
            Products::Cons(Chain::Last(Factor::Span(value)), Box::new(Products::Nil))
        }
        Expr::Or(left, right) => {
            let a = normalize(arena, definitions, depth, neg, left);
            let b = normalize(arena, definitions, depth, neg, right);
            append(a, b)
        }
        Expr::Seq(left, right) => {
            if neg {
                let a = normalize(arena, definitions, depth, true, right);
                let b = normalize(arena, definitions, depth, true, left);
                product(arena, Operation::Seq, &a, &b)
            } else {
                let a = normalize(arena, definitions, depth, false, left);
                let b = normalize(arena, definitions, depth, false, right);
                product(arena, Operation::Seq, &a, &b)
            }
        }
        Expr::And(left, right) => {
            let a = normalize(arena, definitions, depth, neg, left);
            let b = normalize(arena, definitions, depth, neg, right);
            product(arena, Operation::And, &a, &b)
        }
        Expr::Conv(inner) => normalize(arena, definitions, depth, !neg, inner),
        Expr::Call(index) => {
            if depth == 0 {
                Products::Cons(Chain::Last(Factor::Pending), Box::new(Products::Nil))
            } else if *index < definitions.len() {
                normalize(arena, definitions, depth - 1, neg, &definitions[*index])
            } else {
                Products::Nil
            }
        }
    }
}

fn collect(products: &Products) -> (Answers, bool) {
    match products {
        Products::Nil => (Answers::Nil, true),
        Products::Cons(chain, rest) => {
            let (answers, closed) = collect(rest);
            match chain {
                Chain::Last(Factor::Span(span)) => {
                    (Answers::Cons(*span, Box::new(answers)), closed)
                }
                // Any other normalized chain still depends on a pending call.
                _ => (answers, false),
            }
        }
    }
}

/// Emit the historical normalized spans at this unfolding depth. The flag
/// reports whether every surviving product is call-free. Each span's term IDs
/// must belong to `arena`.
pub fn round(
    arena: &mut Store,
    definitions: &[Expr],
    depth: usize,
    query: &Expr,
) -> (Answers, bool) {
    let products = normalize(arena, definitions, depth, false, query);
    collect(&products)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::{Node, TermId};

    fn ground(arena: &mut Store, left: u32, right: u32) -> Expr {
        Expr::Span(Span {
            l: arena.alloc(Node::Sym(left)),
            r: arena.alloc(Node::Sym(right)),
            c: arena.alloc(Node::Nil),
        })
    }

    fn seq(left: Expr, right: Expr) -> Expr {
        Expr::Seq(Box::new(left), Box::new(right))
    }

    fn or(left: Expr, right: Expr) -> Expr {
        Expr::Or(Box::new(left), Box::new(right))
    }

    fn symbol(arena: &mut Store, id: TermId) -> u32 {
        match arena.read(id) {
            Node::Sym(symbol) => symbol,
            _ => panic!("expected a ground symbol"),
        }
    }

    fn endpoints(arena: &mut Store, answers: &Answers) -> Vec<(u32, u32)> {
        let mut result = Vec::new();
        let mut rest = answers;
        while let Answers::Cons(span, tail) = rest {
            result.push((symbol(arena, span.l), symbol(arena, span.r)));
            rest = tail;
        }
        result
    }

    #[test]
    fn rejecting_boundary_eliminates_a_productive_pending_call() {
        let mut arena = Store::new();
        let definitions = [or(ground(&mut arena, 1, 2), Expr::Call(0))];
        let prefix = seq(ground(&mut arena, 0, 1), Expr::Call(0));
        let chain = seq(prefix, ground(&mut arena, 2, 3));
        let rejected = seq(chain, ground(&mut arena, 4, 5));
        let query = or(rejected, ground(&mut arena, 6, 7));

        let (_, naive_closed) = crate::eval::round(&mut arena, &definitions, 0, &query);
        assert!(!naive_closed);
        let (answers, closed) = round(&mut arena, &definitions, 0, &query);
        assert!(closed);
        assert_eq!(endpoints(&mut arena, &answers), [(6, 7)]);
    }

    #[test]
    fn a_pending_factor_keeps_a_mixed_chain_open() {
        let mut arena = Store::new();
        let definitions = [ground(&mut arena, 1, 2)];
        let prefix = seq(ground(&mut arena, 0, 1), Expr::Call(0));
        let chain = seq(prefix, ground(&mut arena, 2, 3));
        let query = or(chain, ground(&mut arena, 4, 5));

        let (answers, closed) = round(&mut arena, &definitions, 0, &query);
        assert!(!closed);
        assert_eq!(endpoints(&mut arena, &answers), [(4, 5)]);
        let (answers, closed) = round(&mut arena, &definitions, 1, &query);
        assert!(closed);
        assert_eq!(endpoints(&mut arena, &answers), [(0, 3), (4, 5)]);
    }

    #[test]
    fn deferred_conjunction_remains_open_until_its_call_unfolds() {
        let mut arena = Store::new();
        let definitions = [ground(&mut arena, 1, 2)];
        let chain = seq(ground(&mut arena, 0, 1), Expr::Call(0));
        let query = Expr::And(Box::new(chain), Box::new(ground(&mut arena, 0, 2)));

        let (answers, closed) = round(&mut arena, &definitions, 0, &query);
        assert!(!closed && matches!(answers, Answers::Nil));
        let (answers, closed) = round(&mut arena, &definitions, 1, &query);
        assert!(closed);
        assert_eq!(endpoints(&mut arena, &answers), [(0, 2)]);
    }

    #[test]
    fn converse_reverses_sequence_products() {
        let mut arena = Store::new();
        let left = or(ground(&mut arena, 0, 2), ground(&mut arena, 1, 2));
        let right = or(ground(&mut arena, 2, 3), ground(&mut arena, 2, 4));
        let query = Expr::Conv(Box::new(seq(left, right)));

        let (answers, closed) = round(&mut arena, &[], 0, &query);
        assert!(closed);
        assert_eq!(
            endpoints(&mut arena, &answers),
            [(3, 0), (3, 1), (4, 0), (4, 1)]
        );
    }
}
