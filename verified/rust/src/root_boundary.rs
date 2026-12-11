//! Bounded root and arity checks at a join boundary.

use crate::{
    eval::Expr,
    store::{Node, Store, TermId},
};

struct Key {
    symbol: Option<u32>,
    arity: usize,
}

fn spend(fuel: &mut usize) -> bool {
    if *fuel == 0 {
        return false;
    }
    *fuel -= 1;
    true
}

fn read_root(arena: &mut Store, term: TermId, fuel: &mut usize) -> Option<Key> {
    if !spend(fuel) {
        return None;
    }
    let Some(node) = arena.inspect(term) else {
        return None;
    };
    match node {
        Node::Sym(symbol) => Some(Key {
            symbol: Some(symbol),
            arity: 0,
        }),
        Node::Nil => Some(Key {
            symbol: None,
            arity: 0,
        }),
        Node::App(function, _) => {
            let Some(base) = read_root(arena, function, fuel) else {
                return None;
            };
            if base.arity == usize::MAX {
                return None;
            }
            Some(Key {
                symbol: base.symbol,
                arity: base.arity + 1,
            })
        }
        Node::V0 | Node::VL(_) | Node::VR(_) => None,
    }
}

fn same_key(left: &Key, right: &Key) -> bool {
    if left.arity != right.arity {
        return false;
    }
    match (left.symbol, right.symbol) {
        (Some(left), Some(right)) => left == right,
        (None, None) => true,
        _ => false,
    }
}

fn endpoint(arena: &mut Store, expr: &Expr, right: bool, fuel: &mut usize) -> Option<Key> {
    if !spend(fuel) {
        return None;
    }
    match expr {
        Expr::Zero | Expr::Call(_) => None,
        Expr::Span(span) => {
            let term = if right { span.r } else { span.l };
            read_root(arena, term, fuel)
        }
        Expr::Conv(body) => endpoint(arena, body, !right, fuel),
        Expr::Seq(left, other) => {
            let body = if right { other } else { left };
            endpoint(arena, body, right, fuel)
        }
        Expr::And(left, other) => match endpoint(arena, left, right, fuel) {
            Some(root) => Some(root),
            None => endpoint(arena, other, right, fuel),
        },
        Expr::Or(left, other) => {
            let Some(root) = endpoint(arena, left, right, fuel) else {
                return None;
            };
            let Some(other) = endpoint(arena, other, right, fuel) else {
                return None;
            };
            if same_key(&root, &other) {
                Some(root)
            } else {
                None
            }
        }
    }
}

fn incompatible(
    arena: &mut Store,
    left: &Expr,
    left_right: bool,
    right: &Expr,
    right_right: bool,
    fuel: &mut usize,
) -> bool {
    let Some(left) = endpoint(arena, left, left_right, fuel) else {
        return false;
    };
    let Some(right) = endpoint(arena, right, right_right, fuel) else {
        return false;
    };
    !same_key(&left, &right)
}

/// Check a join before evaluating either relation. Each visited expression
/// or arena node consumes one unit of the shared work allowance. An
/// inconclusive result leaves the query available for general search.
pub fn refutes(arena: &mut Store, expr: &Expr, mut fuel: usize) -> bool {
    match expr {
        Expr::Seq(left, right) => incompatible(arena, left, true, right, false, &mut fuel),
        Expr::And(left, right) => {
            incompatible(arena, left, false, right, false, &mut fuel)
                || incompatible(arena, left, true, right, true, &mut fuel)
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{Answers, Unfolding},
        search::{Search, SearchInit, SearchStep},
        span::Span,
        word_plan::WordSymbols,
    };

    #[test]
    fn arity_blocks_a_join_with_a_recursive_input() {
        let mut arena = Store::new();
        let g = arena.alloc(Node::Sym(0));
        let z = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let var = arena.root();
        let g_arg = arena.alloc(Node::App(g, var));
        let left = Expr::And(
            Box::new(Expr::Call(0)),
            Box::new(Expr::Span(Span { l: var, r: g_arg, c: nil })),
        );
        let right = Expr::Span(Span { l: g, r: z, c: nil });
        let query = Expr::Seq(Box::new(left), Box::new(right));
        let before = arena.ticks();
        assert!(!refutes(&mut arena, &query, 0));
        assert_eq!(arena.ticks(), before);
        assert!(!refutes(&mut arena, &query, 6));
        let before = arena.ticks();
        assert!(refutes(&mut arena, &query, 7));
        assert_eq!(arena.ticks() - before, 3);
    }

    #[test]
    fn an_unknown_alternative_keeps_the_join_open() {
        let mut arena = Store::new();
        let g = arena.alloc(Node::Sym(0));
        let z = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let known = Expr::Span(Span { l: z, r: g, c: nil });
        let query = Expr::Seq(
            Box::new(Expr::Or(Box::new(known), Box::new(Expr::Call(0)))),
            Box::new(Expr::Span(Span { l: z, r: g, c: nil })),
        );
        assert!(!refutes(&mut arena, &query, 32));
    }

    #[test]
    fn checked_search_can_finish_at_the_boundary() {
        let mut arena = Store::new();
        let g = arena.alloc(Node::Sym(0));
        let z = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let var = arena.root();
        let g_arg = arena.alloc(Node::App(g, var));
        let producer = Expr::Span(Span { l: z, r: g_arg, c: nil });
        let defs = vec![Expr::Or(Box::new(producer), Box::new(Expr::Call(0)))];
        let left = Expr::And(
            Box::new(Expr::Call(0)),
            Box::new(Expr::Span(Span { l: var, r: g_arg, c: nil })),
        );
        let right = Expr::Span(Span { l: g, r: z, c: nil });
        let query = Expr::Seq(Box::new(left), Box::new(right));
        let SearchInit::Ready(search) = Search::new_checked(Unfolding::new(arena, defs), query)
        else {
            panic!("the recursive producer and query are structurally valid");
        };
        let symbols = WordSymbols { nil: 10, zero: 11, one: 12 };
        assert!(matches!(
            search.advance_root(7, symbols, 0),
            SearchStep::Complete { depth: 0, answers: Answers::Nil, .. }
        ));
    }
}
