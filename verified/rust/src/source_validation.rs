//! Check first-order spans and defined calls in the encoded source table.

use crate::{
    eval::Expr,
    span::Span,
    store::{Node, Store, Tbl, TermId},
};

fn first_order(arena: &mut Store, term: TermId, needs_head: bool) -> bool {
    let Some(node) = arena.inspect(term) else {
        return false;
    };
    let table = if needs_head { Tbl::A } else { Tbl::B };
    if let Some(answer) = arena.get_flag(table, term) {
        return answer;
    }
    let answer = match node {
        Node::V0 | Node::VL(_) | Node::VR(_) => match needs_head {
            true => false,
            false => true,
        },
        Node::Sym(_) | Node::Nil => true,
        Node::App(function, argument) => {
            first_order(arena, function, true) && first_order(arena, argument, false)
        }
    };
    arena.set_flag(table, term, answer);
    answer
}

fn constraints(arena: &mut Store, mut list: TermId) -> bool {
    loop {
        match arena.inspect(list) {
            Some(Node::Nil) => return true,
            Some(Node::App(constraint, rest)) => {
                if !first_order(arena, constraint, true) {
                    return false;
                }
                list = rest;
            }
            _ => return false,
        }
    }
}

fn check_span(arena: &mut Store, span: Span) -> bool {
    first_order(arena, span.l, false)
        && first_order(arena, span.r, false)
        && constraints(arena, span.c)
}

fn check_expr(arena: &mut Store, definitions: usize, expr: &Expr) -> bool {
    match expr {
        Expr::Zero => true,
        Expr::Call(name) => *name < definitions,
        Expr::Span(span) => check_span(arena, *span),
        Expr::Conv(inner) => check_expr(arena, definitions, inner),
        Expr::Or(left, right) | Expr::And(left, right) | Expr::Seq(left, right) => {
            check_expr(arena, definitions, left) && check_expr(arena, definitions, right)
        }
    }
}

/// Check the structural portion of source well-formedness. Source definition
/// names are the unique indices of this table. The caller supplies checked
/// sort well-formedness evidence separately.
pub fn check(arena: &mut Store, definitions: &[Expr], query: &Expr) -> bool {
    arena.clear(Tbl::A);
    arena.clear(Tbl::B);
    let count = definitions.len();
    if !check_expr(arena, count, query) {
        return false;
    }
    let mut index = 0;
    while index < count {
        if !check_expr(arena, count, &definitions[index]) {
            return false;
        }
        index += 1;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_variable_heads_bare_constraints_and_bad_lists() {
        let mut arena = Store::new();
        let variable = arena.root();
        let symbol = arena.alloc(Node::Sym(0));
        let nil = arena.alloc(Node::Nil);
        let bad = arena.alloc(Node::App(variable, symbol));
        let bad_atom = arena.alloc(Node::App(variable, nil));
        let valid_constraint = arena.alloc(Node::App(symbol, variable));
        let list = arena.alloc(Node::App(valid_constraint, nil));
        let query = |l, c| Expr::Span(Span { l, r: variable, c });
        assert!(check(&mut arena, &[], &query(variable, list)));
        assert!(check(&mut arena, &[], &query(nil, nil)));
        assert!(!check(&mut arena, &[], &query(bad, nil)));
        assert!(!check(&mut arena, &[], &query(variable, bad_atom)));
        assert!(!check(&mut arena, &[], &query(variable, symbol)));
    }

    #[test]
    fn visits_all_definition_bodies_and_keeps_open_constraints() {
        let mut arena = Store::new();
        assert!(!check(&mut arena, &[], &Expr::Call(0)));
        assert!(!check(&mut arena, &[Expr::Call(1)], &Expr::Zero));
        assert!(check(&mut arena, &[Expr::Call(0)], &Expr::Call(0)));
    }
}
