//! Separate functional dependency and domain coverage checks for source rewrites.

use crate::{
    eval::Expr,
    span::Span,
    store::{Node, Store, TermId},
};

struct Usage {
    root: bool,
    other: bool,
}

pub enum Rewrite {
    Fused(Expr),
    Erased(Expr),
    WorkLimit,
    Unchanged,
}

fn variables(arena: &mut Store, term: TermId, fuel: usize) -> Option<(Usage, usize)> {
    if fuel == 0 {
        return None;
    }
    let remaining = fuel - 1;
    let usage = match arena.read(term) {
        Node::V0 => Usage {
            root: true,
            other: false,
        },
        Node::VL(_) | Node::VR(_) => Usage {
            root: false,
            other: true,
        },
        Node::Sym(_) | Node::Nil => Usage {
            root: false,
            other: false,
        },
        Node::App(left, right) => {
            let Some((a, remaining)) = variables(arena, left, remaining) else {
                return None;
            };
            let Some((b, remaining)) = variables(arena, right, remaining) else {
                return None;
            };
            return Some((
                Usage {
                    root: a.root || b.root,
                    other: a.other || b.other,
                },
                remaining,
            ));
        }
    };
    Some((usage, remaining))
}

fn definition(definitions: &[Expr], name: usize) -> Option<Span> {
    if name >= definitions.len() {
        return None;
    }
    match &definitions[name] {
        Expr::Span(span) => Some(*span),
        _ => None,
    }
}

fn top_shape(arena: &mut Store, span: Span) -> bool {
    if !matches!(arena.read(span.c), Node::Nil) || !matches!(arena.read(span.l), Node::V0) {
        return false;
    }
    match arena.read(span.r) {
        Node::VR(parent) => matches!(arena.read(parent), Node::V0),
        _ => false,
    }
}

fn covered(arena: &mut Store, function: Span, guard: Span) -> bool {
    if !arena.same(guard.l, guard.r)
        || !matches!(arena.read(guard.c), Node::Nil)
        || !matches!(arena.read(function.c), Node::Nil)
    {
        return false;
    }
    match arena.read(function.l) {
        Node::V0 | Node::VL(_) | Node::VR(_) => true,
        Node::Sym(_) | Node::Nil | Node::App(_, _) => arena.same(function.l, guard.l),
    }
}

fn diagonal_image(arena: &mut Store, name: usize) -> Expr {
    let root = arena.root();
    let other = arena.alloc(Node::VR(root));
    let nil = arena.alloc(Node::Nil);
    let top = Expr::Span(Span {
        l: root,
        r: other,
        c: nil,
    });
    let diagonal = Expr::Span(Span {
        l: root,
        r: root,
        c: nil,
    });
    let inverse = Expr::Conv(Box::new(Expr::Call(name)));
    Expr::And(
        Box::new(Expr::Seq(Box::new(inverse), Box::new(top))),
        Box::new(diagonal),
    )
}

fn fuse(
    arena: &mut Store,
    definitions: &[Expr],
    inverse: &Expr,
    direct: &Expr,
    scan_limit: usize,
) -> Rewrite {
    let Expr::Conv(inverted) = inverse else {
        return Rewrite::Unchanged;
    };
    let (Expr::Call(left), Expr::Call(right)) = (&**inverted, direct) else {
        return Rewrite::Unchanged;
    };
    if left != right {
        return Rewrite::Unchanged;
    }
    let Some(span) = definition(definitions, *left) else {
        return Rewrite::Unchanged;
    };
    let Some((input, remaining)) = variables(arena, span.l, scan_limit) else {
        return Rewrite::WorkLimit;
    };
    let Some((output, _)) = variables(arena, span.r, remaining) else {
        return Rewrite::WorkLimit;
    };
    if output.other || (output.root && !input.root) {
        return Rewrite::Unchanged;
    }
    Rewrite::Fused(diagonal_image(arena, *left))
}

fn erase(arena: &mut Store, definitions: &[Expr], guard: &Expr, test: &Expr) -> Rewrite {
    let (Expr::Span(guard), Expr::Seq(first, second)) = (guard, test) else {
        return Rewrite::Unchanged;
    };
    let (Expr::Call(name), Expr::Span(top)) = (&**first, &**second) else {
        return Rewrite::Unchanged;
    };
    let Some(span) = definition(definitions, *name) else {
        return Rewrite::Unchanged;
    };
    if !top_shape(arena, *top) || !covered(arena, span, *guard) {
        return Rewrite::Unchanged;
    }
    Rewrite::Erased(Expr::Span(*guard))
}

/// Rewrite a shared-input join or a guarded existential test over the same source.
/// The scan limit bounds the two operand patterns examined for functionality.
pub fn rewrite(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    scan_limit: usize,
) -> Rewrite {
    match query {
        Expr::Seq(left, right) => fuse(arena, definitions, left, right, scan_limit),
        Expr::And(guard, test) => erase(arena, definitions, guard, test),
        _ => Rewrite::Unchanged,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::{self, Answers};

    fn edge(l: TermId, r: TermId, c: TermId) -> Expr {
        Expr::Span(Span { l, r, c })
    }

    fn two_calls() -> Expr {
        Expr::Seq(
            Box::new(Expr::Conv(Box::new(Expr::Call(0)))),
            Box::new(Expr::Call(0)),
        )
    }

    fn existential(guard: Expr, top: Expr) -> Expr {
        Expr::And(
            Box::new(guard),
            Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(top))),
        )
    }

    fn holds(
        arena: &Store,
        definitions: &[Expr],
        query: &Expr,
        a: TermId,
        b: TermId,
        nil: TermId,
    ) -> bool {
        let mut arena = arena.fork();
        let ground = Expr::And(Box::new(eval::copy_expr(query)), Box::new(edge(a, b, nil)));
        let (answers, closed) = eval::round(&mut arena, definitions, 1, &ground);
        assert!(closed);
        matches!(answers, Answers::Cons(..))
    }

    #[test]
    fn constructor_function_fuses_the_two_calls_without_extra_outputs() {
        let mut arena = Store::new();
        let root = arena.root();
        let nil = arena.alloc(Node::Nil);
        let c = arena.alloc(Node::Sym(1));
        let d = arena.alloc(Node::Sym(2));
        let a = arena.alloc(Node::Sym(3));
        let b = arena.alloc(Node::Sym(4));
        let input = arena.alloc(Node::App(c, root));
        let output = arena.alloc(Node::App(d, root));
        let da = arena.alloc(Node::App(d, a));
        let db = arena.alloc(Node::App(d, b));
        let definitions = [edge(input, output, nil)];
        let query = two_calls();
        assert!(matches!(
            rewrite(&mut arena, &definitions, &query, 5),
            Rewrite::WorkLimit
        ));
        let Rewrite::Fused(residual) = rewrite(&mut arena, &definitions, &query, 6) else {
            panic!("both output occurrences are determined by the live input");
        };
        for plan in [&query, &residual] {
            assert!(holds(&arena, &definitions, plan, da, da, nil));
            assert!(!holds(&arena, &definitions, plan, da, db, nil));
        }
    }

    #[test]
    fn partial_function_keeps_outside_domain_refutation() {
        let mut arena = Store::new();
        let root = arena.root();
        let other = arena.alloc(Node::VR(root));
        let nil = arena.alloc(Node::Nil);
        let c = arena.alloc(Node::Sym(1));
        let a = arena.alloc(Node::Sym(2));
        let constructor = arena.alloc(Node::App(c, root));
        let inside = arena.alloc(Node::App(c, a));
        let definitions = [edge(constructor, root, nil)];
        let global = existential(edge(root, root, nil), edge(root, other, nil));
        assert!(matches!(
            rewrite(&mut arena, &definitions, &global, 6),
            Rewrite::Unchanged
        ));
        assert!(!holds(&arena, &definitions, &global, a, a, nil));
        assert!(holds(&arena, &definitions, &global, inside, inside, nil));

        let guarded = existential(edge(constructor, constructor, nil), edge(root, other, nil));
        let Rewrite::Erased(residual) = rewrite(&mut arena, &definitions, &guarded, 0) else {
            panic!("the constructor guard is entirely inside the checked domain");
        };
        for plan in [&guarded, &residual] {
            assert!(!holds(&arena, &definitions, plan, a, a, nil));
            assert!(holds(&arena, &definitions, plan, inside, inside, nil));
        }
    }

    #[test]
    fn totality_does_not_certify_a_functional_dependency() {
        let mut arena = Store::new();
        let root = arena.root();
        let other = arena.alloc(Node::VR(root));
        let nil = arena.alloc(Node::Nil);
        let a = arena.alloc(Node::Sym(1));
        let b = arena.alloc(Node::Sym(2));
        let definitions = [edge(root, other, nil)];
        let duplicate = two_calls();
        assert!(matches!(
            rewrite(&mut arena, &definitions, &duplicate, 2),
            Rewrite::Unchanged
        ));
        assert!(holds(&arena, &definitions, &duplicate, a, b, nil));

        let original = existential(edge(root, root, nil), edge(root, other, nil));
        let Rewrite::Erased(residual) = rewrite(&mut arena, &definitions, &original, 0) else {
            panic!("the unconstrained input variable supplies a witness everywhere");
        };
        for plan in [&original, &residual] {
            assert!(holds(&arena, &definitions, plan, a, a, nil));
            assert!(holds(&arena, &definitions, plan, b, b, nil));
        }
    }
}
