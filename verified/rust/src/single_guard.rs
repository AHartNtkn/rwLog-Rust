//! A direct source decision for a single restricted diagonal variable.

use crate::{
    eval::Expr,
    finite_source,
    sort_decision::Declaration,
    sort_except::includes_masked,
    sort_shapes::{classify_name, Failure, Shape},
    span::Span,
    store::{Node, Store, TermId},
};

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Report {
    Empty,
    Singleton(u32),
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Decision {
    Report(Report),
    Unsupported,
    CapacityLimit,
}

fn is_root(arena: &mut Store, term: TermId) -> bool {
    matches!(arena.inspect(term), Some(Node::V0))
}

fn atom(arena: &mut Store, term: TermId) -> Option<u32> {
    match arena.inspect(term) {
        Some(Node::Sym(symbol)) => Some(symbol),
        _ => None,
    }
}

fn application(arena: &mut Store, term: TermId) -> Option<(TermId, TermId)> {
    match arena.inspect(term) {
        Some(Node::App(head, arg)) => Some((head, arg)),
        _ => None,
    }
}

fn read_sort(arena: &mut Store, term: TermId) -> Option<u32> {
    let Some((head, arg)) = application(arena, term) else {
        return None;
    };
    if is_root(arena, arg) {
        atom(arena, head)
    } else {
        None
    }
}

fn read_disequality(arena: &mut Store, term: TermId, ne: u32) -> Option<u32> {
    let Some((head, literal)) = application(arena, term) else {
        return None;
    };
    let Some((operator, arg)) = application(arena, head) else {
        return None;
    };
    if finite_source::symbol(arena, operator, ne) && is_root(arena, arg) {
        atom(arena, literal)
    } else {
        None
    }
}

fn read_mask(
    arena: &mut Store,
    mut guards: TermId,
    ne: u32,
    mut remaining: usize,
) -> Result<Vec<u32>, Failure> {
    let mut mask = Vec::new();
    loop {
        match arena.inspect(guards) {
            Some(Node::Nil) => return Ok(mask),
            Some(Node::App(guard, rest)) => {
                if remaining == 0 {
                    return Err(Failure::CapacityLimit);
                }
                let Some(symbol) = read_disequality(arena, guard, ne) else {
                    return Err(Failure::Unsupported);
                };
                mask.push(symbol);
                remaining -= 1;
                guards = rest;
            }
            _ => return Err(Failure::Unsupported),
        }
    }
}

fn read_header(arena: &mut Store, span: Span) -> Option<(u32, TermId)> {
    if !is_root(arena, span.l) || !is_root(arena, span.r) {
        return None;
    }
    let Some((guard, rest)) = application(arena, span.c) else {
        return None;
    };
    let Some(sort) = read_sort(arena, guard) else {
        return None;
    };
    Some((sort, rest))
}

/// Decide a literal `x -> x` span with guards `sort(x), x != a, ...`.
/// On refusal the caller keeps the original query and arena nodes.
pub fn try_decide(
    arena: &mut Store,
    sorts: &[Declaration],
    query: &Expr,
    ne: u32,
    key_limit: usize,
    disequality_limit: usize,
) -> Decision {
    let Expr::Span(span) = query else {
        return Decision::Unsupported;
    };
    let Some((sort, rest)) = read_header(arena, *span) else {
        return Decision::Unsupported;
    };
    let mask = match read_mask(arena, rest, ne, disequality_limit) {
        Ok(mask) => mask,
        Err(Failure::Unsupported) => return Decision::Unsupported,
        Err(Failure::CapacityLimit) => return Decision::CapacityLimit,
    };
    let shape = match classify_name(sorts, sort, key_limit) {
        Ok(shape) => shape,
        Err(Failure::Unsupported) => return Decision::Unsupported,
        Err(Failure::CapacityLimit) => return Decision::CapacityLimit,
    };
    if includes_masked(&shape, &Shape::Empty, &mask) {
        Decision::Report(Report::Empty)
    } else if let Shape::Singleton(symbol) = shape {
        Decision::Report(Report::Singleton(symbol))
    } else {
        Decision::Unsupported
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{round, Answers},
        sort_decision::{Case, DefaultCase},
        span::Span,
    };

    const NE: u32 = 1;
    const SORT: u32 = 2;
    const A: u32 = 3;

    fn query(arena: &mut Store, sort: u32, excluded: &[u32]) -> Expr {
        let root = arena.root();
        let mut guards = arena.alloc(Node::Nil);
        let ne = arena.alloc(Node::Sym(NE));
        let test = arena.alloc(Node::App(ne, root));
        for &symbol in excluded.iter().rev() {
            let literal = arena.alloc(Node::Sym(symbol));
            let guard = arena.alloc(Node::App(test, literal));
            guards = arena.alloc(Node::App(guard, guards));
        }
        let sort = arena.alloc(Node::Sym(sort));
        let guard = arena.alloc(Node::App(sort, root));
        let guards = arena.alloc(Node::App(guard, guards));
        Expr::Span(Span {
            l: root,
            r: root,
            c: guards,
        })
    }

    #[test]
    fn the_exact_atom_disequality_refutes_the_singleton() {
        let sorts = [Declaration {
            name: SORT,
            cases: vec![Case {
                constructor: A,
                children: vec![],
            }],
            default: None,
        }];
        let mut arena = Store::new();
        let accepted = query(&mut arena, SORT, &[4]);
        let rejected = query(&mut arena, SORT, &[4, A]);
        let missing = query(&mut arena, 55, &[]);
        assert_eq!(
            try_decide(&mut arena, &sorts, &accepted, NE, 0, 1),
            Decision::Report(Report::Singleton(A))
        );
        assert_eq!(
            try_decide(&mut arena, &sorts, &rejected, NE, 0, 2),
            Decision::Report(Report::Empty)
        );
        assert_eq!(
            try_decide(&mut arena, &sorts, &missing, NE, 0, 0),
            Decision::Report(Report::Empty)
        );
        assert_eq!(
            try_decide(&mut arena, &sorts, &rejected, NE, 0, 1),
            Decision::CapacityLimit
        );

        use crate::{
            eval::{Answers, Unfolding},
            optimization_plan::{Config, InitialPlan},
            search::{Search, SearchStep},
        };
        let plans = [
            InitialPlan::SingleGuard { ne: NE, key_limit: 0, disequality_limit: 1 },
            InitialPlan::SingleGuard { ne: NE, key_limit: 0, disequality_limit: 2 },
        ];
        let fallback = Config { root_fuel: 0, pair_capacity: 0, boolean: None, word: None };
        let search = Search::new(Unfolding::new(arena, vec![]), rejected);
        let (event, attempts) = search.advance_with_plans(&sorts, fallback, &plans);
        assert!(matches!(event, SearchStep::Complete { depth: 0, answers: Answers::Nil, .. }));
        assert_eq!(attempts, 2);
    }

    #[test]
    fn an_infinite_shape_declines_without_changing_the_general_round() {
        let sorts = [Declaration {
            name: SORT,
            cases: vec![],
            default: Some(DefaultCase {
                excluded: vec![(A, 0)],
                child_sort: None,
            }),
        }];
        let mut arena = Store::new();
        let expression = query(&mut arena, SORT, &[A]);
        assert_eq!(
            try_decide(&mut arena, &sorts, &expression, NE, 1, 1),
            Decision::Unsupported
        );
        assert_eq!(
            try_decide(&mut arena, &sorts, &expression, NE, 0, 1),
            Decision::CapacityLimit
        );
        let Expr::Span(original) = &expression else {
            unreachable!()
        };
        let (answers, closed) = round(&mut arena, &[], 0, &expression);
        assert!(closed);
        let Answers::Cons(retained, tail) = answers else {
            panic!("expected the original span")
        };
        assert!(
            arena.same(original.l, retained.l)
                && arena.same(original.r, retained.r)
                && arena.same(original.c, retained.c)
        );
        assert!(matches!(*tail, Answers::Nil));
    }
}
