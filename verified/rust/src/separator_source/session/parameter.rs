//! Reuse a finite source path underneath a carried right coordinate.

use super::{Session, Start as SessionStart};
use crate::{
    eval::Expr,
    finite_closure::{fits_capacity, Fact},
    finite_plan::ground,
    separator_source::{collect, Limits},
    span::Span,
    store::{Node, Store, Tbl, TermId},
};

pub struct Cache {
    arena: Store,
    carrier: Vec<TermId>,
    facts: Vec<Fact>,
}

pub enum Start {
    Ready(Cache),
    Unsupported(Store),
    CapacityLimit(Store),
}

/// A structured endpoint represents applying its live value to its parameter.
pub struct Endpoint {
    pub live: TermId,
    pub parameter: TermId,
}

pub struct Pair {
    pub left: Endpoint,
    pub right: Endpoint,
}

pub enum Observation {
    Complete(Vec<Pair>),
    InvalidParameter,
    CapacityLimit,
}

fn peel(arena: &mut Store, term: TermId) -> Option<TermId> {
    let Node::App(live, carried) = arena.read(term) else {
        return None;
    };
    if !matches!(arena.read(carried), Node::V0) || !ground(arena, live) {
        return None;
    }
    Some(live)
}

fn strip_span(arena: &mut Store, source: &Span) -> Option<Span> {
    if !matches!(arena.read(source.c), Node::Nil) {
        return None;
    }
    let Some(left) = peel(arena, source.l) else {
        return None;
    };
    let Some(right) = peel(arena, source.r) else {
        return None;
    };
    Some(Span {
        l: left,
        r: right,
        c: source.c,
    })
}

fn strip(arena: &mut Store, source: &Expr) -> Option<Expr> {
    match source {
        Expr::Zero => Some(Expr::Zero),
        Expr::Span(span) => match strip_span(arena, span) {
            Some(live) => Some(Expr::Span(live)),
            None => None,
        },
        Expr::Or(left, right) => {
            let Some(first) = strip(arena, left) else {
                return None;
            };
            let Some(second) = strip(arena, right) else {
                return None;
            };
            Some(Expr::Or(Box::new(first), Box::new(second)))
        }
        Expr::Seq(left, right) => {
            let Some(first) = strip(arena, left) else {
                return None;
            };
            let Some(second) = strip(arena, right) else {
                return None;
            };
            Some(Expr::Seq(Box::new(first), Box::new(second)))
        }
        Expr::And(_, _) | Expr::Conv(_) | Expr::Call(_) => None,
    }
}

fn restore(carrier: &[TermId], facts: &[Fact], parameter: TermId) -> Vec<Pair> {
    let mut pairs = Vec::new();
    let mut next = 0;
    while next < facts.len() {
        let (left, right) = facts[next];
        pairs.push(Pair {
            left: Endpoint {
                live: carrier[left],
                parameter,
            },
            right: Endpoint {
                live: carrier[right],
                parameter,
            },
        });
        next += 1;
    }
    pairs
}

impl Cache {
    /// Check all source leaves, then compute the live relation once.
    pub fn open(mut arena: Store, source: &Expr, limits: &Limits) -> Start {
        arena.clear(Tbl::A);
        let Some(live) = strip(&mut arena, source) else {
            return Start::Unsupported(arena);
        };
        match Session::open(arena, &live, limits) {
            SessionStart::Unsupported(arena) => Start::Unsupported(arena),
            SessionStart::CapacityLimit(arena) => Start::CapacityLimit(arena),
            SessionStart::Ready(session) => {
                let width = session.vertices.len();
                if !fits_capacity(width, limits.cells) {
                    return Start::CapacityLimit(session.arena);
                }
                let Some(facts) = collect(&session.path, width) else {
                    return Start::Unsupported(session.arena);
                };
                Start::Ready(Cache {
                    arena: session.arena,
                    carrier: session.vertices,
                    facts,
                })
            }
        }
    }

    /// Interpret every cached pair at one ground parameter from this arena.
    pub fn observe(&mut self, parameter: TermId, pair_limit: usize) -> Observation {
        if self.facts.len() > pair_limit {
            return Observation::CapacityLimit;
        }
        if self.arena.inspect(parameter).is_none() {
            return Observation::InvalidParameter;
        }
        self.arena.clear(Tbl::A);
        if !ground(&mut self.arena, parameter) {
            return Observation::InvalidParameter;
        }
        Observation::Complete(restore(&self.carrier, &self.facts, parameter))
    }

    /// Recover the original arena for interpreting the reported endpoints.
    pub fn into_arena(self) -> Store {
        self.arena
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn carried(arena: &mut Store, left: TermId, right: TermId, c: TermId) -> Expr {
        let v0 = arena.root();
        let l = arena.alloc(Node::App(left, v0));
        let r = arena.alloc(Node::App(right, v0));
        Expr::Span(Span { l, r, c })
    }

    #[test]
    fn two_parameter_demands_share_one_exact_live_relation() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(1));
        let b = arena.alloc(Node::Sym(2));
        let c = arena.alloc(Node::Sym(3));
        let p = arena.alloc(Node::Sym(4));
        let q = arena.alloc(Node::Sym(5));
        let nil = arena.alloc(Node::Nil);
        let first = carried(&mut arena, a, b, nil);
        let second = carried(&mut arena, b, c, nil);
        let restriction = carried(&mut arena, a, a, nil);
        let path = Expr::Seq(Box::new(first), Box::new(second));
        let source = Expr::Seq(Box::new(restriction), Box::new(path));
        let Start::Ready(mut cache) = Cache::open(
            arena,
            &source,
            &Limits {
                factors: 3,
                facts_per_factor: 1,
                cells: 36,
            },
        ) else {
            panic!("expected one parameterized path");
        };
        assert!(matches!(cache.observe(p, 0), Observation::CapacityLimit));
        let Observation::Complete(first) = cache.observe(p, 1) else {
            panic!("expected the first ground parameter");
        };
        let variable = cache.arena.root();
        assert!(matches!(
            cache.observe(variable, 1),
            Observation::InvalidParameter
        ));
        let Observation::Complete(second) = cache.observe(q, 1) else {
            panic!("expected the second ground parameter");
        };
        assert_eq!(first.len(), 1);
        assert_eq!(second.len(), 1);
        let mut arena = cache.into_arena();
        assert!(arena.same(first[0].left.live, a));
        assert!(arena.same(first[0].right.live, c));
        assert!(arena.same(second[0].left.live, a));
        assert!(arena.same(second[0].right.live, c));
        assert!(arena.same(first[0].left.parameter, p));
        assert!(arena.same(first[0].right.parameter, p));
        assert!(arena.same(second[0].left.parameter, q));
        assert!(arena.same(second[0].right.parameter, q));
    }

    #[test]
    fn refuses_uses_in_another_branch_and_in_constraints() {
        let mut arena = Store::new();
        let v0 = arena.root();
        let a = arena.alloc(Node::Sym(1));
        let b = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let limits = Limits {
            factors: 2,
            facts_per_factor: 2,
            cells: 36,
        };
        let first = carried(&mut arena, a, b, nil);
        let live_use = carried(&mut arena, v0, b, nil);
        let earlier_valid = carried(&mut arena, b, a, nil);
        let choice = Expr::Or(Box::new(earlier_valid), Box::new(live_use));
        let source = Expr::Seq(Box::new(first), Box::new(choice));
        let Start::Unsupported(mut arena) = Cache::open(arena, &source, &limits) else {
            panic!("a later branch inspected the projected coordinate");
        };
        let constraint = arena.alloc(Node::App(v0, nil));
        let first = carried(&mut arena, a, b, nil);
        let guarded = carried(&mut arena, b, a, constraint);
        let source = Expr::Seq(Box::new(first), Box::new(guarded));
        assert!(matches!(
            Cache::open(arena, &source, &limits),
            Start::Unsupported(_)
        ));
    }
}
