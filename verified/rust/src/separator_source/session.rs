//! Reuse an exact source path under finite boundary restrictions.

pub mod source_demand;

use super::{all_allowed, compile, complete, read_chain, Limits, Read};
use crate::{
    eval::Expr,
    finite_closure::Fact,
    producer_streams::MAX_SLOTS,
    separator_path::{Lookup, Path, Start as PathStart},
    store::{Store, Tbl, TermId},
};

/// One completed path and the carrier that gives its row positions meaning.
pub struct Session {
    arena: Store,
    vertices: Vec<TermId>,
    path: Path,
    suffix: usize,
}

pub enum Start {
    Ready(Session),
    Unsupported(Store),
    CapacityLimit(Store),
}

/// Which boundary is pinned. The result projects onto the other boundary.
pub enum From {
    Left,
    Right,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Pin {
    Found { position: usize, probes: usize },
    Missing { probes: usize },
    WorkLimit { probes: usize },
}

pub enum Projection {
    Complete { terms: Vec<TermId>, lookups: usize },
    InvalidBoundary,
    WorkLimit,
}

fn build(arena: Store, vertices: Vec<TermId>, parts: &[Vec<Fact>], limits: &Limits) -> Start {
    let width = vertices.len();
    if width > MAX_SLOTS {
        return Start::CapacityLimit(arena);
    }
    let Some(stages) = compile(parts, width, limits.facts_per_factor) else {
        return Start::CapacityLimit(arena);
    };
    let suffix = stages.len();
    let PathStart::Ready(path) = Path::start(stages, all_allowed(width), limits.cells) else {
        return Start::CapacityLimit(arena);
    };
    Start::Ready(Session {
        arena,
        vertices,
        path: complete(path),
        suffix,
    })
}

fn positions_live(positions: &[usize], width: usize) -> bool {
    let mut cursor = 0;
    while cursor < positions.len() {
        if positions[cursor] >= width {
            return false;
        }
        cursor += 1;
    }
    true
}

fn fits_lookups(pins: usize, candidates: usize, limit: usize) -> bool {
    pins == 0 || candidates <= limit / pins
}

fn matches_pin(path: &Path, suffix: usize, from: &From, pin: usize, candidate: usize) -> bool {
    match from {
        From::Left => matches!(path.lookup(suffix, pin, candidate), Lookup::Known(true)),
        From::Right => matches!(path.lookup(suffix, candidate, pin), Lookup::Known(true)),
    }
}

fn probe(
    path: &Path,
    suffix: usize,
    from: &From,
    pins: &[usize],
    candidate: usize,
) -> (bool, usize) {
    let mut examined = 0;
    while examined < pins.len() {
        let yes = matches_pin(path, suffix, from, pins[examined], candidate);
        examined += 1;
        if yes {
            return (true, examined);
        }
    }
    (false, examined)
}

impl Session {
    /// Prepare one source chain, retaining its arena even when it declines.
    pub fn open(mut arena: Store, query: &Expr, limits: &Limits) -> Start {
        if !matches!(query, Expr::Seq(_, _)) {
            return Start::Unsupported(arena);
        }
        if limits.factors > MAX_SLOTS
            || limits.facts_per_factor > MAX_SLOTS
            || limits.cells > MAX_SLOTS
        {
            return Start::CapacityLimit(arena);
        }
        arena.clear(Tbl::A);
        let mut vertices = Vec::new();
        let mut parts = Vec::new();
        match read_chain(&mut arena, &mut vertices, &mut parts, query, limits) {
            Read::Ready => build(arena, vertices, &parts, limits),
            Read::Unsupported => Start::Unsupported(arena),
            Read::CapacityLimit => Start::CapacityLimit(arena),
        }
    }

    /// Translate one handle from this arena to a local checked position.
    /// Only the arena tick count changes, by one per equality probe.
    pub fn pin(&mut self, target: TermId, limit: usize) -> Pin {
        let mut cursor = 0;
        while cursor < self.vertices.len() {
            if cursor == limit {
                return Pin::WorkLimit { probes: cursor };
            }
            if self.arena.same(self.vertices[cursor], target) {
                return Pin::Found {
                    position: cursor,
                    probes: cursor + 1,
                };
            }
            cursor += 1;
        }
        Pin::Missing { probes: cursor }
    }

    /// Project the requested opposite-side carrier positions. Every listed
    /// position is checked, and work admission bounds all attempted cells.
    /// Returned handles refer to the original arena. No row is rebuilt.
    pub fn project(
        &self,
        from: From,
        pins: &[usize],
        candidates: &[usize],
        limit: usize,
    ) -> Projection {
        if pins.len() > MAX_SLOTS
            || candidates.len() > MAX_SLOTS
            || !fits_lookups(pins.len(), candidates.len(), limit)
        {
            return Projection::WorkLimit;
        }
        let width = self.vertices.len();
        if !positions_live(pins, width) || !positions_live(candidates, width) {
            return Projection::InvalidBoundary;
        }
        let mut terms = Vec::new();
        let mut lookups = 0;
        let mut next = 0;
        while next < candidates.len() {
            let candidate = candidates[next];
            let (yes, probes) = probe(&self.path, self.suffix, &from, pins, candidate);
            lookups += probes;
            if yes {
                terms.push(self.vertices[candidate]);
            }
            next += 1;
        }
        Projection::Complete { terms, lookups }
    }

    /// Recover the original arena and all of its term identifiers.
    pub fn into_arena(self) -> Store {
        self.arena
    }
}

pub mod parameter;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{span::Span, store::Node};

    #[test]
    fn reuses_original_handles_in_both_directions_with_exact_probe_counts() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(1));
        let b = arena.alloc(Node::Sym(2));
        let c = arena.alloc(Node::Sym(3));
        let d = arena.alloc(Node::Sym(4));
        let e = arena.alloc(Node::Sym(5));
        let excluded = arena.alloc(Node::Sym(6));
        let nil = arena.alloc(Node::Nil);
        let span = |l, r| Box::new(Expr::Span(Span { l, r, c: nil }));
        let first = Expr::Or(span(a, b), span(c, d));
        let second = Expr::Or(span(b, e), span(d, d));
        let query = Expr::Seq(Box::new(first), Box::new(second));
        let limits = Limits {
            factors: 2,
            facts_per_factor: 2,
            cells: 75,
        };
        let Start::Ready(mut session) = Session::open(arena, &query, &limits) else {
            panic!("a checked finite path should open once");
        };
        let Pin::Found { position: pa, .. } = session.pin(a, 1) else {
            panic!("first source handle");
        };
        let Pin::Found { position: pc, .. } = session.pin(c, 3) else {
            panic!("second source handle");
        };
        let Pin::Found { position: pd, .. } = session.pin(d, 4) else {
            panic!("first endpoint handle");
        };
        let Pin::Found { position: pe, .. } = session.pin(e, 5) else {
            panic!("second endpoint handle");
        };
        assert_eq!(session.pin(e, 4), Pin::WorkLimit { probes: 4 });
        assert_eq!(session.pin(excluded, 5), Pin::Missing { probes: 5 });
        assert!(matches!(
            session.project(From::Left, &[pa, pc], &[pd, pe], 3),
            Projection::WorkLimit
        ));
        assert!(matches!(
            session.project(From::Left, &[pa], &[5], 1),
            Projection::InvalidBoundary
        ));
        let before = session.arena.ticks();
        for _ in 0..2 {
            let Projection::Complete { terms, lookups } =
                session.project(From::Left, &[pa, pc], &[pd, pe], 4)
            else {
                panic!("cached opposite-facing projection");
            };
            assert_eq!(lookups, 3);
            assert_eq!(terms.len(), 2);
            let Projection::Complete { terms, lookups } =
                session.project(From::Right, &[pe], &[pc, pa], 2)
            else {
                panic!("cached reverse projection");
            };
            assert_eq!(lookups, 2);
            assert_eq!(terms.len(), 1);
            let Projection::Complete { terms, lookups } =
                session.project(From::Right, &[], &[pc, pa], 0)
            else {
                panic!("the empty checked pin list denotes no pairs");
            };
            assert_eq!(lookups, 0);
            assert!(terms.is_empty());
        }
        assert_eq!(session.arena.ticks(), before);
        let Projection::Complete { terms, .. } = session.project(From::Right, &[pe], &[pc, pa], 2)
        else {
            panic!("cache still live");
        };
        let mut arena = session.into_arena();
        assert!(arena.same(terms[0], a));
        assert!(matches!(arena.inspect(excluded), Some(Node::Sym(6))));
    }
}
