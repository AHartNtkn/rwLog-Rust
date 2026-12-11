//! Compile a finite source relation into a boundary observation on a closed path.

use super::{From, Projection, Session};
use crate::{
    eval::Expr,
    finite_closure::Fact,
    finite_plan::read_facts,
    producer_streams::MAX_SLOTS,
    store::{Tbl, TermId},
};

pub struct DemandLimits {
    pub facts: usize,
    pub lookups: usize,
}

pub enum DemandProjection {
    Complete { terms: Vec<TermId>, lookups: usize },
    Unsupported,
    CapacityLimit,
}

fn carrier(vertices: &[TermId]) -> (Vec<TermId>, Vec<usize>) {
    let mut handles = Vec::new();
    let mut positions = Vec::new();
    let mut next = 0;
    while next < vertices.len() {
        handles.push(vertices[next]);
        positions.push(next);
        next += 1;
    }
    (handles, positions)
}

fn select_pins(facts: &[Fact], coordinate: &From, width: usize) -> Vec<usize> {
    let mut pins = Vec::new();
    let mut next = 0;
    while next < facts.len() {
        let (left, right) = facts[next];
        let position = match coordinate {
            From::Left => left,
            From::Right => right,
        };
        if position < width {
            pins.push(position);
        }
        next += 1;
    }
    pins
}

impl Session {
    /// Pin one path boundary to the selected coordinate of a finite ground
    /// source relation. Project original handles on the opposite boundary.
    pub fn project_source(
        &mut self,
        path_boundary: From,
        demand_coordinate: From,
        demand: &Expr,
        limits: &DemandLimits,
    ) -> DemandProjection {
        let width = self.vertices.len();
        if width > MAX_SLOTS || limits.facts > MAX_SLOTS {
            return DemandProjection::CapacityLimit;
        }
        let (mut handles, candidates) = carrier(&self.vertices);
        let mut facts = Vec::new();
        self.arena.clear(Tbl::A);
        if !read_facts(&mut self.arena, &mut handles, &mut facts, demand) {
            return DemandProjection::Unsupported;
        }
        if facts.len() > limits.facts {
            return DemandProjection::CapacityLimit;
        }
        let pins = select_pins(&facts, &demand_coordinate, width);
        match self.project(path_boundary, &pins, &candidates, limits.lookups) {
            Projection::Complete { terms, lookups } => {
                DemandProjection::Complete { terms, lookups }
            }
            Projection::InvalidBoundary | Projection::WorkLimit => DemandProjection::CapacityLimit,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        separator_source::{session::Start, Limits},
        span::Span,
        store::{Node, Store},
    };

    #[test]
    fn observes_multiple_source_demands_on_one_session() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(1));
        let b = arena.alloc(Node::Sym(2));
        let c = arena.alloc(Node::Sym(3));
        let d = arena.alloc(Node::Sym(4));
        let e = arena.alloc(Node::Sym(5));
        let outside = arena.alloc(Node::Sym(6));
        let nil = arena.alloc(Node::Nil);
        let span = |l, r| Box::new(Expr::Span(Span { l, r, c: nil }));
        let first = Expr::Or(span(a, b), span(c, d));
        let second = Expr::Or(span(b, e), span(d, d));
        let source = Expr::Seq(Box::new(first), Box::new(second));
        let Start::Ready(mut session) = Session::open(
            arena,
            &source,
            &Limits {
                factors: 2,
                facts_per_factor: 2,
                cells: 75,
            },
        ) else {
            panic!("expected one compiled source path");
        };
        let limits = DemandLimits {
            facts: 2,
            lookups: 10,
        };
        let mixed = Expr::Or(span(outside, outside), span(a, e));
        let DemandProjection::Complete { terms, lookups } =
            session.project_source(From::Left, From::Left, &mixed, &limits)
        else {
            panic!("expected finite forward projection");
        };
        assert_eq!(terms.len(), 1);
        assert!(session.arena.same(terms[0], e));
        assert_eq!(lookups, 5);
        assert!(matches!(
            session.project_source(From::Left, From::Right, &Expr::Call(0), &limits),
            DemandProjection::Unsupported
        ));
        let reverse = span(outside, e);
        let DemandProjection::Complete { terms, lookups } =
            session.project_source(From::Right, From::Right, &reverse, &limits)
        else {
            panic!("expected finite reverse projection");
        };
        assert_eq!(terms.len(), 1);
        assert!(session.arena.same(terms[0], a));
        assert_eq!(lookups, 5);
        let exhausted = DemandLimits {
            facts: 2,
            lookups: 4,
        };
        assert!(matches!(
            session.project_source(From::Right, From::Right, &reverse, &exhausted),
            DemandProjection::CapacityLimit
        ));
        let all_outside = span(outside, outside);
        let DemandProjection::Complete { terms, lookups } =
            session.project_source(From::Right, From::Right, &all_outside, &exhausted)
        else {
            panic!("expected empty projection for a term outside the carrier");
        };
        assert!(terms.is_empty());
        assert_eq!(lookups, 0);
        let mut arena = session.into_arena();
        assert!(matches!(arena.inspect(a), Some(Node::Sym(1))));
        assert!(matches!(arena.inspect(outside), Some(Node::Sym(6))));
    }
}
