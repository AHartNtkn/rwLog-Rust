//! Check candidate synthesis values against finite native evaluator rounds.

use crate::{
    eval::{Answers, Expr, Unfolding},
    store::Node,
    synthesis_buckets::Bucket,
    synthesis_index,
};

/// A compiled point query and the numeric value named by its right endpoint.
pub struct Point {
    pub query: Expr,
    pub value: u128,
}

#[derive(Clone, Copy)]
pub struct Limits {
    pub points: usize,
    pub depth: usize,
    pub scans: usize,
}

pub struct Verified {
    pub bucket: Bucket,
    pub values: Vec<u128>,
}

pub enum Outcome {
    Verified(Verified),
    Absent(usize),
    Pending(usize),
    InvalidRoot,
    CapacityLimit,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub(crate) enum PointResult {
    Found,
    Absent,
    Pending,
}

const MAX_POINTS: usize = isize::MAX as usize / 128;
const MAX_DEPTH: usize = 128;
const MAX_SCANS: usize = 128;

fn witness(session: &mut Unfolding, answers: &Answers, remaining: usize) -> bool {
    if remaining == 0 {
        return false;
    }
    match answers {
        Answers::Nil => false,
        Answers::Cons(span, tail) => {
            if let Some(Node::Nil) = session.inspect(span.c) {
                true
            } else {
                witness(session, tail, remaining - 1)
            }
        }
    }
}

pub(crate) fn check_point(
    session: Unfolding,
    query: &Expr,
    depth: usize,
    scans: usize,
) -> (PointResult, Unfolding) {
    let ((answers, closed), mut next) = session.evaluate(depth, query);
    let result = match &answers {
        Answers::Nil if closed => PointResult::Absent,
        Answers::Nil => PointResult::Pending,
        Answers::Cons(_, _) => {
            if witness(&mut next, &answers, scans) {
                PointResult::Found
            } else {
                PointResult::Pending
            }
        }
    };
    (result, next)
}

fn collect(
    mut session: Unfolding,
    points: &[Point],
    depth: usize,
    scans: usize,
) -> (Unfolding, Vec<u128>, usize, bool) {
    let mut values = Vec::new();
    let mut i = 0;
    let mut absent = false;
    while i < points.len() {
        let point = &points[i];
        let (result, next) = check_point(session, &point.query, depth, scans);
        session = next;
        match result {
            PointResult::Absent => {
                absent = true;
                break;
            }
            PointResult::Pending => break,
            PointResult::Found => values.push(point.value),
        }
        i += 1;
    }
    (session, values, i, absent)
}

/// Publish a bucket only after every coordinate has a source witness in the
/// same immutable definition snapshot. Failed checks still return the
/// reusable evaluator session.
pub fn verify(
    session: Unfolding,
    provenance: &[synthesis_index::Node],
    root: usize,
    points: &[Point],
    limits: Limits,
) -> (Outcome, Unfolding) {
    if root >= provenance.len() {
        return (Outcome::InvalidRoot, session);
    }
    if points.len() > limits.points
        || limits.points > MAX_POINTS
        || limits.depth > MAX_DEPTH
        || limits.scans > MAX_SCANS
    {
        return (Outcome::CapacityLimit, session);
    }
    let (session, values, i, absent) = collect(session, points, limits.depth, limits.scans);
    if i == points.len() {
        let bucket = Bucket { start: 0, root };
        (Outcome::Verified(Verified { bucket, values }), session)
    } else if absent {
        (Outcome::Absent(i), session)
    } else {
        (Outcome::Pending(i), session)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        span::Span,
        store::{Store, TermId},
        synthesis_index::{Atom, Node as PackedNode},
    };

    const LIMITS: Limits = Limits {
        points: 4,
        depth: 1,
        scans: 4,
    };
    const PACKED: [PackedNode; 1] = [PackedNode::Atom(Atom::Argument)];

    fn call_point(input: TermId, output: TermId, nil: TermId) -> Expr {
        Expr::And(
            Box::new(Expr::Call(0)),
            Box::new(Expr::Span(Span {
                l: input,
                r: output,
                c: nil,
            })),
        )
    }

    fn example() -> (Unfolding, Point, Point) {
        let mut arena = Store::new();
        let run = arena.alloc(Node::Sym(0));
        let argument = arena.alloc(Node::Sym(1));
        let example = arena.alloc(Node::Sym(2));
        let environment = arena.alloc(Node::Sym(3));
        let zero = arena.alloc(Node::Sym(4));
        let successor = arena.alloc(Node::Sym(5));
        let one = arena.alloc(Node::App(successor, zero));
        let env_input = arena.alloc(Node::App(example, one));
        let observation = arena.alloc(Node::App(env_input, environment));
        let run_arg = arena.alloc(Node::App(run, argument));
        let input = arena.alloc(Node::App(run_arg, observation));
        let nil = arena.alloc(Node::Nil);

        let variable = arena.root();
        let variable_input = arena.alloc(Node::App(example, variable));
        let generic_observation = arena.alloc(Node::App(variable_input, environment));
        let generic_run = arena.alloc(Node::App(run_arg, generic_observation));
        let relation = Expr::Span(Span {
            l: generic_run,
            r: variable,
            c: nil,
        });
        let positive = Point {
            query: call_point(input, one, nil),
            value: 1,
        };
        let negative = Point {
            query: call_point(input, zero, nil),
            value: 0,
        };
        (Unfolding::new(arena, vec![relation]), positive, negative)
    }

    #[test]
    fn source_calls_produce_a_bucket_and_reject_an_incorrect_coordinate() {
        let (session, good, bad) = example();
        let points = [good, bad];
        let (result, session) = verify(session, &PACKED, 0, &points[..1], LIMITS);
        match result {
            Outcome::Verified(bucket) => {
                assert_eq!(bucket.values, vec![1]);
                assert_eq!(bucket.bucket.start, 0);
                assert_eq!(bucket.bucket.root, 0);
                let grouped = crate::synthesis_buckets::group(
                    &PACKED,
                    &[bucket.bucket],
                    &bucket.values,
                    1,
                    crate::synthesis_buckets::Limits {
                        buckets: 1,
                        nodes: 1,
                        work: 1,
                    },
                )
                .unwrap();
                assert_eq!(grouped.buckets, vec![bucket.bucket]);
            }
            _ => panic!("the source relation should witness this point"),
        }
        let (result, _) = verify(session, &PACKED, 0, &points, LIMITS);
        assert!(matches!(result, Outcome::Absent(1)));
    }

    #[test]
    fn incomplete_checks_preserve_the_session_without_publishing_a_bucket() {
        let (session, good, _) = example();
        let points = [good];
        let (result, session) = verify(session, &PACKED, 0, &points, Limits { depth: 0, ..LIMITS });
        assert!(matches!(result, Outcome::Pending(0)));
        let (result, session) = verify(session, &PACKED, 0, &points, Limits { scans: 0, ..LIMITS });
        assert!(matches!(result, Outcome::Pending(0)));
        let (result, _) = verify(session, &PACKED, 0, &points, LIMITS);
        assert!(matches!(result, Outcome::Verified(_)));
    }
}
