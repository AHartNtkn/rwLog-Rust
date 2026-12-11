//! Incrementally schedule source-graded span joins.

use crate::{
    span::{compose, meet, Span},
    store::Store,
};

/// One exact premise. IDs distinguish different proofs, even if they prove
/// the same span at the same grade.
#[derive(Clone, Copy)]
pub struct Proof {
    pub id: usize,
    pub grade: usize,
    pub value: Span,
}

#[derive(Clone, Copy)]
pub enum Join {
    Compose,
    Meet,
}

/// The stable pair of proof IDs, its grade, and the outcome of one attempt.
/// A failed match remains an attempt and is consumed from the frontier.
pub struct Attempt {
    pub left_id: usize,
    pub right_id: usize,
    pub grade: usize,
    pub result: Option<Span>,
}

struct Row {
    left: Proof,
    stream: usize,
    position: usize,
    next_grade: Option<usize>,
}

enum Queue {
    Empty,
    Entry(Row, Box<Queue>),
}

fn combine_grade(left: usize, right: usize) -> Option<usize> {
    if left > usize::MAX - right {
        None
    } else {
        Some(left + right)
    }
}

fn within_budget(grade: Option<usize>, budget: usize) -> bool {
    match grade {
        Some(grade) => grade <= budget,
        None => false,
    }
}

// A threshold above the largest supported budget sorts after all finite ones.
fn no_later(a: Option<usize>, b: Option<usize>) -> bool {
    match b {
        Some(budget) => within_budget(a, budget),
        None => true,
    }
}

fn insert(queue: Queue, row: Row) -> Queue {
    match queue {
        Queue::Empty => Queue::Entry(row, Box::new(Queue::Empty)),
        Queue::Entry(head, tail) => {
            if no_later(head.next_grade, row.next_grade) {
                Queue::Entry(head, Box::new(insert(*tail, row)))
            } else {
                Queue::Entry(row, Box::new(Queue::Entry(head, tail)))
            }
        }
    }
}

fn sort_range(values: &[Proof], from: usize, to: usize) -> Vec<Proof> {
    let mut sorted = Vec::new();
    let size = to - from;
    if size == 1 {
        sorted.push(values[from]);
    } else if size > 1 {
        let split = from + size / 2;
        let left = sort_range(values, from, split);
        let right = sort_range(values, split, to);
        let mut l = 0;
        let mut r = 0;
        while l < left.len() && r < right.len() {
            if left[l].grade <= right[r].grade {
                sorted.push(left[l]);
                l += 1;
            } else {
                sorted.push(right[r]);
                r += 1;
            }
        }
        while l < left.len() {
            sorted.push(left[l]);
            l += 1;
        }
        while r < right.len() {
            sorted.push(right[r]);
            r += 1;
        }
    }
    sorted
}

fn add_row(queue: Queue, left: Proof, stream: usize, first: Proof) -> Queue {
    insert(
        queue,
        Row {
            left,
            stream,
            position: 0,
            next_grade: combine_grade(left.grade, first.grade),
        },
    )
}

fn release_row(
    arena: &mut Store,
    op: Join,
    budget: usize,
    mut row: Row,
    rights: &[Proof],
    attempted: &mut Vec<Attempt>,
) -> Option<Row> {
    while row.position < rights.len() {
        let right = rights[row.position];
        let next_grade = combine_grade(row.left.grade, right.grade);
        match next_grade {
            Some(grade) if grade <= budget => {
                let result = match op {
                    Join::Compose => compose(arena, row.left.value, right.value),
                    Join::Meet => meet(arena, row.left.value, right.value),
                };
                attempted.push(Attempt {
                    left_id: row.left.id,
                    right_id: right.id,
                    grade,
                    result,
                });
                row.position += 1;
            }
            _ => {
                row.next_grade = next_grade;
                return Some(row);
            }
        }
    }
    None
}

fn release(
    arena: &mut Store,
    op: Join,
    budget: usize,
    queue: Queue,
    streams: &[Vec<Proof>],
    attempted: &mut Vec<Attempt>,
) -> Queue {
    match queue {
        Queue::Empty => Queue::Empty,
        Queue::Entry(row, rest) => {
            if !within_budget(row.next_grade, budget) {
                Queue::Entry(row, rest)
            } else {
                let stream = row.stream;
                let pending = release_row(arena, op, budget, row, &streams[stream], attempted);
                let rest = release(arena, op, budget, *rest, streams, attempted);
                match pending {
                    None => rest,
                    Some(row) => insert(rest, row),
                }
            }
        }
    }
}

/// An agenda of sorted row cursors for one join. An immutable right batch
/// can be referenced by arbitrarily many rows without copying its proofs.
pub struct Frontier {
    op: Join,
    left: Vec<Proof>,
    streams: Vec<Vec<Proof>>,
    waiting: Queue,
}

impl Frontier {
    pub fn new(op: Join) -> Self {
        Self {
            op,
            left: Vec::new(),
            streams: Vec::new(),
            waiting: Queue::Empty,
        }
    }

    /// Advance a monotonically increasing source budget. Each fresh proof ID
    /// must be unused on its side and every span must refer to this arena.
    /// The returned batch contains only new attempts, in frontier order.
    pub fn advance(
        self,
        arena: &mut Store,
        budget: usize,
        new_left: &[Proof],
        new_right: &[Proof],
    ) -> (Vec<Attempt>, Self) {
        let Self {
            op,
            mut left,
            mut streams,
            mut waiting,
        } = self;
        if !new_right.is_empty() {
            let ordered = sort_range(new_right, 0, new_right.len());
            let stream = streams.len();
            let first = ordered[0];
            streams.push(ordered);
            let mut i = 0;
            while i < left.len() {
                waiting = add_row(waiting, left[i], stream, first);
                i += 1;
            }
        }
        let mut i = 0;
        while i < new_left.len() {
            let fact = new_left[i];
            let mut stream = 0;
            while stream < streams.len() {
                waiting = add_row(waiting, fact, stream, streams[stream][0]);
                stream += 1;
            }
            left.push(fact);
            i += 1;
        }
        let mut attempted = Vec::new();
        let waiting = release(arena, op, budget, waiting, &streams, &mut attempted);
        (
            attempted,
            Self {
                op,
                left,
                streams,
                waiting,
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::Node;

    fn one_span(arena: &mut Store, symbol: u32) -> Span {
        let term = arena.alloc(Node::Sym(symbol));
        let nil = arena.alloc(Node::Nil);
        Span {
            l: term,
            r: term,
            c: nil,
        }
    }

    fn proof(id: usize, grade: usize, value: Span) -> Proof {
        Proof { id, grade, value }
    }

    fn keys(attempts: &[Attempt]) -> Vec<(usize, usize, usize)> {
        let mut keys = attempts
            .iter()
            .map(|x| (x.left_id, x.right_id, x.grade))
            .collect::<Vec<_>>();
        keys.sort_unstable();
        keys
    }

    #[test]
    fn processes_budget_deltas_and_two_fresh_premises() {
        for op in [Join::Compose, Join::Meet] {
            let mut arena = Store::new();
            let value = one_span(&mut arena, 1);
            let frontier = Frontier::new(op);
            let start = arena.ticks();
            let (before, frontier) =
                frontier.advance(&mut arena, 4, &[proof(0, 2, value)], &[proof(0, 3, value)]);
            assert!(before.is_empty());
            assert_eq!(arena.ticks(), start);

            let (at_five, frontier) = frontier.advance(&mut arena, 5, &[], &[]);
            assert_eq!(keys(&at_five), [(0, 0, 5)]);
            assert!(at_five.iter().all(|entry| entry.result.is_some()));

            let (at_six, frontier) = frontier.advance(
                &mut arena,
                6,
                &[proof(1, 1, value)],
                &[proof(2, 6, value), proof(1, 4, value)],
            );
            assert_eq!(keys(&at_six), [(0, 1, 6), (1, 0, 4), (1, 1, 5)]);
            assert!(at_six.iter().all(|entry| entry.result.is_some()));

            let (at_seven, frontier) = frontier.advance(&mut arena, 7, &[], &[]);
            assert_eq!(keys(&at_seven), [(1, 2, 7)]);
            let (at_eight, _) = frontier.advance(&mut arena, 8, &[], &[]);
            assert_eq!(keys(&at_eight), [(0, 2, 8)]);
        }
    }

    #[test]
    fn records_failed_attempts_once_and_does_not_run_a_blocked_match() {
        let mut arena = Store::new();
        let a = one_span(&mut arena, 1);
        let b = one_span(&mut arena, 2);
        let frontier = Frontier::new(Join::Meet);
        let start = arena.ticks();
        let (failed, frontier) =
            frontier.advance(&mut arena, 3, &[proof(0, 1, a)], &[proof(0, 2, b)]);
        assert_eq!(keys(&failed), [(0, 0, 3)]);
        assert!(failed[0].result.is_none());
        assert!(arena.ticks() > start);

        let before_reuse = arena.ticks();
        let (replayed, _) = frontier.advance(&mut arena, 4, &[], &[]);
        assert!(replayed.is_empty());
        assert_eq!(arena.ticks(), before_reuse);
    }

    #[test]
    fn comparisons_keep_overflowing_rows_unmatchable() {
        let mut arena = Store::new();
        let value = one_span(&mut arena, 1);
        let frontier = Frontier::new(Join::Compose);
        let (attempts, frontier) = frontier.advance(
            &mut arena,
            usize::MAX,
            &[proof(0, usize::MAX, value), proof(1, usize::MAX - 1, value)],
            &[proof(0, 1, value)],
        );
        assert_eq!(keys(&attempts), [(1, 0, usize::MAX)]);
        assert!(attempts[0].result.is_some());
        let before_reuse = arena.ticks();
        let (attempts, _) = frontier.advance(&mut arena, usize::MAX, &[], &[]);
        assert!(attempts.is_empty());
        assert_eq!(arena.ticks(), before_reuse);
    }
}
