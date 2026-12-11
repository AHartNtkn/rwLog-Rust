//! Endpoint-indexed partners for bounded guarded composition.

use super::{attempt, Fact, Start as DenseStart, Table as DenseTable};

pub enum Start {
    Ready(Table),
    InvalidVertex,
    CapacityLimit,
}

/// The endpoint rows keep insertion indices of completed pivots.
/// Each row is ordered by original insertion index.
pub struct Table {
    vertices: usize,
    guard: Vec<bool>,
    seen: Vec<bool>,
    queue: Vec<Fact>,
    by_start: Vec<Vec<usize>>,
    by_end: Vec<Vec<usize>>,
    pivot: usize,
    reverse: bool,
    offset: usize,
}

pub struct Progress {
    pub table: Table,
    pub actions: usize,
    pub candidates: usize,
    pub complete: bool,
}

fn empty_rows(vertices: usize) -> Vec<Vec<usize>> {
    let mut rows = Vec::with_capacity(vertices);
    while rows.len() < vertices {
        rows.push(Vec::with_capacity(vertices));
    }
    rows
}

fn insert_index(rows: &mut Vec<Vec<usize>>, key: usize, index: usize) {
    rows[key].push(index);
}

impl Table {
    pub fn start(vertices: usize, seeds: &[Fact], guards: &[Fact], pair_capacity: usize) -> Start {
        match DenseTable::start(vertices, seeds, guards, pair_capacity) {
            DenseStart::Ready(dense) => Start::Ready(Table {
                vertices,
                guard: dense.guard,
                seen: dense.seen,
                queue: dense.queue,
                by_start: empty_rows(vertices),
                by_end: empty_rows(vertices),
                pivot: 0,
                reverse: false,
                offset: 0,
            }),
            DenseStart::InvalidVertex => Start::InvalidVertex,
            DenseStart::CapacityLimit => Start::CapacityLimit,
        }
    }

    fn process(mut self) -> (Self, bool) {
        let pivot = self.queue[self.pivot];
        if !self.reverse {
            let row = &self.by_start[pivot.1];
            if self.offset == row.len() {
                self.reverse = true;
                self.offset = 0;
                return (self, false);
            }
            let partner = self.queue[row[self.offset]];
            attempt(
                self.vertices,
                &self.guard,
                pivot,
                partner,
                &mut self.seen,
                &mut self.queue,
            );
            self.offset += 1;
            return (self, true);
        }
        let row = &self.by_end[pivot.0];
        if self.offset != row.len() {
            let partner = self.queue[row[self.offset]];
            attempt(
                self.vertices,
                &self.guard,
                partner,
                pivot,
                &mut self.seen,
                &mut self.queue,
            );
            self.offset += 1;
            return (self, true);
        }
        let self_join = pivot.0 == pivot.1;
        if self_join {
            attempt(
                self.vertices,
                &self.guard,
                pivot,
                pivot,
                &mut self.seen,
                &mut self.queue,
            );
        }
        insert_index(&mut self.by_start, pivot.0, self.pivot);
        insert_index(&mut self.by_end, pivot.1, self.pivot);
        self.pivot += 1;
        self.reverse = false;
        self.offset = 0;
        (self, self_join)
    }

    /// Charge each returned partner, orientation switch, and pivot commit.
    /// A commit includes the self join when the pivot's endpoints match.
    pub fn advance(mut self, limit: usize) -> Progress {
        let mut actions = 0;
        let mut candidates = 0;
        while actions < limit && self.pivot < self.queue.len() {
            let (next, attempted) = self.process();
            self = next;
            if attempted {
                candidates += 1;
            }
            actions += 1;
        }
        let complete = self.pivot == self.queue.len();
        Progress {
            table: self,
            actions,
            candidates,
            complete,
        }
    }

    pub fn published(&self) -> &[Fact] {
        &self.queue
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resumes_both_partner_orders_and_charges_the_returned_rows() {
        let seeds = [(1, 2), (0, 1), (2, 3), (3, 4)];
        let guards = [(0, 2), (0, 3), (1, 4)];
        let Start::Ready(mut table) = Table::start(5, &seeds, &guards, 25) else {
            panic!("the fixture fits the carrier");
        };
        let mut actions = 0;
        let mut candidates = 0;
        loop {
            let progress = table.advance(1);
            table = progress.table;
            actions += progress.actions;
            candidates += progress.candidates;
            if progress.complete {
                break;
            }
            assert_eq!(progress.actions, 1);
        }
        let mut facts = table.published().to_vec();
        facts.sort_unstable();
        assert_eq!(facts, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 4)]);
        assert_eq!((actions, candidates), (17, 5));
    }

    #[test]
    fn compatible_diagonal_is_owned_once() {
        let Start::Ready(table) = Table::start(2, &[(0, 0), (0, 1)], &[], 4) else {
            panic!("the fixture fits the carrier");
        };
        let first = table.advance(2);
        assert!(!first.complete);
        assert_eq!((first.actions, first.candidates), (2, 1));
        let second = first.table.advance(1);
        assert!(!second.complete);
        assert_eq!((second.actions, second.candidates), (1, 0));
        let last = second.table.advance(2);
        assert!(last.complete);
        assert_eq!((last.actions, last.candidates), (2, 1));
    }

    #[test]
    fn disjoint_edges_only_switch_and_commit() {
        for n in [0, 1, 8, 32] {
            let seeds: Vec<_> = (0..n).map(|i| (2 * i, 2 * i + 1)).collect();
            let vertices = 2 * n;
            let Start::Ready(table) = Table::start(vertices, &seeds, &[], vertices * vertices)
            else {
                panic!("the fixture fits the carrier");
            };
            let progress = table.advance(2 * n);
            assert!(progress.complete);
            assert_eq!((progress.actions, progress.candidates), (2 * n, 0));
            assert_eq!(progress.table.published(), seeds);
        }
    }
}
