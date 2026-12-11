//! Bounded nonlinear saturation with a fixed ground conjunction.

use crate::finite_closure::{
    empty_membership, fits_capacity, publish, publish_seeds, valid_facts, Fact, MAX_PAIR_SLOTS,
};

pub mod sparse;

pub enum Start {
    Ready(Table),
    InvalidVertex,
    CapacityLimit,
}

/// Each pivot owns its self join and both operand orders with earlier rows.
pub struct Table {
    vertices: usize,
    guard: Vec<bool>,
    seen: Vec<bool>,
    queue: Vec<Fact>,
    pivot: usize,
    partner: usize,
}

pub struct Progress {
    pub table: Table,
    pub cells: usize,
    pub complete: bool,
}

fn attempt(
    vertices: usize,
    guard: &[bool],
    left: Fact,
    right: Fact,
    seen: &mut [bool],
    queue: &mut Vec<Fact>,
) {
    if left.1 == right.0 {
        let candidate = (left.0, right.1);
        let slot = candidate.0 * vertices + candidate.1;
        if guard[slot] {
            publish(vertices, candidate, seen, queue);
        }
    }
}

fn initialize(vertices: usize, slots: usize, seeds: &[Fact], guards: &[Fact]) -> Table {
    let mut guard = empty_membership(slots);
    let mut guard_rows = Vec::new();
    publish_seeds(vertices, guards, &mut guard, &mut guard_rows);
    let mut seen = empty_membership(slots);
    let mut queue = Vec::with_capacity(slots);
    publish_seeds(vertices, seeds, &mut seen, &mut queue);
    Table {
        vertices,
        guard,
        seen,
        queue,
        pivot: 0,
        partner: 0,
    }
}

impl Table {
    pub fn start(vertices: usize, seeds: &[Fact], guards: &[Fact], pair_capacity: usize) -> Start {
        if !fits_capacity(vertices, pair_capacity) {
            return Start::CapacityLimit;
        }
        let slots = vertices * vertices;
        if slots > MAX_PAIR_SLOTS {
            return Start::CapacityLimit;
        }
        if !valid_facts(seeds, vertices) || !valid_facts(guards, vertices) {
            return Start::InvalidVertex;
        }
        Start::Ready(initialize(vertices, slots, seeds, guards))
    }

    fn process_cell(mut self) -> Self {
        let pivot = self.queue[self.pivot];
        let partner = self.queue[self.partner];
        attempt(
            self.vertices,
            &self.guard,
            pivot,
            partner,
            &mut self.seen,
            &mut self.queue,
        );
        if self.pivot == self.partner {
            self.pivot += 1;
            self.partner = 0;
        } else {
            attempt(
                self.vertices,
                &self.guard,
                partner,
                pivot,
                &mut self.seen,
                &mut self.queue,
            );
            self.partner += 1;
        }
        self
    }

    /// Spend one credit on one pivot/partner cell. It checks at most two
    /// ordered candidates, even when both fail their middle or guard tests.
    pub fn advance(mut self, limit: usize) -> Progress {
        let mut cells = 0;
        while cells < limit && self.pivot < self.queue.len() {
            self = self.process_cell();
            cells += 1;
        }
        let complete = self.pivot == self.queue.len();
        Progress {
            table: self,
            cells,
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
    fn one_cell_steps_propagate_recursive_joins_through_the_guard() {
        let seeds = [(0, 1), (1, 2), (2, 3), (3, 4)];
        let guards = [(0, 2), (0, 3), (1, 4)];
        let Start::Ready(mut table) = Table::start(5, &seeds, &guards, 25) else {
            panic!("the fixture fits the carrier");
        };
        let mut count = 0;
        loop {
            let progress = table.advance(1);
            table = progress.table;
            count += progress.cells;
            if progress.complete {
                break;
            }
            assert_eq!(progress.cells, 1);
        }
        let mut facts = table.published().to_vec();
        facts.sort_unstable();
        assert_eq!(facts, [(0, 1), (0, 2), (0, 3), (1, 2), (2, 3), (3, 4)]);
        assert_eq!(count, 21);
    }

    #[test]
    fn a_guard_filters_joins_and_preserves_seed_rows() {
        assert!(matches!(
            Table::start(2, &[(0, 1)], &[(2, 0)], 4),
            Start::InvalidVertex
        ));
        assert!(matches!(
            Table::start(2, &[(0, 1)], &[], 3),
            Start::CapacityLimit
        ));
        let Start::Ready(table) = Table::start(1, &[(0, 0), (0, 0)], &[], 1) else {
            panic!("the singleton fits");
        };
        let paused = table.advance(0);
        assert!(!paused.complete);
        let done = paused.table.advance(1);
        assert!(done.complete);
        assert_eq!(done.table.published(), [(0, 0)]);
        assert_eq!(done.cells, 1);
    }
}
