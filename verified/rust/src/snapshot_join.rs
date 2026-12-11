//! Protected finite-prefix equijoins over immutable producer fact IDs.

use crate::producer_streams::{FactId, ProducerId, Store, StreamError, MAX_SLOTS};

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Prefix {
    pub producer: ProducerId,
    pub limit: usize,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Candidate {
    pub left: FactId,
    pub right: FactId,
}

pub enum Start {
    Ready(SnapshotJoin),
    InvalidProducer(Store),
    CapacityLimit(Store),
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Step {
    IndexRight,
    ReadLeft,
    Match(Candidate),
    CompleteSnapshot,
    KeyLimit,
    MissingPremise,
}

#[derive(Clone, Copy)]
struct Active {
    left: FactId,
    key: usize,
    remaining: usize,
}

pub struct SnapshotJoin {
    store: Store,
    left: Prefix,
    right: Prefix,
    buckets: Vec<Vec<FactId>>,
    left_pos: usize,
    right_pos: usize,
    active: Option<Active>,
}

fn capture(request: Prefix, frontier: usize) -> Prefix {
    let limit = if request.limit < frontier {
        request.limit
    } else {
        frontier
    };
    Prefix {
        producer: request.producer,
        limit,
    }
}

fn empty_buckets(key_capacity: usize) -> Vec<Vec<FactId>> {
    let mut buckets = Vec::new();
    while buckets.len() < key_capacity {
        buckets.push(Vec::new());
    }
    buckets
}

impl SnapshotJoin {
    /// Capture the requested prefixes up to their current frontiers. A
    /// rejected request returns the original store to its caller.
    pub fn start(store: Store, left: Prefix, right: Prefix, key_capacity: usize) -> Start {
        if key_capacity > MAX_SLOTS {
            return Start::CapacityLimit(store);
        }
        let left_frontier = match store.snapshot_len(left.producer) {
            Some(length) => length,
            None => return Start::InvalidProducer(store),
        };
        let right_frontier = match store.snapshot_len(right.producer) {
            Some(length) => length,
            None => return Start::InvalidProducer(store),
        };
        Start::Ready(Self {
            store,
            left: capture(left, left_frontier),
            right: capture(right, right_frontier),
            buckets: empty_buckets(key_capacity),
            left_pos: 0,
            right_pos: 0,
            active: None,
        })
    }

    pub fn prefixes(&self) -> (Prefix, Prefix) {
        (self.left, self.right)
    }

    /// Service one index insertion, left row lookup, or indexed candidate.
    /// A key outside the right index capacity suspends at its exact cursor.
    pub fn tick(&mut self) -> Step {
        if self.right_pos < self.right.limit {
            let entry = match self
                .store
                .snapshot_entry(self.right.producer, self.right_pos)
            {
                Some(entry) => entry,
                None => return Step::MissingPremise,
            };
            let key = entry.payload as usize;
            if key >= self.buckets.len() {
                return Step::KeyLimit;
            }
            self.buckets[key].push(entry.id);
            self.right_pos += 1;
            return Step::IndexRight;
        }

        if let Some(active) = self.active {
            let remaining = active.remaining - 1;
            let candidate = Candidate {
                left: active.left,
                right: self.buckets[active.key][remaining],
            };
            self.active = if remaining == 0 {
                None
            } else {
                Some(Active {
                    remaining,
                    ..active
                })
            };
            return Step::Match(candidate);
        }

        if self.left_pos < self.left.limit {
            let entry = match self.store.snapshot_entry(self.left.producer, self.left_pos) {
                Some(entry) => entry,
                None => return Step::MissingPremise,
            };
            let key = entry.payload as usize;
            if key < self.buckets.len() {
                let remaining = self.buckets[key].len();
                if remaining != 0 {
                    self.active = Some(Active {
                        left: entry.id,
                        key,
                        remaining,
                    });
                }
            }
            self.left_pos += 1;
            return Step::ReadLeft;
        }

        Step::CompleteSnapshot
    }

    pub fn publish(&mut self, producer: ProducerId, id: FactId) -> Result<(), StreamError> {
        self.store.publish(producer, id)
    }

    pub fn reclaim(&mut self, producer: ProducerId, count: usize) -> Result<(), StreamError> {
        self.store.reclaim(producer, count)
    }

    pub fn into_store(self) -> Store {
        self.store
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prefix(producer: usize, limit: usize) -> Prefix {
        Prefix { producer, limit }
    }

    fn start(store: Store, left: Prefix, right: Prefix, capacity: usize) -> SnapshotJoin {
        match SnapshotJoin::start(store, left, right, capacity) {
            Start::Ready(join) => join,
            _ => panic!("snapshot should start"),
        }
    }

    #[test]
    fn resumes_across_reclaim_and_publication() {
        let mut store = Store::new(vec![1, 1, 3, 1], 2, 8, 0).unwrap();
        store.publish(0, 0).unwrap();
        store.publish(1, 1).unwrap();
        let mut join = start(store, prefix(0, 10), prefix(1, 10), 4);
        assert_eq!(join.prefixes(), (prefix(0, 1), prefix(1, 1)));
        assert_eq!(join.tick(), Step::IndexRight);

        join.reclaim(0, 1).unwrap();
        join.reclaim(1, 1).unwrap();
        join.publish(0, 2).unwrap();
        join.publish(1, 3).unwrap();
        assert_eq!(join.tick(), Step::ReadLeft);
        assert_eq!(join.tick(), Step::Match(Candidate { left: 0, right: 1 }));
        assert_eq!(join.tick(), Step::CompleteSnapshot);

        let mut full = start(join.into_store(), prefix(0, 8), prefix(1, 8), 4);
        assert_eq!(full.tick(), Step::IndexRight);
        assert_eq!(full.tick(), Step::IndexRight);
        assert_eq!(full.tick(), Step::ReadLeft);
        assert_eq!(full.tick(), Step::Match(Candidate { left: 0, right: 3 }));
        assert_eq!(full.tick(), Step::Match(Candidate { left: 0, right: 1 }));
        assert_eq!(full.tick(), Step::ReadLeft);
        assert_eq!(full.tick(), Step::CompleteSnapshot);
    }

    #[test]
    fn empty_snapshot_does_not_cover_future_matching_inputs() {
        let mut store = Store::new(vec![1, 2, 1], 2, 8, 0).unwrap();
        store.publish(0, 0).unwrap();
        store.publish(1, 1).unwrap();
        let mut join = start(store, prefix(0, 1), prefix(1, 1), 3);
        join.publish(1, 2).unwrap();
        assert_eq!(join.tick(), Step::IndexRight);
        assert_eq!(join.tick(), Step::ReadLeft);
        assert_eq!(join.tick(), Step::CompleteSnapshot);

        let mut full = start(join.into_store(), prefix(0, 8), prefix(1, 8), 3);
        assert_eq!(full.tick(), Step::IndexRight);
        assert_eq!(full.tick(), Step::IndexRight);
        assert_eq!(full.tick(), Step::ReadLeft);
        assert_eq!(full.tick(), Step::Match(Candidate { left: 0, right: 2 }));
        assert_eq!(full.tick(), Step::CompleteSnapshot);
    }

    #[test]
    fn fact_ids_can_repeat_and_capacity_suspends() {
        let mut store = Store::new(vec![1, 1, 4], 2, 8, 0).unwrap();
        store.publish(0, 0).unwrap();
        store.publish(1, 1).unwrap();
        store.publish(1, 1).unwrap();
        let mut join = start(store, prefix(0, 8), prefix(1, 8), 2);
        assert_eq!(join.tick(), Step::IndexRight);
        assert_eq!(join.tick(), Step::IndexRight);
        assert_eq!(join.tick(), Step::ReadLeft);
        assert_eq!(join.tick(), Step::Match(Candidate { left: 0, right: 1 }));
        assert_eq!(join.tick(), Step::Match(Candidate { left: 0, right: 1 }));
        assert_eq!(join.tick(), Step::CompleteSnapshot);

        let mut store = join.into_store();
        store.publish(1, 2).unwrap();
        let mut limited = start(store, prefix(0, 8), prefix(1, 8), 2);
        assert_eq!(limited.tick(), Step::IndexRight);
        assert_eq!(limited.tick(), Step::IndexRight);
        assert_eq!(limited.tick(), Step::KeyLimit);
        assert_eq!(limited.tick(), Step::KeyLimit);
    }

    #[test]
    fn rejected_start_returns_the_store() {
        let store = Store::new(vec![1], 2, 8, 0).unwrap();
        let store = match SnapshotJoin::start(store, prefix(7, 1), prefix(1, 1), 2) {
            Start::InvalidProducer(store) => store,
            _ => panic!("expected producer validation"),
        };
        match SnapshotJoin::start(store, prefix(0, 1), prefix(1, 1), MAX_SLOTS + 1) {
            Start::CapacityLimit(_) => {}
            _ => panic!("expected key capacity validation"),
        }
    }
}
