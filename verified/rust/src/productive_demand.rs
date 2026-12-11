//! Delta propagation for a finite table of definition keys and ground pair IDs.

use crate::finite_closure::{adjacency, empty_membership, valid_facts, MAX_PAIR_SLOTS};

/// Dense definition key and ground pair ID.
pub type Fact = (usize, usize);

pub enum Start {
    Ready(Table),
    InvalidKey,
    CapacityLimit,
}

/// Consumer rows are indexed by the definition that published a pair.
/// Queue entries retain their original definition keys.
pub struct Table {
    consumers: Vec<Vec<usize>>,
    pair_count: usize,
    seen: Vec<bool>,
    queue: Vec<Fact>,
    fact_at: usize,
    consumer_at: usize,
}

pub struct Progress {
    pub table: Table,
    pub edge_visits: usize,
    pub facts_processed: usize,
    pub complete: bool,
}

fn valid_seeds(seeds: &[Fact], definitions: usize, pair_count: usize) -> bool {
    let mut offset = 0;
    while offset < seeds.len() {
        let (key, pair) = seeds[offset];
        if key >= definitions || pair >= pair_count {
            return false;
        }
        offset += 1;
    }
    true
}

fn publish(pair_count: usize, fact: Fact, seen: &mut [bool], queue: &mut Vec<Fact>) {
    let slot = fact.0 * pair_count + fact.1;
    if !seen[slot] {
        seen[slot] = true;
        queue.push(fact);
    }
}

fn initialize(
    pair_count: usize,
    slots: usize,
    consumers: Vec<Vec<usize>>,
    seeds: &[Fact],
) -> Table {
    let mut seen = empty_membership(slots);
    let mut queue = Vec::new();
    let mut offset = 0;
    while offset < seeds.len() {
        publish(pair_count, seeds[offset], &mut seen, &mut queue);
        offset += 1;
    }
    Table {
        consumers,
        pair_count,
        seen,
        queue,
        fact_at: 0,
        consumer_at: 0,
    }
}

impl Table {
    /// The definition cap bounds the reverse rows. The pair cap bounds
    /// the rectangular definition/pair membership table.
    pub fn start(
        definitions: usize,
        pair_count: usize,
        edges: &[Fact],
        seeds: &[Fact],
        definition_cap: usize,
        pair_cap: usize,
    ) -> Start {
        if definitions > definition_cap {
            return Start::CapacityLimit;
        }
        if definitions != 0 && pair_count > pair_cap / definitions {
            return Start::CapacityLimit;
        }
        let slots = definitions * pair_count;
        if slots > MAX_PAIR_SLOTS {
            return Start::CapacityLimit;
        }
        if !valid_facts(edges, definitions) || !valid_seeds(seeds, definitions, pair_count) {
            return Start::InvalidKey;
        }
        let consumers = adjacency(definitions, edges);
        Start::Ready(initialize(pair_count, slots, consumers, seeds))
    }

    /// Settle at most `edge_limit` subscriptions. The two cursors retain an
    /// unfinished consumer row. A visit counts even if the target knew the pair.
    pub fn advance(self, edge_limit: usize) -> Progress {
        let Self {
            consumers,
            pair_count,
            mut seen,
            mut queue,
            mut fact_at,
            mut consumer_at,
        } = self;
        let start_at = fact_at;
        let mut edge_visits = 0;
        while fact_at < queue.len() {
            let (key, pair) = queue[fact_at];
            let row = &consumers[key];
            if consumer_at == row.len() {
                fact_at += 1;
                consumer_at = 0;
            } else if edge_visits == edge_limit {
                break;
            } else {
                let consumer = row[consumer_at];
                publish(pair_count, (consumer, pair), &mut seen, &mut queue);
                consumer_at += 1;
                edge_visits += 1;
            }
        }
        let complete = fact_at == queue.len();
        Progress {
            table: Self {
                consumers,
                pair_count,
                seen,
                queue,
                fact_at,
                consumer_at,
            },
            edge_visits,
            facts_processed: fact_at - start_at,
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
    fn delta_queue_resumes_mid_row_and_completes_a_productive_cycle() {
        let edges = [(0, 1), (1, 0), (2, 0), (2, 1)];
        let seeds = [(1, 0), (2, 0), (2, 1)];
        let Start::Ready(table) = Table::start(3, 2, &edges, &seeds, 3, 6) else {
            panic!("three two-pair tables need six slots");
        };
        let Progress {
            table,
            edge_visits,
            facts_processed,
            complete,
        } = table.advance(2);
        assert_eq!((edge_visits, facts_processed, complete), (2, 1, false));
        let Progress {
            table,
            edge_visits,
            facts_processed,
            complete,
        } = table.advance(6);
        assert_eq!((edge_visits, facts_processed, complete), (6, 5, true));
        let mut reported = table.published().to_vec();
        reported.sort_unstable();
        assert_eq!(reported, [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)]);
    }

    #[test]
    fn reports_bad_keys_separately_from_insufficient_capacity() {
        assert!(matches!(
            Table::start(1, 1, &[(0, 1)], &[], 1, 1),
            Start::InvalidKey
        ));
        assert!(matches!(
            Table::start(3, 2, &[], &[], 3, 5),
            Start::CapacityLimit
        ));
        assert!(matches!(
            Table::start(1, 1, &[], &[(0, 1)], 1, 1),
            Start::InvalidKey
        ));
    }
}
