//! Maintain finite unary reachability across immutable revisions.

use crate::finite_closure::{adjacency, empty_membership, valid_facts, Fact as Edge};

#[derive(Clone, Copy)]
pub struct Limits {
    pub vertices: usize,
    pub edges: usize,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Error {
    InvalidVertex,
    InsufficientCapacity,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Work {
    pub compare_seed_slots: usize,
    pub compare_old_edges: usize,
    pub compare_current_edges: usize,
    pub identify_old_rows: usize,
    pub identify_current_rows: usize,
    pub repair_incoming_rows: usize,
    pub repair_outgoing_rows: usize,
}

pub struct Report {
    pub affected: Vec<usize>,
    pub retained: Vec<usize>,
    pub rebuilt: Vec<usize>,
    pub work: Work,
}

pub struct Update {
    pub state: Prepared,
    pub report: Report,
}

struct Index {
    seeds: Vec<bool>,
    edges: Vec<Edge>,
    outgoing: Vec<Vec<usize>>,
    incoming: Vec<Vec<usize>>,
}

struct Queue {
    seen: Vec<bool>,
    facts: Vec<usize>,
}

/// Own an immutable indexed revision and its completed closure. Only
/// preparation and successful repair construct this state.
pub struct Prepared {
    index: Index,
    known: Queue,
}

impl Prepared {
    pub fn known(&self) -> &[usize] {
        &self.known.facts
    }
}

// The largest vector element is an adjacency row. Bound both address-space
// calculations and the element counts used by the two snapshots.
const MAX_SLOTS: usize = isize::MAX as usize / (8 * (usize::BITS as usize / 8));

fn valid_seeds(seeds: &[usize], vertices: usize) -> bool {
    let mut index = 0;
    while index < seeds.len() {
        if seeds[index] >= vertices {
            return false;
        }
        index += 1;
    }
    true
}

fn make_index(
    vertices: usize,
    seeds: &[usize],
    edges: &[Edge],
    limits: Limits,
) -> Result<Index, Error> {
    if vertices > limits.vertices
        || vertices > MAX_SLOTS
        || edges.len() > limits.edges
        || edges.len() > MAX_SLOTS
    {
        return Err(Error::InsufficientCapacity);
    }
    if !valid_seeds(seeds, vertices) || !valid_facts(edges, vertices) {
        return Err(Error::InvalidVertex);
    }
    let mut seed_bits = empty_membership(vertices);
    let mut at = 0;
    while at < seeds.len() {
        seed_bits[seeds[at]] = true;
        at += 1;
    }
    let mut reversed = Vec::new();
    let mut copied = Vec::new();
    let mut at = 0;
    while at < edges.len() {
        let (source, target) = edges[at];
        reversed.push((target, source));
        copied.push((source, target));
        at += 1;
    }
    Ok(Index {
        seeds: seed_bits,
        edges: copied,
        outgoing: adjacency(vertices, edges),
        incoming: adjacency(vertices, &reversed),
    })
}

impl Queue {
    fn new(vertices: usize) -> Self {
        Self {
            seen: empty_membership(vertices),
            facts: Vec::new(),
        }
    }

    fn add(&mut self, fact: usize) {
        if !self.seen[fact] {
            self.seen[fact] = true;
            self.facts.push(fact);
        }
    }
}

fn expand(queue: &mut Queue, row: &[usize], allowed: &[bool]) {
    let mut index = 0;
    while index < row.len() {
        let next = row[index];
        if allowed.is_empty() || allowed[next] {
            queue.add(next);
        }
        index += 1;
    }
}

// The pair solver uses the same indexed rows and dense membership. This
// unary specialization keeps one bit per vertex. An empty second index or
// mask disables that additional lookup or restriction, respectively.
fn saturate_indexed(
    mut queue: Queue,
    primary: &[Vec<usize>],
    secondary: &[Vec<usize>],
    allowed: &[bool],
) -> Queue {
    let mut next = 0;
    while next < queue.facts.len() {
        let vertex = queue.facts[next];
        expand(&mut queue, &primary[vertex], allowed);
        if !secondary.is_empty() {
            expand(&mut queue, &secondary[vertex], allowed);
        }
        next += 1;
    }
    queue
}

fn seed_queue(vertices: usize, seeds: &[usize]) -> Queue {
    let mut queue = Queue::new(vertices);
    let mut index = 0;
    while index < seeds.len() {
        queue.add(seeds[index]);
        index += 1;
    }
    queue
}

pub fn prepare(
    vertices: usize,
    seeds: &[usize],
    edges: &[Edge],
    limits: Limits,
) -> Result<Prepared, Error> {
    let index = make_index(vertices, seeds, edges, limits)?;
    let known = saturate_indexed(seed_queue(vertices, seeds), &index.outgoing, &[], &[]);
    Ok(Prepared { index, known })
}

fn contains(row: &[usize], target: usize) -> bool {
    let mut index = 0;
    while index < row.len() {
        if row[index] == target {
            return true;
        }
        index += 1;
    }
    false
}

fn changed_edge_targets(queue: &mut Queue, edges: &[Edge], other: &[Vec<usize>]) {
    let mut index = 0;
    while index < edges.len() {
        let (source, target) = edges[index];
        if !contains(&other[source], target) {
            queue.add(target);
        }
        index += 1;
    }
}

fn changed_roots(old: &Index, current: &Index) -> Queue {
    let mut roots = Queue::new(old.seeds.len());
    let mut vertex = 0;
    while vertex < old.seeds.len() {
        if old.seeds[vertex] != current.seeds[vertex] {
            roots.add(vertex);
        }
        vertex += 1;
    }
    changed_edge_targets(&mut roots, &old.edges, &current.outgoing);
    changed_edge_targets(&mut roots, &current.edges, &old.outgoing);
    roots
}

fn retained_predecessor(row: &[usize], old_known: &[bool], region: &[bool]) -> bool {
    let mut index = 0;
    while index < row.len() {
        let predecessor = row[index];
        if old_known[predecessor] && !region[predecessor] {
            return true;
        }
        index += 1;
    }
    false
}

fn repair_seeds(current: &Index, old_known: &[bool], region: &Queue) -> Queue {
    let mut queue = Queue::new(current.seeds.len());
    let mut index = 0;
    while index < region.facts.len() {
        let vertex = region.facts[index];
        let boundary = retained_predecessor(&current.incoming[vertex], old_known, &region.seen);
        if boundary || current.seeds[vertex] {
            queue.add(vertex);
        }
        index += 1;
    }
    queue
}

fn retain(old: &[usize], region: &[bool], known: &mut Queue) -> Vec<usize> {
    let mut retained = Vec::new();
    let mut index = 0;
    while index < old.len() {
        let vertex = old[index];
        if !region[vertex] {
            known.add(vertex);
            retained.push(vertex);
        }
        index += 1;
    }
    retained
}

fn append_known(known: &mut Queue, rebuilt: &[usize]) {
    let mut index = 0;
    while index < rebuilt.len() {
        known.add(rebuilt[index]);
        index += 1;
    }
}

/// Repair a new snapshot on the same carrier. Row counters exclude the
/// one-time index construction and distinguish root comparison, identification,
/// boundary probing and repair expansion. Root edge counters count membership
/// queries, whose individual row scans stop at the first match.
pub fn repair(
    previous: &Prepared,
    current_seeds: &[usize],
    current_edges: &[Edge],
    limits: Limits,
) -> Result<Update, Error> {
    let old = &previous.index;
    let current = make_index(old.seeds.len(), current_seeds, current_edges, limits)?;
    let roots = changed_roots(old, &current);
    let region = saturate_indexed(roots, &old.outgoing, &current.outgoing, &[]);
    let seeds = repair_seeds(&current, &previous.known.seen, &region);
    let rebuilt = saturate_indexed(seeds, &current.outgoing, &[], &region.seen);
    let mut known = Queue::new(current.seeds.len());
    let retained = retain(&previous.known.facts, &region.seen, &mut known);
    append_known(&mut known, &rebuilt.facts);
    let work = Work {
        compare_seed_slots: current.seeds.len(),
        compare_old_edges: old.edges.len(),
        compare_current_edges: current.edges.len(),
        identify_old_rows: region.facts.len(),
        identify_current_rows: region.facts.len(),
        repair_incoming_rows: region.facts.len(),
        repair_outgoing_rows: rebuilt.facts.len(),
    };
    Ok(Update {
        state: Prepared {
            index: current,
            known,
        },
        report: Report {
            affected: region.facts,
            retained,
            rebuilt: rebuilt.facts,
            work,
        },
    })
}

#[cfg(test)]
mod tests {
    use super::{prepare, repair, Error, Limits};

    const LIMITS: Limits = Limits {
        vertices: 12,
        edges: 16,
    };

    #[test]
    fn deletes_a_recursive_cycle_without_revisiting_unrelated_rows() {
        let edges = [(0, 1), (1, 0), (3, 4), (4, 5), (5, 6)];
        let old = prepare(8, &[0, 3], &edges, LIMITS).unwrap();
        let repaired = repair(&old, &[3], &edges, LIMITS).unwrap();
        assert_eq!(repaired.report.affected, [0, 1]);
        assert_eq!(repaired.report.retained, [3, 4, 5, 6]);
        assert!(repaired.report.rebuilt.is_empty());
        assert_eq!(repaired.state.known(), [3, 4, 5, 6]);
        assert_eq!(repaired.report.work.identify_old_rows, 2);
        assert_eq!(repaired.report.work.identify_current_rows, 2);
        assert_eq!(repaired.report.work.repair_incoming_rows, 2);
        assert_eq!(repaired.report.work.repair_outgoing_rows, 0);
        assert_eq!(old.known(), [0, 3, 1, 4, 5, 6]);
    }

    #[test]
    fn rederives_affected_facts_from_an_alternate_current_boundary() {
        let old = prepare(4, &[0, 2], &[(0, 1), (2, 1), (1, 3)], LIMITS).unwrap();
        let repaired = repair(&old, &[0, 2], &[(2, 1), (1, 3)], LIMITS).unwrap();
        assert_eq!(repaired.report.affected, [1, 3]);
        assert_eq!(repaired.report.retained, [0, 2]);
        assert_eq!(repaired.report.rebuilt, [1, 3]);
        assert_eq!(repaired.report.work.repair_outgoing_rows, 2);
        assert_eq!(repaired.state.known(), [0, 2, 1, 3]);
    }

    #[test]
    fn handles_additions_then_an_equivalent_revision_with_duplicates() {
        let old = prepare(6, &[0], &[(0, 1), (3, 4)], LIMITS).unwrap();
        let edited_edges = [(0, 1), (1, 2), (2, 3), (3, 4)];
        let added = repair(&old, &[0, 3], &edited_edges, LIMITS).unwrap();
        assert_eq!(added.report.affected, [3, 2, 4]);
        assert_eq!(added.report.retained, [0, 1]);
        let mut known = added.state.known().to_vec();
        known.sort_unstable();
        assert_eq!(known, [0, 1, 2, 3, 4]);
        let same = repair(
            &added.state,
            &[0, 3, 0],
            &[(3, 4), (0, 1), (1, 2), (2, 3), (1, 2)],
            LIMITS,
        )
        .unwrap();
        assert_eq!(same.state.known(), added.state.known());
        assert!(same.report.affected.is_empty());
        assert_eq!(same.report.work.identify_old_rows, 0);
        assert_eq!(same.report.work.repair_incoming_rows, 0);
        assert_eq!(same.report.work.repair_outgoing_rows, 0);
    }

    #[test]
    fn rejects_invalid_vertices_and_capacity_without_mutating_the_old_state() {
        assert!(matches!(
            prepare(usize::MAX, &[], &[], LIMITS),
            Err(Error::InsufficientCapacity)
        ));
        assert!(matches!(
            prepare(3, &[3], &[], LIMITS),
            Err(Error::InvalidVertex)
        ));
        let old = prepare(3, &[0], &[(0, 1)], LIMITS).unwrap();
        assert!(matches!(
            repair(&old, &[0], &[(1, 3)], LIMITS),
            Err(Error::InvalidVertex)
        ));
        assert!(matches!(
            repair(
                &old,
                &[0],
                &[(0, 1)],
                Limits {
                    vertices: 3,
                    edges: 0
                }
            ),
            Err(Error::InsufficientCapacity)
        ));
        assert_eq!(old.known(), [0, 1]);
        let empty = prepare(0, &[], &[], LIMITS).unwrap();
        assert!(repair(&empty, &[], &[], LIMITS)
            .unwrap()
            .state
            .known()
            .is_empty());
    }
}
