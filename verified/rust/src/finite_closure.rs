//! Indexed saturation of finite, ground right-linear reachability.

pub type Fact = (usize, usize);

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Completion {
    Complete(Vec<Fact>),
    InvalidVertex,
    InsufficientCapacity,
}

// Two usize coordinates use usize::BITS / 4 bytes. A Vec cannot have
// more than isize::MAX bytes of elements.
pub(crate) const MAX_PAIR_SLOTS: usize = isize::MAX as usize / (usize::BITS as usize / 4);

pub(crate) fn fits_capacity(vertices: usize, pair_capacity: usize) -> bool {
    vertices == 0 || vertices <= pair_capacity / vertices
}

pub(crate) fn valid_facts(facts: &[Fact], vertices: usize) -> bool {
    let mut index = 0;
    while index < facts.len() {
        let (source, target) = facts[index];
        if source >= vertices || target >= vertices {
            return false;
        }
        index += 1;
    }
    true
}

fn empty_rows(vertices: usize) -> Vec<Vec<usize>> {
    let mut rows = Vec::new();
    while rows.len() < vertices {
        rows.push(Vec::new());
    }
    rows
}

pub(crate) fn adjacency(vertices: usize, edges: &[Fact]) -> Vec<Vec<usize>> {
    let mut rows = empty_rows(vertices);
    let mut index = 0;
    while index < edges.len() {
        let (source, target) = edges[index];
        rows[source].push(target);
        index += 1;
    }
    rows
}

pub(crate) fn empty_membership(slots: usize) -> Vec<bool> {
    let mut seen = Vec::new();
    while seen.len() < slots {
        seen.push(false);
    }
    seen
}

pub(crate) fn publish(vertices: usize, fact: Fact, seen: &mut [bool], queue: &mut Vec<Fact>) {
    let slot = fact.0 * vertices + fact.1;
    if !seen[slot] {
        seen[slot] = true;
        queue.push(fact);
    }
}

pub(crate) fn publish_seeds(vertices: usize, seeds: &[Fact], seen: &mut [bool], queue: &mut Vec<Fact>) {
    let mut index = 0;
    while index < seeds.len() {
        publish(vertices, seeds[index], seen, queue);
        index += 1;
    }
}

fn expand(
    vertices: usize,
    source: usize,
    successors: &[usize],
    seen: &mut [bool],
    queue: &mut Vec<Fact>,
) {
    let mut index = 0;
    while index < successors.len() {
        publish(vertices, (source, successors[index]), seen, queue);
        index += 1;
    }
}

pub(crate) fn saturate_rows(
    vertices: usize,
    rows: &[Vec<usize>],
    seeds: &[Fact],
    slots: usize,
) -> Vec<Fact> {
    let mut seen = empty_membership(slots);
    let mut queue = Vec::new();
    publish_seeds(vertices, seeds, &mut seen, &mut queue);
    let mut next = 0;
    while next < queue.len() {
        let (source, target) = queue[next];
        expand(vertices, source, &rows[target], &mut seen, &mut queue);
        next += 1;
    }
    queue
}

/// Compute the least relation containing the seeds and closed under right
/// extension by the edges. Both coordinates must lie in 0..vertices.
///
/// The pair capacity limits the dense membership table to that many slots.
/// Each discovered fact is queued once and expands only the adjacency row
/// of its second coordinate. With amortized vector pushes, work is
/// O(vertices² + seeds.len() + edges.len() + sum of scanned row lengths).
/// Space is O(vertices² + vertices + edges.len()).
pub fn saturate(
    vertices: usize,
    seeds: &[Fact],
    edges: &[Fact],
    pair_capacity: usize,
) -> Completion {
    if !fits_capacity(vertices, pair_capacity) {
        return Completion::InsufficientCapacity;
    }
    let slots = vertices * vertices;
    if slots > MAX_PAIR_SLOTS {
        return Completion::InsufficientCapacity;
    }
    if !valid_facts(seeds, vertices) || !valid_facts(edges, vertices) {
        return Completion::InvalidVertex;
    }
    let rows = adjacency(vertices, edges);
    Completion::Complete(saturate_rows(vertices, &rows, seeds, slots))
}

pub(crate) fn mark_closing_facts(vertices: usize, facts: &[Fact], seen: &mut [bool]) {
    let mut index = 0;
    while index < facts.len() {
        let (x, z) = facts[index];
        seen[x * vertices + z] = true;
        index += 1;
    }
}

fn triangle_candidates(
    vertices: usize,
    x: usize,
    key: usize,
    choices: &[usize],
    closing: &[bool],
    seen: &mut [bool],
    result: &mut Vec<Fact>,
) {
    let mut index = 0;
    while index < choices.len() {
        let z = choices[index];
        if closing[key * vertices + z] {
            publish(vertices, (x, z), seen, result);
        }
        index += 1;
    }
}

fn triangle_rows(
    vertices: usize,
    ab: &[Fact],
    bc_rows: &[Vec<usize>],
    ac_rows: &[Vec<usize>],
    bc_contains: &[bool],
    ac_contains: &[bool],
    slots: usize,
) -> Vec<Fact> {
    let mut seen = empty_membership(slots);
    let mut answers = Vec::new();
    let mut index = 0;
    while index < ab.len() {
        let (x, y) = ab[index];
        let from_y = &bc_rows[y];
        let from_x = &ac_rows[x];
        if from_y.len() <= from_x.len() {
            triangle_candidates(vertices, x, x, from_y, ac_contains, &mut seen, &mut answers);
        } else {
            triangle_candidates(vertices, x, y, from_x, bc_contains, &mut seen, &mut answers);
        }
        index += 1;
    }
    answers
}

/// Project a finite triangle onto its first and last coordinates. All
/// vertices must lie in the indicated finite carrier and the capacity
/// bounds each dense membership table.
pub fn triangle(
    vertices: usize,
    ab: &[Fact],
    bc: &[Fact],
    ac: &[Fact],
    pair_capacity: usize,
) -> Completion {
    if !fits_capacity(vertices, pair_capacity) {
        return Completion::InsufficientCapacity;
    }
    let slots = vertices * vertices;
    if slots > MAX_PAIR_SLOTS {
        return Completion::InsufficientCapacity;
    }
    if !valid_facts(ab, vertices) || !valid_facts(bc, vertices) || !valid_facts(ac, vertices) {
        return Completion::InvalidVertex;
    }

    let bc_rows = adjacency(vertices, bc);
    let ac_rows = adjacency(vertices, ac);
    let mut bc_contains = empty_membership(slots);
    let mut ac_contains = empty_membership(slots);
    mark_closing_facts(vertices, bc, &mut bc_contains);
    mark_closing_facts(vertices, ac, &mut ac_contains);

    Completion::Complete(triangle_rows(
        vertices,
        ab,
        &bc_rows,
        &ac_rows,
        &bc_contains,
        &ac_contains,
        slots,
    ))
}

#[cfg(test)]
mod tests {
    use super::{saturate, triangle, Completion};

    #[test]
    fn triangle_projects_join_keys_and_rejects_open_wedges() {
        let ab = [(0, 1), (0, 2), (0, 1)];
        let bc = [(1, 3), (2, 3), (2, 4)];
        let ac = [(0, 3)];
        assert_eq!(
            triangle(5, &ab, &bc, &ac, 25),
            Completion::Complete(vec![(0, 3)])
        );
        assert_eq!(
            triangle(5, &ab, &bc, &[(0, 0)], 25),
            Completion::Complete(vec![])
        );
        assert_eq!(
            triangle(5, &ab, &bc, &[(0, 5)], 25),
            Completion::InvalidVertex
        );
        assert_eq!(
            triangle(5, &ab, &bc, &ac, 24),
            Completion::InsufficientCapacity
        );
    }

    #[test]
    fn propagates_only_from_the_seeded_component() {
        let edges = [(0, 1), (1, 2), (2, 1), (3, 4), (4, 3)];
        assert_eq!(
            saturate(5, &[(4, 0)], &edges, 25),
            Completion::Complete(vec![(4, 0), (4, 1), (4, 2)])
        );
        assert_eq!(saturate(5, &[], &edges, 25), Completion::Complete(vec![]));
    }

    #[test]
    fn combines_branches_and_deduplicates_convergent_paths() {
        let seeds = [(0, 0), (0, 0), (5, 2)];
        let edges = [(0, 1), (0, 2), (0, 2), (1, 3), (2, 3), (3, 4), (4, 4)];
        let Completion::Complete(mut facts) = saturate(6, &seeds, &edges, 36) else {
            panic!("valid finite closure did not complete");
        };
        facts.sort_unstable();
        assert_eq!(
            facts,
            [
                (0, 0),
                (0, 1),
                (0, 2),
                (0, 3),
                (0, 4),
                (5, 2),
                (5, 3),
                (5, 4)
            ]
        );
    }

    #[test]
    fn distinguishes_invalid_inputs_from_capacity_exhaustion() {
        assert_eq!(saturate(2, &[(0, 2)], &[], 4), Completion::InvalidVertex);
        assert_eq!(saturate(2, &[], &[(2, 0)], 4), Completion::InvalidVertex);
        assert_eq!(saturate(3, &[], &[], 8), Completion::InsufficientCapacity);
        assert_eq!(
            saturate(usize::MAX, &[], &[], usize::MAX),
            Completion::InsufficientCapacity
        );
        let above_pair_limit = 1 << (usize::BITS / 2 - 1);
        assert_eq!(
            saturate(above_pair_limit, &[], &[], usize::MAX),
            Completion::InsufficientCapacity
        );
        assert_eq!(saturate(0, &[], &[], 0), Completion::Complete(vec![]));
        assert_eq!(saturate(0, &[(0, 0)], &[], 0), Completion::InvalidVertex);
    }
}
