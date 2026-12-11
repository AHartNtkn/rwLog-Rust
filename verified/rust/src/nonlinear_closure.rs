//! Semi-naive saturation of a finite binary recursive relation.

use crate::{
    eval::Expr,
    finite_closure::{
        empty_membership, fits_capacity, publish, publish_seeds, valid_facts, Completion, Fact,
        MAX_PAIR_SLOTS,
    },
    finite_plan::{make_answers, read_facts, PlanResult},
    store::{Node, Store, Tbl},
};

fn attempt(vertices: usize, left: Fact, right: Fact, seen: &mut [bool], queue: &mut Vec<Fact>) {
    if left.1 == right.0 {
        publish(vertices, (left.0, right.1), seen, queue);
    }
}

fn activate(vertices: usize, pivot: Fact, end: usize, seen: &mut [bool], queue: &mut Vec<Fact>) {
    attempt(vertices, pivot, pivot, seen, queue);
    let mut earlier = 0;
    while earlier < end {
        let other = queue[earlier];
        attempt(vertices, other, pivot, seen, queue);
        attempt(vertices, pivot, other, seen, queue);
        earlier += 1;
    }
}

fn saturate_queue(vertices: usize, seeds: &[Fact], slots: usize) -> Vec<Fact> {
    let mut seen = empty_membership(slots);
    let mut queue = Vec::new();
    publish_seeds(vertices, seeds, &mut seen, &mut queue);
    let mut next = 0;
    while next < queue.len() {
        let pivot = queue[next];
        activate(vertices, pivot, next, &mut seen, &mut queue);
        next += 1;
    }
    queue
}

/// Complete the least relation that contains the seeds and is transitive.
/// The later insertion index owns each ordered pair of operands.
pub fn saturate(vertices: usize, seeds: &[Fact], pair_capacity: usize) -> Completion {
    if !fits_capacity(vertices, pair_capacity) {
        return Completion::InsufficientCapacity;
    }
    let slots = vertices * vertices;
    if slots > MAX_PAIR_SLOTS {
        return Completion::InsufficientCapacity;
    }
    if !valid_facts(seeds, vertices) {
        return Completion::InvalidVertex;
    }
    Completion::Complete(saturate_queue(vertices, seeds, slots))
}

/// Recognize r = seed ∪ (r ; r) with an unconstrained ground seed union.
pub fn try_close(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    pair_capacity: usize,
) -> PlanResult {
    let Expr::Call(name) = query else {
        return PlanResult::Unsupported;
    };
    if *name >= definitions.len() {
        return PlanResult::Unsupported;
    }
    let Expr::Or(seed, step) = &definitions[*name] else {
        return PlanResult::Unsupported;
    };
    let Expr::Seq(left, right) = &**step else {
        return PlanResult::Unsupported;
    };
    let Expr::Call(left_name) = &**left else {
        return PlanResult::Unsupported;
    };
    let Expr::Call(right_name) = &**right else {
        return PlanResult::Unsupported;
    };
    if left_name != name || right_name != name {
        return PlanResult::Unsupported;
    }

    arena.clear(Tbl::A);
    let mut vertices = Vec::new();
    let mut seeds = Vec::new();
    if !read_facts(arena, &mut vertices, &mut seeds, seed) {
        return PlanResult::Unsupported;
    }
    match saturate(vertices.len(), &seeds, pair_capacity) {
        Completion::Complete(facts) => {
            let nil = arena.alloc(Node::Nil);
            PlanResult::Complete(make_answers(&facts, &vertices, nil))
        }
        Completion::InvalidVertex => PlanResult::Unsupported,
        Completion::InsufficientCapacity => PlanResult::CapacityLimit,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn joins_the_two_initial_deltas() {
        assert_eq!(
            saturate(3, &[(0, 1), (1, 2), (0, 1)], 9),
            Completion::Complete(vec![(0, 1), (1, 2), (0, 2)]),
        );
    }

    #[test]
    fn cycles_generate_diagonal_from_both_operand_orders() {
        let Completion::Complete(mut facts) = saturate(2, &[(0, 1), (1, 0)], 4) else {
            panic!("cycle should complete");
        };
        facts.sort_unstable();
        assert_eq!(facts, vec![(0, 0), (0, 1), (1, 0), (1, 1)]);
    }

    #[test]
    fn recognizes_both_calls_and_returns_ground_source_pairs() {
        use crate::{eval::Answers, span::Span};

        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(0));
        let b = arena.alloc(Node::Sym(1));
        let c = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let span = |l, r| Expr::Span(Span { l, r, c: nil });
        let definition = |right| {
            Expr::Or(
                Box::new(Expr::Or(Box::new(span(a, b)), Box::new(span(b, c)))),
                Box::new(Expr::Seq(
                    Box::new(Expr::Call(0)),
                    Box::new(Expr::Call(right)),
                )),
            )
        };
        let query = Expr::Call(0);
        assert!(matches!(
            try_close(&mut arena, &[definition(1)], &query, 9),
            PlanResult::Unsupported
        ));
        assert!(matches!(
            try_close(&mut arena, &[definition(0)], &query, 8),
            PlanResult::CapacityLimit
        ));
        let PlanResult::Complete(mut answers) = try_close(&mut arena, &[definition(0)], &query, 9)
        else {
            panic!("two calls to the same finite relation should close");
        };
        for (left, right) in [(a, b), (b, c), (a, c)] {
            let Answers::Cons(answer, tail) = answers else {
                panic!("source pair missing");
            };
            assert!(arena.same(left, answer.l) && arena.same(right, answer.r));
            answers = *tail;
        }
        assert!(matches!(answers, Answers::Nil));
    }

    #[test]
    fn capacity_and_invalid_vertices_are_distinct() {
        assert_eq!(saturate(3, &[(1, 3)], 8), Completion::InsufficientCapacity);
        assert_eq!(saturate(3, &[(1, 3)], 9), Completion::InvalidVertex);
        assert_eq!(saturate(0, &[], 0), Completion::Complete(vec![]));
    }
}
