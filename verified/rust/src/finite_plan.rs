//! Recognize and evaluate finite plans over ground spans.

use crate::{
    eval::{Answers, Expr},
    finite_closure::{saturate, triangle, Completion, Fact},
    span::Span,
    store::{Node, Store, Tbl, TermId},
};

pub enum PlanResult {
    Complete(Answers),
    Unsupported,
    CapacityLimit,
}

pub(crate) fn ground(arena: &mut Store, term: TermId) -> bool {
    if let Some(known) = arena.get_flag(Tbl::A, term) {
        return known;
    }
    let answer = match arena.read(term) {
        Node::Sym(_) => true,
        Node::App(function, argument) => ground(arena, function) && ground(arena, argument),
        Node::V0 | Node::VL(_) | Node::VR(_) | Node::Nil => false,
    };
    arena.set_flag(Tbl::A, term, answer);
    answer
}

fn vertex(arena: &mut Store, vertices: &mut Vec<TermId>, term: TermId) -> usize {
    let mut index = 0;
    while index < vertices.len() {
        if arena.same(vertices[index], term) {
            return index;
        }
        index += 1;
    }
    vertices.push(term);
    index
}

pub(crate) fn read_facts(
    arena: &mut Store,
    vertices: &mut Vec<TermId>,
    facts: &mut Vec<Fact>,
    expression: &Expr,
) -> bool {
    match expression {
        Expr::Zero => true,
        Expr::Or(left, right) => {
            read_facts(arena, vertices, facts, left) && read_facts(arena, vertices, facts, right)
        }
        Expr::Span(span) => {
            if !matches!(arena.read(span.c), Node::Nil)
                || !ground(arena, span.l)
                || !ground(arena, span.r)
            {
                return false;
            }
            let left = vertex(arena, vertices, span.l);
            let right = vertex(arena, vertices, span.r);
            facts.push((left, right));
            true
        }
        Expr::Seq(_, _) | Expr::And(_, _) | Expr::Conv(_) | Expr::Call(_) => false,
    }
}

pub(crate) fn make_answers(facts: &[Fact], vertices: &[TermId], nil: TermId) -> Answers {
    let mut index = facts.len();
    let mut answers = Answers::Nil;
    while index != 0 {
        index -= 1;
        let (left, right) = facts[index];
        let span = Span {
            l: vertices[left],
            r: vertices[right],
            c: nil,
        };
        answers = Answers::Cons(span, Box::new(answers));
    }
    answers
}

/// Recognize `r = seed ∪ (r ; edge)` for the requested name. Finite seed
/// and edge syntax consists of zero, unions, and unconstrained ground spans.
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
    let Expr::Seq(recur, edge) = &**step else {
        return PlanResult::Unsupported;
    };
    let Expr::Call(recursive_name) = &**recur else {
        return PlanResult::Unsupported;
    };
    if name != recursive_name {
        return PlanResult::Unsupported;
    }

    arena.clear(Tbl::A);
    let mut vertices = Vec::new();
    let mut seeds = Vec::new();
    let mut edges = Vec::new();
    if !read_facts(arena, &mut vertices, &mut seeds, seed)
        || !read_facts(arena, &mut vertices, &mut edges, edge)
    {
        return PlanResult::Unsupported;
    }
    match saturate(vertices.len(), &seeds, &edges, pair_capacity) {
        Completion::Complete(facts) => {
            let nil = arena.alloc(Node::Nil);
            PlanResult::Complete(make_answers(&facts, &vertices, nil))
        }
        Completion::InvalidVertex => PlanResult::Unsupported,
        Completion::InsufficientCapacity => PlanResult::CapacityLimit,
    }
}

fn run_triangle(
    arena: &mut Store,
    left: &Expr,
    middle: &Expr,
    right: &Expr,
    pair_capacity: usize,
) -> PlanResult {
    arena.clear(Tbl::A);
    let mut vertices = Vec::new();
    let mut ab = Vec::new();
    let mut bc = Vec::new();
    let mut ac = Vec::new();
    if !read_facts(arena, &mut vertices, &mut ab, left)
        || !read_facts(arena, &mut vertices, &mut bc, middle)
        || !read_facts(arena, &mut vertices, &mut ac, right)
    {
        return PlanResult::Unsupported;
    }
    match triangle(vertices.len(), &ab, &bc, &ac, pair_capacity) {
        Completion::Complete(facts) => {
            let nil = arena.alloc(Node::Nil);
            PlanResult::Complete(make_answers(&facts, &vertices, nil))
        }
        Completion::InvalidVertex => PlanResult::Unsupported,
        Completion::InsufficientCapacity => PlanResult::CapacityLimit,
    }
}

/// Recognize `(AB ; BC) ∩ AC` over explicit finite ground relations.
pub fn try_triangle(arena: &mut Store, query: &Expr, pair_capacity: usize) -> PlanResult {
    let Expr::And(sequence, right) = query else {
        return PlanResult::Unsupported;
    };
    let Expr::Seq(left, middle) = &**sequence else {
        return PlanResult::Unsupported;
    };
    run_triangle(arena, left, middle, right, pair_capacity)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn span(l: TermId, r: TermId, c: TermId) -> Expr {
        Expr::Span(Span { l, r, c })
    }

    fn recursion(seed: Expr, edge: Expr) -> [Expr; 1] {
        [Expr::Or(
            Box::new(seed),
            Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(edge))),
        )]
    }

    #[test]
    fn renders_a_closed_triangle_and_keeps_capacity_distinct() {
        let mut arena = Store::new();
        let x = arena.alloc(Node::Sym(0));
        let y = arena.alloc(Node::Sym(1));
        let z = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let triangle_query = Expr::And(
            Box::new(Expr::Seq(
                Box::new(span(x, y, nil)),
                Box::new(span(y, z, nil)),
            )),
            Box::new(span(x, z, nil)),
        );
        assert!(matches!(
            try_triangle(&mut arena, &triangle_query, 8),
            PlanResult::CapacityLimit
        ));
        let PlanResult::Complete(Answers::Cons(answer, tail)) =
            try_triangle(&mut arena, &triangle_query, 9)
        else {
            panic!("the three ground facts have one projected pair");
        };
        assert!(arena.same(x, answer.l) && arena.same(z, answer.r));
        assert!(matches!(*tail, Answers::Nil));
        assert!(matches!(
            try_triangle(&mut arena, &Expr::Call(0), 9),
            PlanResult::Unsupported
        ));
    }

    #[test]
    fn closes_seeded_cycle_over_ground_applications() {
        let mut arena = Store::new();
        let symbol = arena.alloc(Node::Sym(0));
        let child = arena.alloc(Node::App(symbol, symbol));
        let unreachable = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let edges = Expr::Or(
            Box::new(span(symbol, child, nil)),
            Box::new(Expr::Or(
                Box::new(span(child, symbol, nil)),
                Box::new(span(unreachable, unreachable, nil)),
            )),
        );
        let defs = recursion(span(symbol, symbol, nil), edges);
        let PlanResult::CapacityLimit = try_close(&mut arena, &defs, &Expr::Call(0), 8) else {
            panic!("three vertices need nine slots");
        };
        let PlanResult::Complete(Answers::Cons(first, second)) =
            try_close(&mut arena, &defs, &Expr::Call(0), 9)
        else {
            panic!("the certified finite closure should finish");
        };
        let Answers::Cons(second, end) = *second else {
            panic!("the child is reachable")
        };
        assert!(arena.same(first.l, symbol) && arena.same(first.r, symbol));
        assert!(arena.same(second.l, symbol) && arena.same(second.r, child));
        assert!(matches!(*end, Answers::Nil));
    }

    #[test]
    fn declines_symbolic_constrained_and_non_recursive_shapes() {
        let mut arena = Store::new();
        let name = arena.alloc(Node::Sym(0));
        let nil = arena.alloc(Node::Nil);
        let variable = arena.root();
        let term = arena.alloc(Node::App(name, variable));
        let symbolic = recursion(span(term, name, nil), Expr::Zero);
        assert!(matches!(
            try_close(&mut arena, &symbolic, &Expr::Call(0), 10),
            PlanResult::Unsupported
        ));
        let constraint = arena.alloc(Node::App(name, name));
        let store = arena.alloc(Node::App(constraint, nil));
        let constrained = recursion(span(name, name, store), Expr::Zero);
        assert!(matches!(
            try_close(&mut arena, &constrained, &Expr::Call(0), 10),
            PlanResult::Unsupported
        ));
        assert!(matches!(
            try_close(&mut arena, &constrained, &Expr::Zero, 10),
            PlanResult::Unsupported
        ));
    }
}
