//! Source compilation for finite ground composition chains.

pub mod session;

use crate::{
    eval::Expr,
    finite_closure::Fact,
    finite_plan::{make_answers, read_facts, PlanResult},
    producer_streams::MAX_SLOTS,
    separator_path::{Path, Projection, Stage, StageCheck, Start, Tick},
    store::{Node, Store, Tbl, TermId},
};

pub struct Limits {
    pub factors: usize,
    pub facts_per_factor: usize,
    pub cells: usize,
}

enum Read {
    Ready,
    Unsupported,
    CapacityLimit,
}

fn read_leaf(
    arena: &mut Store,
    vertices: &mut Vec<TermId>,
    parts: &mut Vec<Vec<Fact>>,
    query: &Expr,
    limits: &Limits,
) -> Read {
    if parts.len() >= limits.factors {
        return Read::CapacityLimit;
    }
    let mut facts = Vec::new();
    if !read_facts(arena, vertices, &mut facts, query) {
        return Read::Unsupported;
    }
    if facts.len() > limits.facts_per_factor {
        return Read::CapacityLimit;
    }
    parts.push(facts);
    Read::Ready
}

fn read_chain(
    arena: &mut Store,
    vertices: &mut Vec<TermId>,
    parts: &mut Vec<Vec<Fact>>,
    query: &Expr,
    limits: &Limits,
) -> Read {
    if let Expr::Seq(first, rest) = query {
        match read_chain(arena, vertices, parts, first, limits) {
            Read::Ready => read_chain(arena, vertices, parts, rest, limits),
            Read::Unsupported => Read::Unsupported,
            Read::CapacityLimit => Read::CapacityLimit,
        }
    } else {
        read_leaf(arena, vertices, parts, query, limits)
    }
}

fn all_allowed(width: usize) -> Vec<bool> {
    let mut mask = Vec::new();
    while mask.len() < width {
        mask.push(true);
    }
    mask
}

fn compile(parts: &[Vec<Fact>], width: usize, facts_per_factor: usize) -> Option<Vec<Stage>> {
    let mut stages = Vec::new();
    let mut next = 0;
    while next < parts.len() {
        let StageCheck::Ready(stage) =
            Stage::check(width, &parts[next], all_allowed(width), facts_per_factor)
        else {
            return None;
        };
        stages.push(stage);
        next += 1;
    }
    Some(stages)
}

fn complete(mut current: Path) -> Path {
    loop {
        let (event, next) = current.tick();
        match event {
            Tick::Complete => return next,
            Tick::Row { .. } | Tick::Published(_) => current = next,
        }
    }
}

fn append_facts(out: &mut Vec<Fact>, row: &[Fact]) {
    let mut next = 0;
    while next < row.len() {
        out.push(row[next]);
        next += 1;
    }
}

fn collect(path: &Path, width: usize) -> Option<Vec<Fact>> {
    let mut output = Vec::new();
    let mut source = 0;
    while source < width {
        let Projection::Complete(row) = path.project(source) else {
            return None;
        };
        append_facts(&mut output, &row);
        source += 1;
    }
    Some(output)
}

fn solve(
    arena: &mut Store,
    vertices: &[TermId],
    parts: &[Vec<Fact>],
    limits: &Limits,
) -> PlanResult {
    let width = vertices.len();
    if width > MAX_SLOTS {
        return PlanResult::CapacityLimit;
    }
    let Some(stages) = compile(parts, width, limits.facts_per_factor) else {
        return PlanResult::CapacityLimit;
    };
    let Start::Ready(path) = Path::start(stages, all_allowed(width), limits.cells) else {
        return PlanResult::CapacityLimit;
    };
    let ready = complete(path);
    let Some(facts) = collect(&ready, width) else {
        return PlanResult::Unsupported;
    };
    let nil = arena.alloc(Node::Nil);
    PlanResult::Complete(make_answers(&facts, vertices, nil))
}

/// Evaluate a ground composition at any association. The dense suffix
/// cache is capped independently of the finite source factors.
pub fn try_path(arena: &mut Store, query: &Expr, limits: &Limits) -> PlanResult {
    if !matches!(query, Expr::Seq(_, _)) {
        return PlanResult::Unsupported;
    }
    if limits.factors > MAX_SLOTS || limits.facts_per_factor > MAX_SLOTS || limits.cells > MAX_SLOTS
    {
        return PlanResult::CapacityLimit;
    }
    arena.clear(Tbl::A);
    let mut vertices = Vec::new();
    let mut parts = Vec::new();
    match read_chain(arena, &mut vertices, &mut parts, query, limits) {
        Read::Ready => solve(arena, &vertices, &parts, limits),
        Read::Unsupported => PlanResult::Unsupported,
        Read::CapacityLimit => PlanResult::CapacityLimit,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{eval::Answers, span::Span};

    fn span(left: TermId, right: TermId, constraints: TermId) -> Expr {
        Expr::Span(Span {
            l: left,
            r: right,
            c: constraints,
        })
    }

    fn compose(left: Expr, right: Expr) -> Expr {
        Expr::Seq(Box::new(left), Box::new(right))
    }

    #[test]
    fn ground_source_chain_projects_both_intermediate_positions() {
        let mut arena = Store::new();
        let start = arena.alloc(Node::Sym(0));
        let first = arena.alloc(Node::Sym(1));
        let second = arena.alloc(Node::Sym(2));
        let dead = arena.alloc(Node::Sym(3));
        let end = arena.alloc(Node::Sym(4));
        let nil = arena.alloc(Node::Nil);
        let a = Expr::Or(
            Box::new(span(start, first, nil)),
            Box::new(span(start, dead, nil)),
        );
        let b = span(first, second, nil);
        let c = span(second, end, nil);
        let source = compose(compose(a, b), c);
        let mut limits = Limits {
            factors: 3,
            facts_per_factor: 2,
            cells: 100,
        };
        let PlanResult::Complete(Answers::Cons(answer, rest)) =
            try_path(&mut arena, &source, &limits)
        else {
            panic!("the four five-by-five layers fit exactly");
        };
        assert!(matches!(*rest, Answers::Nil));
        assert!(arena.same(answer.l, start));
        assert!(arena.same(answer.r, end));
        assert!(arena.same(answer.c, nil));
        limits.cells -= 1;
        assert!(matches!(
            try_path(&mut arena, &source, &limits),
            PlanResult::CapacityLimit
        ));
        limits.cells += 1;
        limits.factors -= 1;
        assert!(matches!(
            try_path(&mut arena, &source, &limits),
            PlanResult::CapacityLimit
        ));
        limits.factors += 1;
        limits.facts_per_factor -= 1;
        assert!(matches!(
            try_path(&mut arena, &source, &limits),
            PlanResult::CapacityLimit
        ));
    }

    #[test]
    fn distinguishes_empty_ground_chain_and_unsupported_leaf() {
        let mut arena = Store::new();
        let limits = Limits {
            factors: 2,
            facts_per_factor: 0,
            cells: 0,
        };
        assert!(matches!(
            try_path(&mut arena, &compose(Expr::Zero, Expr::Zero), &limits),
            PlanResult::Complete(Answers::Nil)
        ));
        assert!(matches!(
            try_path(&mut arena, &compose(Expr::Zero, Expr::Call(0)), &limits),
            PlanResult::Unsupported
        ));
    }
}
