//! Two ground demand variants for a finite right-linear source recurrence.

use crate::{
    eval::{copy_expr, Expr},
    finite_closure::{adjacency, fits_capacity, saturate_rows, Fact, MAX_PAIR_SLOTS},
    finite_plan::read_facts,
    parallel_source::{recognize, Graph},
    producer_streams::MAX_SLOTS,
    source_validation,
    span::Span,
    store::{Node, Store, Tbl, TermId},
};

pub struct Limits {
    pub pair_slots: usize,
    pub fact_records: usize,
}

pub struct Work {
    pub seed_records: usize,
    pub edge_records: usize,
    pub first_answers: usize,
    pub second_answers: usize,
}

pub struct Plan {
    pub definitions: Vec<Expr>,
    pub first: usize,
    pub second: usize,
    pub work: Work,
}

pub enum Decision {
    Ready(Plan),
    Invalid(Vec<Expr>),
    Unsupported(Vec<Expr>),
    CapacityLimit(Vec<Expr>),
}

fn demand(query: &Expr) -> Option<(Span, usize)> {
    let Expr::Seq(guard, call) = query else {
        return None;
    };
    match (&**guard, &**call) {
        (Expr::Span(span), Expr::Call(name)) => Some((*span, *name)),
        _ => None,
    }
}

fn read_pin(arena: &mut Store, vertices: &mut Vec<TermId>, guard: Span) -> Option<usize> {
    let mut facts = Vec::new();
    if !read_facts(arena, vertices, &mut facts, &Expr::Span(guard)) || facts.len() != 1 {
        return None;
    }
    let (left, right) = facts[0];
    if left == right {
        Some(left)
    } else {
        None
    }
}

fn partition(seeds: &[Fact], first: usize, second: usize) -> (Vec<Fact>, Vec<Fact>) {
    let mut first_seeds = Vec::new();
    let mut second_seeds = Vec::new();
    let mut next = 0;
    while next < seeds.len() {
        let fact = seeds[next];
        if fact.0 == first {
            first_seeds.push(fact);
        } else if fact.0 == second {
            second_seeds.push(fact);
        }
        next += 1;
    }
    (first_seeds, second_seeds)
}

fn residual(vertices: &[TermId], facts: &[Fact], nil: TermId) -> Expr {
    let mut body = Expr::Zero;
    let mut next = facts.len();
    while next != 0 {
        next -= 1;
        let (left, right) = facts[next];
        let span = Span {
            l: vertices[left],
            r: vertices[right],
            c: nil,
        };
        body = Expr::Or(Box::new(Expr::Span(span)), Box::new(body));
    }
    body
}

fn plan(
    arena: &mut Store,
    mut definitions: Vec<Expr>,
    vertices: Vec<TermId>,
    seeds: Vec<Fact>,
    edges: Vec<Fact>,
    first: usize,
    second: usize,
    limits: &Limits,
) -> Decision {
    let width = vertices.len();
    if definitions.len() > MAX_SLOTS - 2
        || edges.len() > limits.fact_records
        || seeds.len() > limits.fact_records - edges.len()
        || !fits_capacity(width, limits.pair_slots)
    {
        return Decision::CapacityLimit(definitions);
    }
    let slots = width * width;
    if slots > MAX_PAIR_SLOTS {
        return Decision::CapacityLimit(definitions);
    }
    let rows = adjacency(width, &edges);
    let (first_seeds, second_seeds) = partition(&seeds, first, second);
    let first_facts = saturate_rows(width, &rows, &first_seeds, slots);
    let second_facts = saturate_rows(width, &rows, &second_seeds, slots);
    let nil = arena.alloc(Node::Nil);
    let first_key = definitions.len();
    let second_key = first_key + 1;
    definitions.push(residual(&vertices, &first_facts, nil));
    definitions.push(residual(&vertices, &second_facts, nil));
    Decision::Ready(Plan {
        definitions,
        first: first_key,
        second: second_key,
        work: Work {
            seed_records: seeds.len(),
            edge_records: edges.len(),
            first_answers: first_facts.len(),
            second_answers: second_facts.len(),
        },
    })
}

/// Compile two distinct singleton input demands for one right-linear declaration.
/// The returned fresh declarations are ordinary call-free Rust source bodies.
pub fn compile(
    arena: &mut Store,
    definitions: Vec<Expr>,
    first: &Expr,
    second: &Expr,
    limits: &Limits,
) -> Decision {
    let Some((first_guard, relation)) = demand(first) else {
        return Decision::Unsupported(definitions);
    };
    let Some((second_guard, other)) = demand(second) else {
        return Decision::Unsupported(definitions);
    };
    if relation != other {
        return Decision::Unsupported(definitions);
    }
    let together = Expr::Or(Box::new(copy_expr(first)), Box::new(copy_expr(second)));
    if !source_validation::check(arena, &definitions, &together) {
        return Decision::Invalid(definitions);
    }
    let Some(Graph {
        mut vertices,
        seeds,
        edges,
    }) = recognize(arena, &definitions, &Expr::Call(relation))
    else {
        return Decision::Unsupported(definitions);
    };
    arena.clear(Tbl::A);
    let Some(first) = read_pin(arena, &mut vertices, first_guard) else {
        return Decision::Unsupported(definitions);
    };
    let Some(second) = read_pin(arena, &mut vertices, second_guard) else {
        return Decision::Unsupported(definitions);
    };
    if first == second {
        return Decision::Unsupported(definitions);
    }
    plan(
        arena,
        definitions,
        vertices,
        seeds,
        edges,
        first,
        second,
        limits,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::{self, Answers};

    fn span(left: TermId, right: TermId, nil: TermId) -> Expr {
        Expr::Span(Span {
            l: left,
            r: right,
            c: nil,
        })
    }

    fn union(facts: Vec<Expr>) -> Expr {
        facts.into_iter().rfold(Expr::Zero, |tail, head| {
            Expr::Or(Box::new(head), Box::new(tail))
        })
    }

    fn requested(pin: TermId, nil: TermId) -> Expr {
        Expr::Seq(Box::new(span(pin, pin, nil)), Box::new(Expr::Call(0)))
    }

    fn grounds(arena: &mut Store, mut answers: &Answers) -> Vec<(u32, u32)> {
        let mut output = Vec::new();
        while let Answers::Cons(pair, rest) = answers {
            let Node::Sym(left) = arena.read(pair.l) else {
                panic!("ground left");
            };
            let Node::Sym(right) = arena.read(pair.r) else {
                panic!("ground right");
            };
            output.push((left, right));
            answers = rest;
        }
        output.sort_unstable();
        output.dedup();
        output
    }

    #[test]
    fn two_declared_variants_share_the_common_edge_read() {
        for steps in [4, 11] {
            let mut arena = Store::new();
            let a = arena.alloc(Node::Sym(40));
            let b = arena.alloc(Node::Sym(41));
            let nil = arena.alloc(Node::Nil);
            let vertices: Vec<_> = (0..=steps)
                .map(|i| arena.alloc(Node::Sym(i as u32)))
                .collect();
            let seeds = union(vec![span(a, vertices[0], nil), span(b, vertices[1], nil)]);
            let edges = union(vertices.windows(2).map(|w| span(w[0], w[1], nil)).collect());
            let definition = Expr::Or(
                Box::new(seeds),
                Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(edges))),
            );
            let first = requested(a, nil);
            let second = requested(b, nil);
            let limits = Limits {
                pair_slots: 256,
                fact_records: 32,
            };
            let Decision::Ready(plan) = compile(
                &mut arena,
                vec![copy_expr(&definition)],
                &first,
                &second,
                &limits,
            ) else {
                panic!("expected two exact fresh declarations");
            };
            assert_eq!((plan.first, plan.second), (1, 2));
            assert_eq!(plan.work.seed_records, 2);
            assert_eq!(plan.work.edge_records, steps);
            assert_eq!(plan.work.first_answers, steps + 1);
            assert_eq!(plan.work.second_answers, steps);
            let definitions = [definition];
            for (original, key) in [(&first, plan.first), (&second, plan.second)] {
                let (expected, _) = eval::round(&mut arena, &definitions, steps + 2, original);
                let (actual, closed) =
                    eval::round(&mut arena, &plan.definitions, 1, &Expr::Call(key));
                assert!(closed);
                assert_eq!(grounds(&mut arena, &actual), grounds(&mut arena, &expected));
            }
        }
    }

    #[test]
    fn left_pin_absent_from_the_graph_has_an_exact_empty_residual() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(1));
        let b = arena.alloc(Node::Sym(2));
        let outside = arena.alloc(Node::Sym(3));
        let nil = arena.alloc(Node::Nil);
        let definition = Expr::Or(
            Box::new(span(a, b, nil)),
            Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(Expr::Zero))),
        );
        let Decision::Ready(plan) = compile(
            &mut arena,
            vec![definition],
            &requested(a, nil),
            &requested(outside, nil),
            &Limits {
                pair_slots: 9,
                fact_records: 1,
            },
        ) else {
            panic!("an absent vertex may still be specialized");
        };
        assert_eq!(plan.work.first_answers, 1);
        assert_eq!(plan.work.second_answers, 0);
        let (empty, closed) =
            eval::round(&mut arena, &plan.definitions, 1, &Expr::Call(plan.second));
        assert!(closed);
        assert!(matches!(empty, Answers::Nil));
    }

    #[test]
    fn insufficient_slots_return_the_original_definition_table() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(1));
        let b = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let definition = Expr::Or(
            Box::new(span(a, b, nil)),
            Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(Expr::Zero))),
        );
        let first = requested(a, nil);
        let second = requested(b, nil);
        let Decision::CapacityLimit(definitions) = compile(
            &mut arena,
            vec![definition],
            &first,
            &second,
            &Limits {
                pair_slots: 1,
                fact_records: 2,
            },
        ) else {
            panic!("the smaller capacity must decline");
        };
        assert_eq!(definitions.len(), 1);
    }
}
