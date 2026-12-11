//! Checked source entry for event-driven finite right-linear closure.

use crate::{
    eval::{Answers, Expr, Unfolding},
    finite_closure::{adjacency, empty_membership, fits_capacity, mark_closing_facts, Fact},
    finite_plan::{make_answers, read_facts},
    parallel_closure::{Action, Coordinator, Event, Rule, Start as CoordinatorStart, MAX_SLOTS},
    search::Search,
    store::{Node, Store, Tbl, TermId},
};

pub(crate) struct Graph {
    pub(crate) vertices: Vec<TermId>,
    pub(crate) seeds: Vec<Fact>,
    pub(crate) edges: Vec<Fact>,
}

fn read_graph(arena: &mut Store, seed: &Expr, edge: &Expr) -> Option<Graph> {
    arena.clear(Tbl::A);
    let mut vertices = Vec::new();
    let mut seeds = Vec::new();
    let mut edges = Vec::new();
    if !read_facts(arena, &mut vertices, &mut seeds, seed)
        || !read_facts(arena, &mut vertices, &mut edges, edge)
    {
        return None;
    }
    Some(Graph {
        vertices,
        seeds,
        edges,
    })
}

pub(crate) fn recognize(arena: &mut Store, definitions: &[Expr], query: &Expr) -> Option<Graph> {
    let Expr::Call(name) = query else {
        return None;
    };
    if *name >= definitions.len() {
        return None;
    }
    let Expr::Or(seed, step) = &definitions[*name] else {
        return None;
    };
    let Expr::Seq(recur, edge) = &**step else {
        return None;
    };
    let Expr::Call(recursive_name) = &**recur else {
        return None;
    };
    if name != recursive_name {
        return None;
    }
    read_graph(arena, seed, edge)
}

fn targets(base: usize, row: &[usize]) -> Vec<usize> {
    let mut result = Vec::new();
    let mut index = 0;
    while index < row.len() {
        result.push(base + row[index]);
        index += 1;
    }
    result
}

fn rules(rows: &[Vec<usize>], workers: usize, slots: usize) -> Vec<Rule> {
    let mut rules = Vec::new();
    let mut index = 0;
    while index < slots {
        let right = index % rows.len();
        rules.push(Rule {
            owner: right % workers,
            consequences: targets(index - right, &rows[right]),
        });
        index += 1;
    }
    rules
}

pub enum Start {
    Ready(SourceClosure),
    Invalid(Unfolding),
    Unsupported(Fallback),
    CapacityLimit(Fallback),
}

/// An owning fallback retains the same definition table and query.
pub struct Fallback {
    unfolding: Unfolding,
    query: Expr,
}

impl Fallback {
    pub fn resume(self) -> Search {
        Search::new(self.unfolding, self.query)
    }
}

pub struct SourceClosure {
    source: Fallback,
    vertices: Vec<TermId>,
    slots: usize,
    coordinator: Coordinator,
}

pub enum Finish {
    Pending(SourceClosure),
    Complete { answers: Answers, source: Fallback },
}

fn collect(coordinator: &Coordinator, vertices: usize, slots: usize) -> Vec<Fact> {
    let mut facts = Vec::new();
    let mut index = 0;
    while index < slots {
        if coordinator.published(index) {
            facts.push((index / vertices, index % vertices));
        }
        index += 1;
    }
    facts
}

pub(crate) fn render(arena: &mut Store, facts: &[Fact], vertices: &[TermId]) -> Answers {
    let nil = arena.alloc(Node::Nil);
    make_answers(facts, vertices, nil)
}

fn start_graph(source: Fallback, graph: Graph, workers: usize, capacity: usize) -> Start {
    let vertices = graph.vertices.len();
    if workers == 0
        || workers > capacity
        || capacity > MAX_SLOTS
        || !fits_capacity(vertices, capacity)
    {
        return Start::CapacityLimit(source);
    }
    let slots = vertices * vertices;
    let rows = adjacency(vertices, &graph.edges);
    let rules = rules(&rows, workers, slots);
    let mut seeded = empty_membership(slots);
    mark_closing_facts(vertices, &graph.seeds, &mut seeded);
    match Coordinator::start(rules, &seeded, workers, capacity) {
        CoordinatorStart::Ready(coordinator) => Start::Ready(SourceClosure {
            source,
            vertices: graph.vertices,
            slots,
            coordinator,
        }),
        CoordinatorStart::CapacityLimit => Start::CapacityLimit(source),
        CoordinatorStart::InvalidSeeds | CoordinatorStart::InvalidRules => {
            Start::Unsupported(source)
        }
    }
}

impl SourceClosure {
    /// Check source structure and recognize ground `r = seed ∪ (r ; edge)`.
    /// Capacity bounds the number of pair slots and worker queues.
    pub fn start(unfolding: Unfolding, query: Expr, workers: usize, capacity: usize) -> Start {
        let (valid, unfolding) = unfolding.validate_source(&query);
        if !valid {
            return Start::Invalid(unfolding);
        }
        let (graph, unfolding) = unfolding.recognize_parallel(&query);
        let source = Fallback { unfolding, query };
        match graph {
            Some(graph) => start_graph(source, graph, workers, capacity),
            None => Start::Unsupported(source),
        }
    }

    pub fn ready(&self, worker: usize) -> Option<usize> {
        self.coordinator.ready(worker)
    }

    pub fn outstanding(&self) -> usize {
        self.coordinator.outstanding()
    }

    pub fn apply(&mut self, action: Action) -> Event {
        self.coordinator.apply(action)
    }

    /// A report is available only after both local queues and in-flight
    /// deliveries are exhausted. A pending result returns the owning cursor.
    pub fn finish(self) -> Finish {
        if !self.coordinator.is_complete() {
            return Finish::Pending(self);
        }
        let facts = collect(&self.coordinator, self.vertices.len(), self.slots);
        let (answers, unfolding) = self
            .source
            .unfolding
            .render_parallel(&facts, &self.vertices);
        Finish::Complete {
            answers,
            source: Fallback {
                unfolding,
                query: self.source.query,
            },
        }
    }
}

impl Fallback {
    /// Recover the owning source arena for inspection of returned spans.
    pub fn into_unfolding(self) -> Unfolding {
        self.unfolding
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{search::SearchStep, span::Span};

    fn span(l: TermId, r: TermId, c: TermId) -> Expr {
        Expr::Span(Span { l, r, c })
    }

    fn chain() -> (Unfolding, Expr) {
        let mut arena = Store::new();
        let x = arena.alloc(Node::Sym(0));
        let y = arena.alloc(Node::Sym(1));
        let z = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let edge = Expr::Or(Box::new(span(x, y, nil)), Box::new(span(y, z, nil)));
        let body = Expr::Or(
            Box::new(span(x, x, nil)),
            Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(edge))),
        );
        (Unfolding::new(arena, vec![body]), Expr::Call(0))
    }

    #[test]
    fn delayed_cross_worker_delivery_prevents_source_completion() {
        let (source, query) = chain();
        let Start::Ready(mut closure) = SourceClosure::start(source, query, 2, 9) else {
            panic!("the three ground vertices fit nine pair slots");
        };
        assert_eq!(closure.ready(0), Some(0));
        assert_eq!(
            closure.apply(Action::Expand(0)),
            Event::Expanded {
                fact: 0,
                scanned: 1,
                sent: 1
            }
        );
        assert_eq!(closure.ready(0), None);
        assert_eq!(closure.ready(1), None);
        assert_eq!(closure.outstanding(), 1);
        let Finish::Pending(mut closure) = closure.finish() else {
            panic!("the undelivered publication still holds the source cursor open");
        };
        assert_eq!(
            closure.apply(Action::Deliver(1)),
            Event::Published { fact: 1, owner: 1 }
        );
        assert!(matches!(
            closure.apply(Action::Expand(1)),
            Event::Expanded {
                fact: 1,
                sent: 1,
                ..
            }
        ));
        assert_eq!(
            closure.apply(Action::Deliver(2)),
            Event::Published { fact: 2, owner: 0 }
        );
        assert!(matches!(
            closure.apply(Action::Expand(0)),
            Event::Expanded {
                fact: 2,
                sent: 0,
                ..
            }
        ));
        let Finish::Complete {
            answers: Answers::Cons(a, b),
            source,
        } = closure.finish()
        else {
            panic!("fully delivered closure is exact");
        };
        let Answers::Cons(b, c) = *b else {
            panic!("missing second fact");
        };
        let Answers::Cons(c, end) = *c else {
            panic!("missing third fact");
        };
        assert!(matches!(*end, Answers::Nil));
        let mut unfolding = source.into_unfolding();
        for answer in [a, b, c] {
            assert!(matches!(unfolding.inspect(answer.l), Some(Node::Sym(0))));
            assert!(matches!(unfolding.inspect(answer.c), Some(Node::Nil)));
        }
        assert!(matches!(unfolding.inspect(a.r), Some(Node::Sym(0))));
        assert!(matches!(unfolding.inspect(b.r), Some(Node::Sym(1))));
        assert!(matches!(unfolding.inspect(c.r), Some(Node::Sym(2))));
    }

    #[test]
    fn blocked_capacity_and_unsupported_shape_preserve_the_search_path() {
        let (source, query) = chain();
        let Start::CapacityLimit(fallback) = SourceClosure::start(source, query, 2, 8) else {
            panic!("three ground vertices need nine pair slots");
        };
        assert!(matches!(
            fallback.resume().advance_pinned(),
            SearchStep::Emitted { .. }
        ));
        let source = Unfolding::new(Store::new(), Vec::new());
        let Start::Unsupported(fallback) = SourceClosure::start(source, Expr::Zero, 2, 9) else {
            panic!("the zero query should use ordinary search");
        };
        assert!(matches!(
            fallback.resume().advance_pinned(),
            SearchStep::Complete { .. }
        ));
        let source = Unfolding::new(Store::new(), Vec::new());
        assert!(matches!(
            SourceClosure::start(source, Expr::Call(0), 2, 9),
            Start::Invalid(_)
        ));
    }
}

#[path = "parallel_service.rs"]
pub mod service;
