//! Source capture for finite productive union and call graphs.

use crate::{
    eval::{Answers, Expr},
    finite_closure::{empty_membership, Fact},
    finite_plan::{make_answers, read_facts},
    productive_demand::{Start, Table},
    store::{Node, Store, Tbl, TermId},
};

/// Independent limits for the dense keys, relation slots, and body scan.
pub struct Limits {
    pub definitions: usize,
    pub pairs: usize,
    pub body_nodes: usize,
}

pub enum Prepare {
    Ready(Captured),
    Unsupported(Store),
    CapacityLimit(Store),
    WorkLimit(Store),
}

pub enum Report {
    Pending(Captured),
    Complete { answers: Answers, arena: Store },
}

pub struct Observation {
    pub report: Report,
    pub edge_visits: usize,
    pub facts_processed: usize,
}

struct Reader {
    keys: Vec<usize>,
    seen: Vec<bool>,
    reverse_edges: Vec<Fact>,
    seeds: Vec<Fact>,
    vertices: Vec<TermId>,
    pairs: Vec<Fact>,
    inspected: usize,
}

enum Scan {
    Ready,
    Unsupported,
    WorkLimit,
}

fn demand(reader: &mut Reader, key: usize) {
    if !reader.seen[key] {
        reader.seen[key] = true;
        reader.keys.push(key);
    }
}

fn pair_id(pairs: &mut Vec<Fact>, pair: Fact) -> usize {
    let mut id = 0;
    while id < pairs.len() {
        if pairs[id].0 == pair.0 && pairs[id].1 == pair.1 {
            return id;
        }
        id += 1;
    }
    pairs.push(pair);
    id
}

fn add_edge(edges: &mut Vec<Fact>, child: usize, parent: usize) {
    pair_id(edges, (child, parent));
}

fn scan(arena: &mut Store, reader: &mut Reader, owner: usize, expr: &Expr, fuel: usize) -> Scan {
    if reader.inspected == fuel {
        return Scan::WorkLimit;
    }
    reader.inspected += 1;
    match expr {
        Expr::Zero => Scan::Ready,
        Expr::Call(target) => {
            if *target >= reader.seen.len() {
                return Scan::Unsupported;
            }
            add_edge(&mut reader.reverse_edges, *target, owner);
            demand(reader, *target);
            Scan::Ready
        }
        Expr::Or(left, right) => match scan(arena, reader, owner, left, fuel) {
            Scan::Ready => scan(arena, reader, owner, right, fuel),
            stopped => stopped,
        },
        Expr::Span(_) => {
            let mut facts = Vec::new();
            if !read_facts(arena, &mut reader.vertices, &mut facts, expr) || facts.len() != 1 {
                return Scan::Unsupported;
            }
            let id = pair_id(&mut reader.pairs, facts[0]);
            reader.seeds.push((owner, id));
            Scan::Ready
        }
        Expr::Seq(_, _) | Expr::And(_, _) | Expr::Conv(_) => Scan::Unsupported,
    }
}

fn scan_reachable(
    arena: &mut Store,
    definitions: &[Expr],
    reader: &mut Reader,
    fuel: usize,
) -> Scan {
    let mut index = 0;
    while index < reader.keys.len() {
        let key = reader.keys[index];
        match scan(arena, reader, key, &definitions[key], fuel) {
            Scan::Ready => index += 1,
            stopped => return stopped,
        }
    }
    Scan::Ready
}

/// The completed source scan owns the term handles and the actual reachable
/// keys alongside the resumable reverse graph.
pub struct Captured {
    arena: Store,
    root: usize,
    keys: Vec<usize>,
    vertices: Vec<TermId>,
    pairs: Vec<Fact>,
    table: Table,
    inspected: usize,
}

pub fn prepare(mut arena: Store, definitions: &[Expr], query: &Expr, limits: Limits) -> Prepare {
    let Expr::Call(root) = *query else {
        return Prepare::Unsupported(arena);
    };
    if root >= definitions.len() {
        return Prepare::Unsupported(arena);
    }
    if definitions.len() > limits.definitions {
        return Prepare::CapacityLimit(arena);
    }

    let mut reader = Reader {
        keys: Vec::new(),
        seen: empty_membership(definitions.len()),
        reverse_edges: Vec::new(),
        seeds: Vec::new(),
        vertices: Vec::new(),
        pairs: Vec::new(),
        inspected: 0,
    };
    demand(&mut reader, root);
    arena.clear(Tbl::A);
    match scan_reachable(&mut arena, definitions, &mut reader, limits.body_nodes) {
        Scan::Unsupported => Prepare::Unsupported(arena),
        Scan::WorkLimit => Prepare::WorkLimit(arena),
        Scan::Ready => match Table::start(
            definitions.len(),
            reader.pairs.len(),
            &reader.reverse_edges,
            &reader.seeds,
            limits.definitions,
            limits.pairs,
        ) {
            Start::InvalidKey => Prepare::Unsupported(arena),
            Start::CapacityLimit => Prepare::CapacityLimit(arena),
            Start::Ready(table) => Prepare::Ready(Captured {
                arena,
                root,
                keys: reader.keys,
                vertices: reader.vertices,
                pairs: reader.pairs,
                table,
                inspected: reader.inspected,
            }),
        },
    }
}

fn root_pairs(root: usize, facts: &[Fact], pairs: &[Fact]) -> Vec<Fact> {
    let mut selected = Vec::new();
    let mut cursor = 0;
    while cursor < facts.len() {
        let (key, id) = facts[cursor];
        if key == root {
            selected.push(pairs[id]);
        }
        cursor += 1;
    }
    selected
}

impl Captured {
    pub fn keys(&self) -> &[usize] {
        &self.keys
    }

    pub fn body_nodes(&self) -> usize {
        self.inspected
    }

    pub fn advance(self, edge_limit: usize) -> Observation {
        let Self {
            mut arena,
            root,
            keys,
            vertices,
            pairs,
            table,
            inspected,
        } = self;
        let progress = table.advance(edge_limit);
        let report = if progress.complete {
            let facts = root_pairs(root, progress.table.published(), &pairs);
            let nil = arena.alloc(Node::Nil);
            let answers = make_answers(&facts, &vertices, nil);
            Report::Complete { answers, arena }
        } else {
            Report::Pending(Self {
                arena,
                root,
                keys,
                vertices,
                pairs,
                table: progress.table,
                inspected,
            })
        };
        Observation {
            report,
            edge_visits: progress.edge_visits,
            facts_processed: progress.facts_processed,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::Span;

    fn union(left: Expr, right: Expr) -> Expr {
        Expr::Or(Box::new(left), Box::new(right))
    }

    #[test]
    fn recognizes_source_cycle_with_seeds_and_reports_same_arena_pairs() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(0));
        let b = arena.alloc(Node::Sym(1));
        let c = arena.alloc(Node::Sym(2));
        let d = arena.alloc(Node::Sym(3));
        let nil = arena.alloc(Node::Nil);
        let span = |l, r| Expr::Span(Span { l, r, c: nil });
        let definitions = [
            union(Expr::Call(1), Expr::Call(2)),
            union(Expr::Call(0), span(a, b)),
            union(span(a, b), span(c, d)),
            Expr::Seq(Box::new(Expr::Zero), Box::new(Expr::Zero)),
        ];
        let Prepare::Ready(table) = prepare(
            arena,
            &definitions,
            &Expr::Call(0),
            Limits {
                definitions: 4,
                pairs: 8,
                body_nodes: 9,
            },
        ) else {
            panic!("the three reached bodies give a productive finite graph");
        };
        assert_eq!(table.keys(), [0, 1, 2]);
        assert_eq!(table.body_nodes(), 9);

        let Observation {
            report: Report::Pending(table),
            edge_visits,
            ..
        } = table.advance(1)
        else {
            panic!("one subscription cannot finish the graph");
        };
        assert_eq!(edge_visits, 1);

        let Observation {
            report:
                Report::Complete {
                    mut answers,
                    mut arena,
                },
            edge_visits,
            ..
        } = table.advance(5)
        else {
            panic!("the remaining five visits should finish");
        };
        assert_eq!(edge_visits, 5);
        for (left, right) in [(a, b), (c, d)] {
            let Answers::Cons(span, tail) = answers else {
                panic!("the source pair is missing");
            };
            assert!(arena.same(left, span.l) && arena.same(right, span.r));
            answers = *tail;
        }
        assert!(matches!(answers, Answers::Nil));
    }
    #[test]
    fn source_capture_distinguishes_limits_from_an_unsupported_reached_operator() {
        fn empty_union() -> Vec<Expr> {
            vec![union(Expr::Call(0), Expr::Zero)]
        }

        let query = Expr::Call(0);
        assert!(matches!(
            prepare(
                Store::new(),
                &empty_union(),
                &query,
                Limits {
                    definitions: 0,
                    pairs: 0,
                    body_nodes: 3
                },
            ),
            Prepare::CapacityLimit(_)
        ));
        assert!(matches!(
            prepare(
                Store::new(),
                &empty_union(),
                &query,
                Limits {
                    definitions: 1,
                    pairs: 0,
                    body_nodes: 2
                },
            ),
            Prepare::WorkLimit(_)
        ));
        let unsupported = [union(Expr::Call(0), Expr::Conv(Box::new(Expr::Zero)))];
        assert!(matches!(
            prepare(
                Store::new(),
                &unsupported,
                &query,
                Limits {
                    definitions: 1,
                    pairs: 0,
                    body_nodes: 3
                },
            ),
            Prepare::Unsupported(_)
        ));
    }
}
