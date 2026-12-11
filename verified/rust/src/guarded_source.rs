//! Source admission for a finite guarded recursive composition.

use crate::{
    eval::{Answers, Expr},
    finite_plan::{make_answers, read_facts},
    guarded_closure::{Start, Table},
    store::{Node, Store, Tbl, TermId},
};

pub enum Prepare {
    Ready(Cursor),
    Unsupported(Store),
    CapacityLimit(Store),
}

pub struct Cursor {
    table: Table,
    vertices: Vec<TermId>,
    arena: Store,
}

pub enum Report {
    Pending(Cursor),
    Complete { answers: Answers, arena: Store },
}

pub struct Observation {
    pub report: Report,
    pub cells: usize,
}

/// Recognize r = seed ∪ ((r ; r) ∩ guard) with both ground unions checked.
pub fn prepare(
    mut arena: Store,
    definitions: &[Expr],
    query: &Expr,
    pair_capacity: usize,
) -> Prepare {
    let Expr::Call(key) = *query else {
        return Prepare::Unsupported(arena);
    };
    if key >= definitions.len() {
        return Prepare::Unsupported(arena);
    }
    let Expr::Or(seed, step) = &definitions[key] else {
        return Prepare::Unsupported(arena);
    };
    let Expr::And(composition, guard) = &**step else {
        return Prepare::Unsupported(arena);
    };
    let Expr::Seq(left, right) = &**composition else {
        return Prepare::Unsupported(arena);
    };
    let Expr::Call(left_key) = **left else {
        return Prepare::Unsupported(arena);
    };
    let Expr::Call(right_key) = **right else {
        return Prepare::Unsupported(arena);
    };
    if left_key != key || right_key != key {
        return Prepare::Unsupported(arena);
    }
    arena.clear(Tbl::A);
    let mut vertices = Vec::new();
    let mut seeds = Vec::new();
    if !read_facts(&mut arena, &mut vertices, &mut seeds, seed) {
        return Prepare::Unsupported(arena);
    }
    let mut guards = Vec::new();
    if !read_facts(&mut arena, &mut vertices, &mut guards, guard) {
        return Prepare::Unsupported(arena);
    }
    match Table::start(vertices.len(), &seeds, &guards, pair_capacity) {
        Start::Ready(table) => Prepare::Ready(Cursor {
            table,
            vertices,
            arena,
        }),
        Start::InvalidVertex => Prepare::Unsupported(arena),
        Start::CapacityLimit => Prepare::CapacityLimit(arena),
    }
}

impl Cursor {
    pub fn advance(self, limit: usize) -> Observation {
        let Self {
            table,
            vertices,
            mut arena,
        } = self;
        let progress = table.advance(limit);
        let report = if progress.complete {
            let nil = arena.alloc(Node::Nil);
            let answers = make_answers(progress.table.published(), &vertices, nil);
            Report::Complete { answers, arena }
        } else {
            Report::Pending(Self {
                table: progress.table,
                vertices,
                arena,
            })
        };
        Observation {
            report,
            cells: progress.cells,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::Span;

    #[test]
    fn a_checked_source_guard_filters_recursive_joins() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(0));
        let b = arena.alloc(Node::Sym(1));
        let c = arena.alloc(Node::Sym(2));
        let d = arena.alloc(Node::Sym(3));
        let nil = arena.alloc(Node::Nil);
        let span = |l, r| Expr::Span(Span { l, r, c: nil });
        let union = |l, r| Expr::Or(Box::new(l), Box::new(r));
        let seed = union(span(a, b), union(span(b, c), span(c, d)));
        let seq = Expr::Seq(Box::new(Expr::Call(0)), Box::new(Expr::Call(0)));
        let guard = Expr::And(Box::new(seq), Box::new(union(span(a, c), span(a, d))));
        let source = [union(seed, guard)];
        let Prepare::Ready(cursor) = prepare(arena, &source, &Expr::Call(0), 16) else {
            panic!("the checked guard is a finite ground union");
        };
        let Report::Pending(cursor) = cursor.advance(3).report else {
            panic!("only a prefix of the cells was serviced");
        };
        let Observation {
            report:
                Report::Complete {
                    mut answers,
                    mut arena,
                },
            cells,
        } = cursor.advance(32)
        else {
            panic!("the bounded closure must complete");
        };
        assert_eq!(cells, 12);
        for (l, r) in [(a, b), (b, c), (c, d), (a, c), (a, d)] {
            let Answers::Cons(answer, next) = answers else {
                panic!("expected a retained seed or guarded consequence");
            };
            assert!(arena.same(l, answer.l) && arena.same(r, answer.r));
            answers = *next;
        }
        assert!(matches!(answers, Answers::Nil));
    }
}
