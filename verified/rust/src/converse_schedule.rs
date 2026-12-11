//! Independent converse views of one protected search.

use crate::{
    eval::Answers,
    required_schedule::ScheduledSearch,
    required_schedule_trace::{self, Trace},
    span::Span,
};

/// The observing consumer's orientation relative to the stored query.
pub enum Orientation {
    Forward,
    Converse,
}

/// The canonical search output, retained for arena access or resumption.
pub struct Batch {
    canonical: Trace,
}

/// Required observations in one consumer's orientation.
pub enum View {
    Emission {
        depth: usize,
        answers: Answers,
        tail: Box<View>,
    },
    Complete {
        depth: usize,
        answers: Answers,
    },
    DepthLimit {
        depth: usize,
        answers: Answers,
    },
    SlotLimit,
    FuelLimit,
}

pub(crate) fn read_answers(answers: &Answers, orientation: &Orientation) -> Answers {
    match answers {
        Answers::Nil => Answers::Nil,
        Answers::Cons(value, rest) => {
            let span = match orientation {
                Orientation::Forward => *value,
                Orientation::Converse => Span {
                    l: value.r,
                    r: value.l,
                    c: value.c,
                },
            };
            Answers::Cons(span, Box::new(read_answers(rest, orientation)))
        }
    }
}

fn read_trace(trace: &Trace, orientation: &Orientation) -> View {
    match trace {
        Trace::Emission {
            depth,
            answers,
            tail,
        } => View::Emission {
            depth: *depth,
            answers: read_answers(answers, orientation),
            tail: Box::new(read_trace(tail, orientation)),
        },
        Trace::Complete { depth, answers, .. } => View::Complete {
            depth: *depth,
            answers: read_answers(answers, orientation),
        },
        Trace::DepthLimit { depth, answers, .. } => View::DepthLimit {
            depth: *depth,
            answers: read_answers(answers, orientation),
        },
        Trace::SlotLimit(_) => View::SlotLimit,
        Trace::FuelLimit(_) => View::FuelLimit,
    }
}

impl Batch {
    /// Run the protected policy on the one checked canonical cursor.
    pub fn run(search: ScheduledSearch, slots: usize) -> Self {
        Self {
            canonical: required_schedule_trace::observe(search, slots),
        }
    }

    /// Copy the report spines for one consumer. A converse view swaps each
    /// pair of endpoint handles while retaining the same constraint handle.
    /// Both orientations remain available for self-converse relations.
    pub fn read(&self, orientation: Orientation) -> View {
        read_trace(&self.canonical, &orientation)
    }

    /// Recover the shared arena or resumable cursor through its canonical trace.
    pub fn into_trace(self) -> Trace {
        self.canonical
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{Expr, Unfolding},
        required_schedule::{Init, Policy, PreviewMode, ScheduledConfig},
        store::{Node, Store, TermId},
    };

    fn span(left: TermId, right: TermId, constraints: TermId) -> Expr {
        Expr::Span(Span {
            l: left,
            r: right,
            c: constraints,
        })
    }

    fn schedule(arena: Store, definitions: Vec<Expr>, query: Expr) -> ScheduledSearch {
        let policy = Policy::Optimized(ScheduledConfig {
            sorts: Vec::new(),
            root_fuel: 8,
            pair_capacity: 0,
            boolean: None,
            word: None,
        });
        let Init::Ready(state) = ScheduledSearch::start(
            Unfolding::new(arena, definitions),
            query,
            policy,
            PreviewMode::Paused,
        ) else {
            panic!("the finite ground source should validate");
        };
        state
    }

    fn final_view(mut view: View) -> (usize, Answers) {
        loop {
            match view {
                View::Emission { tail, .. } => view = *tail,
                View::Complete { depth, answers } => return (depth, answers),
                _ => panic!("the finite reference should report completion"),
            }
        }
    }

    fn final_source(mut trace: Trace) -> Unfolding {
        loop {
            match trace {
                Trace::Emission { tail, .. } => trace = *tail,
                Trace::Complete { unfolding, .. } => return unfolding,
                _ => panic!("the canonical trace should contain the terminal arena"),
            }
        }
    }

    fn ground_pairs(mut answers: Answers, arena: &mut Unfolding) -> Vec<(u32, u32)> {
        let mut pairs = Vec::new();
        while let Answers::Cons(value, tail) = answers {
            let (Some(Node::Sym(left)), Some(Node::Sym(right)), Some(Node::Nil)) = (
                arena.inspect(value.l),
                arena.inspect(value.r),
                arena.inspect(value.c),
            ) else {
                panic!("the ground answer should retain its exact arena handles");
            };
            pairs.push((left, right));
            answers = *tail;
        }
        pairs
    }

    #[test]
    fn independent_views_share_one_restricted_canonical_search() {
        let mut arena = Store::new();
        let x = arena.alloc(Node::Sym(0));
        let middle = arena.alloc(Node::Sym(1));
        let z = arena.alloc(Node::Sym(2));
        let excluded = arena.alloc(Node::Sym(3));
        let nil = arena.alloc(Node::Nil);
        let left = Expr::Or(
            Box::new(span(x, middle, nil)),
            Box::new(span(x, excluded, nil)),
        );
        let definitions = vec![
            Expr::Call(1),
            Expr::Seq(Box::new(left), Box::new(span(middle, z, nil))),
        ];
        let batch = Batch::run(schedule(arena, definitions, Expr::Call(0)), 8);
        let (forward_depth, forward) = final_view(batch.read(Orientation::Forward));
        let (reverse_depth, reverse) = final_view(batch.read(Orientation::Converse));
        let mut source = final_source(batch.into_trace());
        assert_eq!(forward_depth, reverse_depth);
        assert!(forward_depth > 0);
        assert_eq!(ground_pairs(forward, &mut source), vec![(0, 2)]);
        assert_eq!(ground_pairs(reverse, &mut source), vec![(2, 0)]);
    }

    #[test]
    fn a_self_converse_relation_retains_both_ordered_views() {
        let mut arena = Store::new();
        let x = arena.alloc(Node::Sym(0));
        let y = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let query = Expr::Or(Box::new(span(x, y, nil)), Box::new(span(y, x, nil)));
        let batch = Batch::run(schedule(arena, Vec::new(), query), 2);
        let (f, forward) = final_view(batch.read(Orientation::Forward));
        let (r, reverse) = final_view(batch.read(Orientation::Converse));
        let mut source = final_source(batch.into_trace());
        assert_eq!(f, r);
        assert_eq!(ground_pairs(forward, &mut source), vec![(0, 1), (1, 0)]);
        assert_eq!(ground_pairs(reverse, &mut source), vec![(1, 0), (0, 1)]);
    }

    #[test]
    fn reading_a_fuel_boundary_leaves_the_canonical_cursor_resumable() {
        let batch = Batch::run(schedule(Store::new(), Vec::new(), Expr::Zero), 0);
        assert!(matches!(batch.read(Orientation::Forward), View::FuelLimit));
        assert!(matches!(batch.read(Orientation::Converse), View::FuelLimit));
        let Trace::FuelLimit(cursor) = batch.into_trace() else {
            panic!("reading the batch does not consume its cursor");
        };
        let next = Batch::run(cursor, 2);
        assert!(matches!(
            next.read(Orientation::Converse),
            View::Complete { .. }
        ));
    }
}
