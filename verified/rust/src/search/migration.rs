//! Checked duplicate-union migration for a running unfolding subscriber.

use super::{Search, SearchStep};
use crate::{
    eval::{Answers, Expr, Unfolding},
    store::{Node, TermId},
    union_factor::count_nodes,
};

pub struct Packet {
    pub depth: usize,
    pub answers: Answers,
}

pub struct Subscriber {
    cursor: Search,
    pending: Option<Packet>,
}

pub enum Migration {
    Merged(usize),
    Distinct(usize),
    WorkLimit,
    Unsupported,
}

pub enum Service {
    Open(Subscriber),
    Backpressure(Subscriber),
    Complete {
        depth: usize,
        answers: Answers,
        unfolding: Unfolding,
    },
    DepthLimit {
        depth: usize,
        answers: Answers,
        unfolding: Unfolding,
    },
}

fn compare(unfolding: &mut Unfolding, left: &Expr, right: &Expr, node_cap: usize) -> Migration {
    let Some(left_count) = count_nodes(left, node_cap) else {
        return Migration::WorkLimit;
    };
    let Some(right_count) = count_nodes(right, node_cap - left_count) else {
        return Migration::WorkLimit;
    };
    let checked = left_count + right_count;
    if unfolding.same_query(left, right) {
        Migration::Merged(checked)
    } else {
        Migration::Distinct(checked)
    }
}

fn rewrite(cursor: Search, node_cap: usize) -> (Migration, Search) {
    let Search {
        mut unfolding,
        query,
        depth,
        flags,
    } = cursor;
    let (outcome, query) = match query {
        Expr::Or(left, right) => {
            let outcome = compare(&mut unfolding, &left, &right, node_cap);
            let query = if matches!(outcome, Migration::Merged(_)) {
                *left
            } else {
                Expr::Or(left, right)
            };
            (outcome, query)
        }
        other => (Migration::Unsupported, other),
    };
    (
        outcome,
        Search {
            unfolding,
            query,
            depth,
            flags,
        },
    )
}

impl Subscriber {
    /// Attach the subscriber at the cursor's next source round.
    pub fn new(cursor: Search) -> Self {
        Self {
            cursor,
            pending: None,
        }
    }

    /// Deduplicate a checked root union in the current continuation.
    /// The node cap counts both operands; the pending packet travels intact.
    pub fn migrate(self, node_cap: usize) -> (Migration, Self) {
        let Self { cursor, pending } = self;
        let (result, cursor) = rewrite(cursor, node_cap);
        (result, Self { cursor, pending })
    }

    /// Advance one required source round after the pending packet is drained.
    pub fn service(self) -> Service {
        let Self { cursor, pending } = self;
        match pending {
            Some(packet) => Service::Backpressure(Self {
                cursor,
                pending: Some(packet),
            }),
            None => match cursor.advance() {
                SearchStep::Emitted {
                    depth,
                    answers,
                    next,
                } => Service::Open(Self {
                    cursor: next,
                    pending: Some(Packet { depth, answers }),
                }),
                SearchStep::Complete {
                    depth,
                    answers,
                    unfolding,
                } => Service::Complete {
                    depth,
                    answers,
                    unfolding,
                },
                SearchStep::DepthLimit {
                    depth,
                    answers,
                    unfolding,
                } => Service::DepthLimit {
                    depth,
                    answers,
                    unfolding,
                },
            },
        }
    }

    /// Return the pending round and release its subscriber slot.
    pub fn take(self) -> (Option<Packet>, Self) {
        let Self { cursor, pending } = self;
        (
            pending,
            Self {
                cursor,
                pending: None,
            },
        )
    }

    /// Read a term handle from this subscriber's publication arena.
    pub fn inspect(&mut self, handle: TermId) -> Option<Node> {
        self.cursor.inspect(handle)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{eval::copy_expr, search::SearchInit, span::Span, store::Store};

    fn count(answers: &Answers) -> usize {
        match answers {
            Answers::Nil => 0,
            Answers::Cons(_, rest) => 1 + count(rest),
        }
    }

    #[test]
    fn transfers_an_emitted_packet_and_resumes_the_original_depths() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(1));
        let b = arena.alloc(Node::Sym(2));
        let c = arena.alloc(Node::Sym(3));
        let nil = arena.alloc(Node::Nil);
        let ground = |l, r| Expr::Span(Span { l, r, c: nil });
        let residual = Expr::Or(Box::new(ground(a, b)), Box::new(Expr::Call(0)));
        let query = Expr::Or(Box::new(copy_expr(&residual)), Box::new(residual));
        let SearchInit::Ready(cursor) = Search::new_checked(
            Unfolding::new(arena, vec![Expr::Call(1), ground(b, c)]),
            query,
        ) else {
            panic!("the source must validate");
        };
        let Service::Open(subscriber) = Subscriber::new(cursor).service() else {
            panic!("expected a nonempty open source round");
        };
        let (capped, subscriber) = subscriber.migrate(5);
        assert!(matches!(capped, Migration::WorkLimit));
        let (rewritten, subscriber) = subscriber.migrate(6);
        assert!(matches!(rewritten, Migration::Merged(6)));
        let Service::Backpressure(subscriber) = subscriber.service() else {
            panic!("the original pending delivery has priority");
        };
        let (Some(first), subscriber) = subscriber.take() else {
            panic!("the subscriber must retain its earlier packet");
        };
        assert_eq!(first.depth, 0);
        assert_eq!(count(&first.answers), 2);
        let (nothing, mut subscriber) = subscriber.take();
        assert!(nothing.is_none());
        let Answers::Cons(span, _) = first.answers else {
            panic!("the emitted packet retains the first fact");
        };
        assert!(matches!(subscriber.inspect(span.l), Some(Node::Sym(1))));
        assert!(matches!(subscriber.inspect(span.r), Some(Node::Sym(2))));

        let Service::Open(subscriber) = subscriber.service() else {
            panic!("the next required source round remains open");
        };
        let (Some(next), subscriber) = subscriber.take() else {
            panic!("expected a fresh source packet");
        };
        assert_eq!(next.depth, 1);
        assert_eq!(count(&next.answers), 1);

        let Service::Complete { depth, answers, .. } = subscriber.service() else {
            panic!("the original finite completion witness must remain valid");
        };
        assert_eq!(depth, 2);
        assert_eq!(count(&answers), 2);
    }

    #[test]
    fn structurally_distinct_operands_keep_the_open_subscriber() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(1));
        let b = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let ground = || Expr::Span(Span { l: a, r: b, c: nil });
        let query = Expr::Or(Box::new(ground()), Box::new(Expr::Call(0)));
        let cursor = Search::new(Unfolding::new(arena, vec![ground()]), query);
        let Service::Open(subscriber) = Subscriber::new(cursor).service() else {
            panic!("expected an open round");
        };
        let (outcome, subscriber) = subscriber.migrate(2);
        assert!(matches!(outcome, Migration::Distinct(2)));
        let (Some(packet), subscriber) = subscriber.take() else {
            panic!("the pending round must survive a decline");
        };
        assert_eq!(packet.depth, 0);
        let Service::Complete { depth, answers, .. } = subscriber.service() else {
            panic!("expected original cursor completion");
        };
        assert_eq!(depth, 1);
        assert_eq!(count(&answers), 2);
    }
}
