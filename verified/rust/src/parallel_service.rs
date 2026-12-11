//! Deterministic cooperative service for a checked source closure.

use super::{Finish, SourceClosure};
use crate::parallel_closure::{enabled, Action, Event};

/// Charges for the current invocation. A probe reads one worker queue
/// header or one fact's publication phase. An edge scan is one visited
/// consequence in the selected expansion's rule row.
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Work {
    pub actions: usize,
    pub worker_probes: u128,
    pub message_probes: u128,
    pub edge_scans: u128,
}

impl Work {
    fn record(self, workers: usize, messages: usize, event: Event) -> Self {
        let edges = match event {
            Event::Expanded { scanned, .. } => scanned,
            _ => 0,
        };
        Self {
            actions: self.actions + 1,
            worker_probes: self.worker_probes + workers as u128,
            message_probes: self.message_probes + messages as u128,
            edge_scans: self.edge_scans + edges as u128,
        }
    }
}

pub struct Run {
    pub outcome: Finish,
    pub work: Work,
}

fn advance(mut source: SourceClosure, actions: usize) -> (SourceClosure, Work) {
    let mut work = Work {
        actions: 0,
        worker_probes: 0,
        message_probes: 0,
        edge_scans: 0,
    };
    while work.actions < actions {
        let (action, workers, messages) = match enabled::choose(&source.coordinator) {
            enabled::Selection::Idle => break,
            enabled::Selection::Expand { worker, probes } => (Action::Expand(worker), probes, 0),
            enabled::Selection::Deliver { fact, probes } => (Action::Deliver(fact), 0, probes),
        };
        let event = source.apply(action);
        work = work.record(workers, messages, event);
    }
    (source, work)
}

/// Service at most `actions` enabled events. A pending outcome retains the
/// same source cursor for more cooperative service or external events.
pub fn run(source: SourceClosure, actions: usize) -> Run {
    let (source, work) = advance(source, actions);
    Run {
        outcome: source.finish(),
        work,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{Answers, Expr, Unfolding},
        parallel_source::Start,
        span::Span,
        store::{Node, Store, TermId},
    };

    fn span(l: TermId, r: TermId, c: TermId) -> Expr {
        Expr::Span(Span { l, r, c })
    }

    fn chain() -> SourceClosure {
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
        let Start::Ready(source) =
            SourceClosure::start(Unfolding::new(arena, vec![body]), Expr::Call(0), 2, 9)
        else {
            panic!("the checked source fits");
        };
        source
    }

    #[test]
    fn service_resumes_after_external_expansion_delays_a_cross_worker_message() {
        let mut source = chain();
        assert!(matches!(
            source.apply(Action::Expand(0)),
            Event::Expanded { sent: 1, .. }
        ));
        assert_eq!(source.ready(0), None);
        assert_eq!(source.ready(1), None);
        let Run {
            outcome: Finish::Pending(source),
            work,
        } = run(source, 0)
        else {
            panic!("zero fuel preserves the in-flight message");
        };
        assert_eq!(
            work,
            Work {
                actions: 0,
                worker_probes: 0,
                message_probes: 0,
                edge_scans: 0
            }
        );
        let Run {
            outcome: Finish::Pending(source),
            work,
        } = run(source, 1)
        else {
            panic!("the first delivery is published and awaits expansion");
        };
        assert_eq!(
            work,
            Work {
                actions: 1,
                worker_probes: 0,
                message_probes: 2,
                edge_scans: 0
            }
        );
        assert_eq!(source.ready(1), Some(1));
        let Run {
            outcome: Finish::Complete { answers, source },
            work,
        } = run(source, 18)
        else {
            panic!("the remaining bounded service reaches quiescence");
        };
        assert_eq!(
            work,
            Work {
                actions: 3,
                worker_probes: 3,
                message_probes: 3,
                edge_scans: 1
            }
        );
        let mut arena = source.into_unfolding();
        let mut tail = answers;
        let mut destinations = Vec::new();
        while let Answers::Cons(answer, next) = tail {
            assert!(matches!(arena.inspect(answer.l), Some(Node::Sym(0))));
            let Some(Node::Sym(right)) = arena.inspect(answer.r) else {
                panic!("the destination is part of the original source snapshot");
            };
            destinations.push(right);
            tail = *next;
        }
        assert_eq!(destinations, [0, 1, 2]);
    }

    #[test]
    fn lowest_delivery_precedes_later_messages_and_ready_expansion_precedes_delivery() {
        let mut arena = Store::new();
        let x = arena.alloc(Node::Sym(0));
        let y = arena.alloc(Node::Sym(1));
        let z = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let edges = Expr::Or(Box::new(span(x, y, nil)), Box::new(span(x, z, nil)));
        let body = Expr::Or(
            Box::new(span(x, x, nil)),
            Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(edges))),
        );
        let Start::Ready(mut cursor) =
            SourceClosure::start(Unfolding::new(arena, vec![body]), Expr::Call(0), 2, 9)
        else {
            panic!("the checked source fits");
        };
        assert!(matches!(
            cursor.apply(Action::Expand(0)),
            Event::Expanded { sent: 2, .. }
        ));
        let Run {
            outcome: Finish::Pending(cursor),
            work,
        } = run(cursor, 1)
        else {
            panic!("the second message remains outstanding");
        };
        assert_eq!(cursor.ready(1), Some(1));
        assert_eq!(cursor.ready(0), None);
        assert_eq!(cursor.outstanding(), 1);
        assert_eq!(work.message_probes, 2);
        let Run {
            outcome: Finish::Pending(cursor),
            work,
        } = run(cursor, 1)
        else {
            panic!("one message still needs service");
        };
        assert_eq!(cursor.ready(1), None);
        assert_eq!(cursor.outstanding(), 1);
        assert_eq!(work.worker_probes, 2);
        assert_eq!(work.message_probes, 0);
    }

    #[test]
    fn service_on_fresh_source_spends_only_enabled_events() {
        let Run {
            outcome: Finish::Complete { .. },
            work,
        } = run(chain(), 18)
        else {
            panic!("at most twice the dense carrier is enough");
        };
        assert_eq!(
            work,
            Work {
                actions: 5,
                worker_probes: 4,
                message_probes: 5,
                edge_scans: 2
            }
        );
    }
}
