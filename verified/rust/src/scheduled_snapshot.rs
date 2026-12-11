//! Drive a snapshot join only on spare slots of a protected native search.

use crate::{
    required_schedule::{ScheduledSearch, Slot},
    required_schedule_trace::Trace,
    snapshot_join::{SnapshotJoin, Step as SnapshotStep},
};

/// The original protected slot and the independently serviced snapshot.
pub struct Tick {
    pub protected: Slot,
    pub snapshot: SnapshotJoin,
    pub spare: Option<SnapshotStep>,
}

pub fn tick(search: ScheduledSearch, mut snapshot: SnapshotJoin) -> Tick {
    let protected = search.tick();
    let spare = if let Slot::Speculated(_) = &protected {
        Some(snapshot.tick())
    } else {
        None
    };
    Tick {
        protected,
        snapshot,
        spare,
    }
}

pub enum SpareReports {
    Empty,
    Observed(SnapshotStep, Box<SpareReports>),
}

/// Required observations keep their native type. Snapshot observations
/// are delivered separately together with their resumable cursor.
pub struct Observation {
    pub protected: Trace,
    pub snapshot: SnapshotJoin,
    pub spare: SpareReports,
}

pub fn observe(search: ScheduledSearch, snapshot: SnapshotJoin, slots: usize) -> Observation {
    if slots == 0 {
        return Observation {
            protected: Trace::FuelLimit(search),
            snapshot,
            spare: SpareReports::Empty,
        };
    }
    let Tick {
        protected,
        snapshot,
        spare,
    } = tick(search, snapshot);
    match protected {
        Slot::Speculated(next) => {
            let mut out = observe(next, snapshot, slots - 1);
            if let Some(event) = spare {
                out.spare = SpareReports::Observed(event, Box::new(out.spare));
            }
            out
        }
        Slot::Emitted {
            depth,
            answers,
            next,
        } => {
            let mut out = observe(next, snapshot, slots - 1);
            out.protected = Trace::Emission {
                depth,
                answers,
                tail: Box::new(out.protected),
            };
            out
        }
        Slot::Complete {
            depth,
            answers,
            unfolding,
        } => Observation {
            protected: Trace::Complete {
                depth,
                answers,
                unfolding,
            },
            snapshot,
            spare: SpareReports::Empty,
        },
        Slot::DepthLimit {
            depth,
            answers,
            unfolding,
        } => Observation {
            protected: Trace::DepthLimit {
                depth,
                answers,
                unfolding,
            },
            snapshot,
            spare: SpareReports::Empty,
        },
        Slot::SlotLimit(state) => Observation {
            protected: Trace::SlotLimit(state),
            snapshot,
            spare: SpareReports::Empty,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{Expr, Unfolding},
        producer_streams::Store as ProducerStore,
        required_schedule::{Init, Policy, PreviewMode},
        required_schedule_trace,
        snapshot_join::{Candidate, Prefix, Start},
        span::Span,
        store::{Node, Store},
    };

    fn required() -> ScheduledSearch {
        let mut arena = Store::new();
        let point = arena.alloc(Node::Sym(3));
        let empty = arena.alloc(Node::Nil);
        let leaf = Expr::Span(Span {
            l: point,
            r: point,
            c: empty,
        });
        let session = Unfolding::new(
            arena,
            vec![
                Expr::Call(1),
                Expr::Call(2),
                Expr::Call(3),
                Expr::Call(4),
                leaf,
            ],
        );
        let Init::Ready(state) = ScheduledSearch::start(
            session,
            Expr::Call(0),
            Policy::Planned(0),
            PreviewMode::Paused,
        ) else {
            panic!("well-formed scheduled query");
        };
        state
    }

    fn snapshot(key_capacity: usize) -> SnapshotJoin {
        let mut producer = ProducerStore::new(vec![1, 1], 2, 8, 0).unwrap();
        producer.publish(0, 0).unwrap();
        producer.publish(1, 1).unwrap();
        let Start::Ready(snapshot) = SnapshotJoin::start(
            producer,
            Prefix {
                producer: 0,
                limit: 1,
            },
            Prefix {
                producer: 1,
                limit: 1,
            },
            key_capacity,
        ) else {
            panic!("valid snapshot prefixes");
        };
        snapshot
    }

    fn depths(trace: Trace) -> (Vec<usize>, bool) {
        let mut trace = trace;
        let mut depths = Vec::new();
        loop {
            match trace {
                Trace::Emission { depth, tail, .. } => {
                    depths.push(depth);
                    trace = *tail;
                }
                Trace::Complete { depth, .. } => {
                    depths.push(depth);
                    return (depths, true);
                }
                Trace::DepthLimit { .. } | Trace::SlotLimit(_) | Trace::FuelLimit(_) => {
                    return (depths, false);
                }
            }
        }
    }

    fn spare_events(mut spare: SpareReports) -> Vec<SnapshotStep> {
        let mut events = Vec::new();
        while let SpareReports::Observed(event, tail) = spare {
            events.push(event);
            spare = *tail;
        }
        events
    }

    #[test]
    fn spare_work_is_independent_of_required_reports() {
        let out = observe(required(), snapshot(2), 32);
        let trace = depths(out.protected);
        assert!(trace.1);
        assert_eq!(
            trace,
            depths(required_schedule_trace::observe(required(), 32))
        );
        let events = spare_events(out.spare);
        assert_eq!(
            events[..3],
            [
                SnapshotStep::IndexRight,
                SnapshotStep::ReadLeft,
                SnapshotStep::Match(Candidate { left: 0, right: 1 })
            ]
        );
        assert!(events[3..]
            .iter()
            .all(|event| *event == SnapshotStep::CompleteSnapshot));
    }

    #[test]
    fn a_blocked_snapshot_cannot_postpone_required_completion() {
        let out = observe(required(), snapshot(0), 32);
        let events = spare_events(out.spare);
        assert!(!events.is_empty());
        assert!(events.iter().all(|event| *event == SnapshotStep::KeyLimit));
        assert_eq!(
            depths(out.protected),
            depths(required_schedule_trace::observe(required(), 32))
        );
    }

    #[test]
    fn fuel_limit_keeps_both_continuations() {
        let out = observe(required(), snapshot(2), 2);
        assert_eq!(spare_events(out.spare), vec![SnapshotStep::IndexRight]);
        let Trace::Emission { depth: 0, tail, .. } = out.protected else {
            panic!("one protected visit");
        };
        let Trace::FuelLimit(search) = *tail else {
            panic!("resumable slot boundary");
        };
        let resumed = observe(search, out.snapshot, 2);
        assert_eq!(spare_events(resumed.spare), vec![SnapshotStep::ReadLeft]);
        let Trace::Emission { depth: 1, .. } = resumed.protected else {
            panic!("the protected continuation must keep its depth");
        };
    }
}
