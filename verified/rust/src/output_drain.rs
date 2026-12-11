//! Backpressure for whole publication packets from protected competing search.

use crate::{
    competing_search::{CompetingSearch, Side, Tick, Turn},
    eval::Answers,
    store::Store,
};

const MAX_BUFFERED: usize = crate::producer_streams::MAX_SLOTS;

pub enum Kind {
    Emission,
    Complete,
    DepthLimit,
}

/// An owned packet. The retained producer arena keeps every answer handle
/// readable after other rounds, drains, or retirement of the producer.
pub struct Publication {
    pub side: Side,
    pub depth: usize,
    pub kind: Kind,
    pub answers: Answers,
    pub arena: Store,
}

pub enum Stop {
    Complete,
    Exhausted,
    SlotLimit,
}

fn copy_stop(stop: &Stop) -> Stop {
    match stop {
        Stop::Complete => Stop::Complete,
        Stop::Exhausted => Stop::Exhausted,
        Stop::SlotLimit => Stop::SlotLimit,
    }
}

pub enum Service {
    /// The tick was served. Its selector checks are charged separately.
    Advanced(usize),
    /// No tick ran. Drain the pending packets to release the reserved slots.
    Backpressure,
    /// A terminal status and the selector checks of this call. Repeated
    /// observations of the terminal status cost zero selector checks.
    Stopped(Stop, usize),
}

pub struct Buffer {
    cursor: CompetingSearch,
    pending: Vec<Box<Publication>>,
    capacity: usize,
    stop: Option<Stop>,
}

pub enum Start {
    Ready(Buffer),
    CapacityLimit(CompetingSearch),
}

struct Split {
    cursor: CompetingSearch,
    publication: Option<Publication>,
    stop: Option<Stop>,
}

fn split_turn(turn: Turn) -> Split {
    match turn {
        Turn::Emitted {
            side,
            depth,
            answers,
            next,
        } => {
            let publication = match next.copy_answer_arena(side) {
                Some(arena) => Some(Publication {
                    side,
                    depth,
                    kind: Kind::Emission,
                    answers,
                    arena,
                }),
                None => None,
            };
            Split {
                cursor: next,
                publication,
                stop: None,
            }
        }
        Turn::Complete {
            side,
            depth,
            answers,
            unfolding,
            remaining,
        } => Split {
            cursor: remaining,
            publication: Some(Publication {
                side,
                depth,
                kind: Kind::Complete,
                answers,
                arena: unfolding.into_arena(),
            }),
            stop: Some(Stop::Complete),
        },
        Turn::DepthLimit {
            side,
            depth,
            answers,
            unfolding,
            next,
        } => Split {
            cursor: next,
            publication: Some(Publication {
                side,
                depth,
                kind: Kind::DepthLimit,
                answers,
                arena: unfolding.into_arena(),
            }),
            stop: None,
        },
        Turn::Idle { next, .. } => Split {
            cursor: next,
            publication: None,
            stop: None,
        },
        Turn::Exhausted(next) => Split {
            cursor: next,
            publication: None,
            stop: Some(Stop::Exhausted),
        },
        Turn::SlotLimit(next) => Split {
            cursor: next,
            publication: None,
            stop: Some(Stop::SlotLimit),
        },
    }
}

impl Buffer {
    /// Capacity counts pending packets, not the number of spans or term
    /// records in each packet. Pick a positive supported capacity.
    pub fn new(cursor: CompetingSearch, capacity: usize) -> Start {
        if capacity == 0 || capacity > MAX_BUFFERED {
            return Start::CapacityLimit(cursor);
        }
        Start::Ready(Self {
            cursor,
            pending: Vec::new(),
            capacity,
            stop: None,
        })
    }

    /// Serve one native tick only when there is room for its publication.
    /// The first exact complete report remains queued until it is drained.
    pub fn service(mut self, advice: Side) -> (Service, Self) {
        if let Some(stop) = &self.stop {
            return (Service::Stopped(copy_stop(stop), 0), self);
        }
        if self.pending.len() == self.capacity {
            return (Service::Backpressure, self);
        }
        let Tick {
            turn,
            selection_checks,
        } = self.cursor.tick(advice);
        let Split {
            cursor,
            publication,
            stop,
        } = split_turn(turn);
        if let Some(packet) = publication {
            self.pending.push(Box::new(packet));
        }
        let observed = match &stop {
            None => Service::Advanced(selection_checks),
            Some(stop) => Service::Stopped(copy_stop(stop), selection_checks),
        };
        self.cursor = cursor;
        self.stop = stop;
        (observed, self)
    }

    /// Transfer the whole FIFO to the caller. The canonical cursor and its
    /// stopping status remain available in the returned buffer.
    pub fn drain(self) -> (Vec<Box<Publication>>, Self) {
        let Self {
            cursor,
            pending,
            capacity,
            stop,
        } = self;
        (
            pending,
            Self {
                cursor,
                pending: Vec::new(),
                capacity,
                stop,
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        competing_search::Init,
        eval::{Expr, Unfolding},
        required_schedule::Policy,
        span::Span,
        store::Node,
    };

    fn cursor(open_initially: bool) -> CompetingSearch {
        let mut arena = Store::new();
        let left = arena.alloc(Node::Sym(5));
        let right = arena.alloc(Node::Sym(8));
        let nil = arena.alloc(Node::Nil);
        let edge = || {
            Expr::Span(Span {
                l: left,
                r: right,
                c: nil,
            })
        };
        let query = if open_initially {
            Expr::Or(Box::new(edge()), Box::new(Expr::Call(0)))
        } else {
            edge()
        };
        let Init::Ready(state) = CompetingSearch::start(
            Unfolding::new(arena, vec![edge()]),
            query,
            Policy::Planned(0),
            Policy::Planned(0),
        ) else {
            panic!("the source must validate");
        };
        state
    }

    fn assert_visible(packet: &mut Publication) {
        let Answers::Cons(answer, _) = &packet.answers else {
            panic!("the report should retain a ground answer");
        };
        assert!(matches!(packet.arena.inspect(answer.l), Some(Node::Sym(5))));
        assert!(matches!(packet.arena.inspect(answer.r), Some(Node::Sym(8))));
        assert!(matches!(packet.arena.inspect(answer.c), Some(Node::Nil)));
    }

    #[test]
    fn only_draining_releases_a_full_live_buffer() {
        let Start::Ready(buffer) = Buffer::new(cursor(true), 1) else {
            panic!("one packet is a supported capacity");
        };
        let (outcome, buffer) = buffer.service(Side::Alternative);
        assert!(matches!(outcome, Service::Advanced(_)));
        let (outcome, buffer) = buffer.service(Side::Required);
        assert!(matches!(outcome, Service::Backpressure));
        let (mut first, buffer) = buffer.drain();
        assert_eq!(first.len(), 1);
        assert!(matches!(first[0].side, Side::Required));
        assert!(matches!(first[0].kind, Kind::Emission));
        assert_visible(&mut first[0]);
        let (_, buffer) = buffer.service(Side::Required);
        let (mut second, buffer) = buffer.drain();
        assert_eq!(second.len(), 1);
        assert!(matches!(second[0].side, Side::Alternative));
        assert_visible(&mut second[0]);
        let (outcome, buffer) = buffer.service(Side::Alternative);
        assert!(matches!(outcome, Service::Stopped(Stop::Complete, _)));
        let (mut final_report, _) = buffer.drain();
        assert_eq!(final_report.len(), 1);
        assert!(matches!(final_report[0].side, Side::Required));
        assert_eq!(final_report[0].depth, 1);
        assert_visible(&mut final_report[0]);
        assert_visible(&mut first[0]);
    }

    #[test]
    fn terminal_report_stays_queued_until_delivered() {
        let Start::Ready(buffer) = Buffer::new(cursor(false), 1) else {
            panic!("one packet is a supported capacity");
        };
        let (outcome, buffer) = buffer.service(Side::Alternative);
        assert!(matches!(outcome, Service::Stopped(Stop::Complete, _)));
        let (status, buffer) = buffer.service(Side::Alternative);
        assert!(matches!(status, Service::Stopped(Stop::Complete, 0)));
        let (mut reports, buffer) = buffer.drain();
        assert_eq!(reports.len(), 1);
        assert!(matches!(reports[0].kind, Kind::Complete));
        assert_visible(&mut reports[0]);
        let (status, buffer) = buffer.service(Side::Required);
        assert!(matches!(status, Service::Stopped(Stop::Complete, 0)));
        assert!(buffer.drain().0.is_empty());
    }

    #[test]
    fn refused_capacity_returns_the_original_cursor() {
        let Start::CapacityLimit(state) = Buffer::new(cursor(false), 0) else {
            panic!("a zero-capacity buffer cannot admit work");
        };
        assert!(matches!(
            state.tick(Side::Alternative).turn,
            Turn::Complete {
                side: Side::Required,
                depth: 0,
                ..
            }
        ));
    }
}
