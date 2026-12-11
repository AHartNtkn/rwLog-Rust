//! Bounded source-facing startup and two views of one canonical execution.

use crate::{
    competing_search::{self, CompetingSearch, Side, Tick, Turn},
    converse_schedule::{self, Batch, Orientation, View},
    eval::{Answers, Expr, Unfolding},
    required_schedule::{self, Policy, PreviewMode, ScheduledSearch},
    required_schedule_trace::Trace,
};

fn opposite(orientation: &Orientation) -> Orientation {
    match orientation {
        Orientation::Forward => Orientation::Converse,
        Orientation::Converse => Orientation::Forward,
    }
}

fn scan(query: &Expr, remaining: usize) -> Option<(usize, Orientation)> {
    match query {
        Expr::Conv(child) => {
            if remaining == 0 {
                return None;
            }
            match scan(child, remaining - 1) {
                Some((count, facing)) => Some((count + 1, opposite(&facing))),
                None => None,
            }
        }
        _ => Some((0, Orientation::Forward)),
    }
}

fn peel(query: Expr, count: usize) -> Expr {
    if count == 0 {
        return query;
    }
    match query {
        Expr::Conv(child) => peel(*child, count - 1),
        other => other,
    }
}

pub enum Prepared {
    Ready(Expr, Orientation, usize),
    /// The original expression is returned, with the number of wrappers scanned.
    Cap(Expr, usize),
}

/// Count leading converse constructors before consuming any of them. On
/// success each counted wrapper is also peeled. On refusal the original input
/// remains available and no wrapper has been peeled.
pub fn prepare(query: Expr, cap: usize) -> Prepared {
    match scan(&query, cap) {
        Some((count, facing)) => Prepared::Ready(peel(query, count), facing, count),
        None => Prepared::Cap(query, cap),
    }
}

pub struct Scheduled {
    pub cursor: ScheduledSearch,
    pub facing: Orientation,
    pub stripped: usize,
}

pub enum ScheduledInit {
    Ready(Scheduled),
    Invalid(Unfolding, Orientation, usize),
    Cap(Unfolding, Expr, Policy, PreviewMode, usize),
}

/// Validate and schedule the canonical expression. A refused orientation
/// scan returns the untouched source and the startup parameters for retry.
pub fn start_scheduled(
    source: Unfolding,
    query: Expr,
    policy: Policy,
    mode: PreviewMode,
    cap: usize,
) -> ScheduledInit {
    match prepare(query, cap) {
        Prepared::Cap(query, scanned) => ScheduledInit::Cap(source, query, policy, mode, scanned),
        Prepared::Ready(canonical, facing, stripped) => {
            match ScheduledSearch::start(source, canonical, policy, mode) {
                required_schedule::Init::Ready(cursor) => ScheduledInit::Ready(Scheduled {
                    cursor,
                    facing,
                    stripped,
                }),
                required_schedule::Init::Invalid(snapshot) => {
                    ScheduledInit::Invalid(snapshot, facing, stripped)
                }
            }
        }
    }
}

impl Scheduled {
    /// Run one canonical batch and return the requested and opposite views.
    pub fn observe(self, slots: usize) -> (Trace, View, View) {
        let batch = Batch::run(self.cursor, slots);
        let mirrored = opposite(&self.facing);
        let shown = batch.read(self.facing);
        let reverse = batch.read(mirrored);
        (batch.into_trace(), shown, reverse)
    }
}

pub struct Live {
    pub cursor: CompetingSearch,
    pub facing: Orientation,
    pub stripped: usize,
}

pub enum LiveInit {
    Ready(Live),
    Invalid(Unfolding, Orientation, usize),
    Cap(Unfolding, Expr, Policy, Policy, usize),
}

/// Start both private lanes on the same canonical source query.
pub fn start_live(
    source: Unfolding,
    query: Expr,
    required: Policy,
    alternative: Policy,
    cap: usize,
) -> LiveInit {
    match prepare(query, cap) {
        Prepared::Cap(query, scanned) => {
            LiveInit::Cap(source, query, required, alternative, scanned)
        }
        Prepared::Ready(canonical, facing, stripped) => {
            match CompetingSearch::start(source, canonical, required, alternative) {
                competing_search::Init::Ready(cursor) => LiveInit::Ready(Live {
                    cursor,
                    facing,
                    stripped,
                }),
                competing_search::Init::Invalid(snapshot) => {
                    LiveInit::Invalid(snapshot, facing, stripped)
                }
            }
        }
    }
}

/// Observing a turn leaves the canonical continuation available in the raw tick.
pub enum LiveView {
    Emitted(Side, usize, Answers),
    Complete(Side, usize, Answers),
    DepthLimit(Side, usize, Answers),
    Idle(Side),
    Exhausted,
    SlotLimit,
}

fn read_turn(turn: &Turn, facing: &Orientation) -> LiveView {
    match turn {
        Turn::Emitted {
            side,
            depth,
            answers,
            ..
        } => LiveView::Emitted(
            *side,
            *depth,
            converse_schedule::read_answers(answers, facing),
        ),
        Turn::Complete {
            side,
            depth,
            answers,
            ..
        } => LiveView::Complete(
            *side,
            *depth,
            converse_schedule::read_answers(answers, facing),
        ),
        Turn::DepthLimit {
            side,
            depth,
            answers,
            ..
        } => LiveView::DepthLimit(
            *side,
            *depth,
            converse_schedule::read_answers(answers, facing),
        ),
        Turn::Idle { side, .. } => LiveView::Idle(*side),
        Turn::Exhausted(_) => LiveView::Exhausted,
        Turn::SlotLimit(_) => LiveView::SlotLimit,
    }
}

/// Publish both views of the exact same native tick. Advice is canonical: it
/// selects a lane before either requested orientation is inspected.
pub fn observe_live(
    cursor: CompetingSearch,
    advice: Side,
    facing: Orientation,
) -> (Tick, LiveView, LiveView) {
    let tick = cursor.tick(advice);
    let first = read_turn(&tick.turn, &facing);
    let second = read_turn(&tick.turn, &opposite(&facing));
    (tick, first, second)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        span::Span,
        store::{Node, Store},
    };

    fn conv(expr: Expr) -> Expr {
        Expr::Conv(Box::new(expr))
    }

    fn assert_ground(span: Span, source: &mut Unfolding, left: u32, right: u32) {
        assert!(matches!(source.inspect(span.l), Some(Node::Sym(value)) if value == left));
        assert!(matches!(source.inspect(span.r), Some(Node::Sym(value)) if value == right));
        assert!(matches!(source.inspect(span.c), Some(Node::Nil)));
    }

    #[test]
    fn bounded_scan_retains_original_on_refusal() {
        let Prepared::Cap(original, 1) = prepare(conv(conv(Expr::Call(0))), 1) else {
            panic!("the second leading converse should require one more unit");
        };
        assert!(matches!(
            prepare(original, 2),
            Prepared::Ready(Expr::Call(0), Orientation::Forward, 2)
        ));
        assert!(matches!(
            prepare(Expr::Zero, 0),
            Prepared::Ready(Expr::Zero, Orientation::Forward, 0)
        ));
    }

    #[test]
    fn scheduled_start_and_its_converse_share_batch_answers() {
        let mut arena = Store::new();
        let left = arena.alloc(Node::Sym(30));
        let right = arena.alloc(Node::Sym(31));
        let nil = arena.alloc(Node::Nil);
        let source = Unfolding::new(
            arena,
            vec![Expr::Span(Span {
                l: left,
                r: right,
                c: nil,
            })],
        );
        let ScheduledInit::Ready(start) = start_scheduled(
            source,
            conv(Expr::Call(0)),
            Policy::Planned(0),
            PreviewMode::Paused,
            1,
        ) else {
            panic!("the bounded source should validate after stripping");
        };
        assert_eq!(start.stripped, 1);
        let (trace, first, second) = start.observe(4);
        let Trace::Emission { tail, .. } = trace else {
            panic!("the shared trace should retain depth zero");
        };
        let Trace::Complete { mut unfolding, .. } = *tail else {
            panic!("the shared trace should retain its final arena");
        };
        let View::Emission { tail: first, .. } = first else {
            panic!("expected depth zero");
        };
        let View::Emission { tail: second, .. } = second else {
            panic!("expected matching depth zero");
        };
        let View::Complete {
            answers: Answers::Cons(reversed, _),
            ..
        } = *first
        else {
            panic!("expected completed converse");
        };
        let View::Complete {
            answers: Answers::Cons(original, _),
            ..
        } = *second
        else {
            panic!("expected completed opposite");
        };
        assert_ground(reversed, &mut unfolding, 31, 30);
        assert_ground(original, &mut unfolding, 30, 31);
    }

    #[test]
    fn live_start_preserves_facing_and_transports_the_same_native_tick() {
        let mut arena = Store::new();
        let left = arena.alloc(Node::Sym(30));
        let right = arena.alloc(Node::Sym(31));
        let nil = arena.alloc(Node::Nil);
        let source = Unfolding::new(arena, vec![]);
        let query = conv(Expr::Span(Span {
            l: left,
            r: right,
            c: nil,
        }));
        let LiveInit::Cap(source, query, required, alternative, 0) =
            start_live(source, query, Policy::Planned(0), Policy::Planned(0), 0)
        else {
            panic!("the cap must preserve the original live request");
        };
        let LiveInit::Ready(start) = start_live(source, query, required, alternative, 1) else {
            panic!("retry may start after a bounded scan");
        };
        let (tick, first, second) = observe_live(start.cursor, Side::Alternative, start.facing);
        let Turn::Complete {
            side: Side::Required,
            depth: 0,
            mut unfolding,
            ..
        } = tick.turn
        else {
            panic!("the initial required slot is protected");
        };
        let LiveView::Complete(Side::Required, 0, Answers::Cons(reverse, _)) = first else {
            panic!("expected the requested completion");
        };
        let LiveView::Complete(Side::Required, 0, Answers::Cons(forward, _)) = second else {
            panic!("expected the opposite completion");
        };
        assert_ground(reverse, &mut unfolding, 31, 30);
        assert_ground(forward, &mut unfolding, 30, 31);
    }
}
