//! Observe a finite prefix of the protected native scheduler.

use crate::{
    eval::{Answers, Unfolding},
    required_schedule::{ScheduledSearch, Slot},
};

/// In source order, the required rounds observed within this slot budget.
pub enum Trace {
    Emission {
        depth: usize,
        answers: Answers,
        tail: Box<Trace>,
    },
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
    SlotLimit(ScheduledSearch),
    FuelLimit(ScheduledSearch),
}

/// Speculative ticks spend slots but do not add required observations.
pub fn observe(search: ScheduledSearch, slots: usize) -> Trace {
    if slots == 0 {
        return Trace::FuelLimit(search);
    }
    match search.tick() {
        Slot::Speculated(next) => observe(next, slots - 1),
        Slot::Emitted {
            depth,
            answers,
            next,
        } => Trace::Emission {
            depth,
            answers,
            tail: Box::new(observe(next, slots - 1)),
        },
        Slot::Complete {
            depth,
            answers,
            unfolding,
        } => Trace::Complete {
            depth,
            answers,
            unfolding,
        },
        Slot::DepthLimit {
            depth,
            answers,
            unfolding,
        } => Trace::DepthLimit {
            depth,
            answers,
            unfolding,
        },
        Slot::SlotLimit(state) => Trace::SlotLimit(state),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::Expr,
        required_schedule::{Init, Policy, PreviewMode, ScheduledConfig},
        span::Span,
        store::{Node, Store},
    };

    fn nested(policy: Policy) -> ScheduledSearch {
        let mut arena = Store::new();
        let point = arena.alloc(Node::Sym(3));
        let empty = arena.alloc(Node::Nil);
        let body = Expr::Span(Span {
            l: point,
            r: point,
            c: empty,
        });
        let session = Unfolding::new(arena, vec![Expr::Call(1), body]);
        let Init::Ready(state) = ScheduledSearch::start(
            session,
            Expr::Call(0),
            policy,
            PreviewMode::Paused,
        ) else {
            panic!("valid nested query");
        };
        state
    }

    #[test]
    fn fuel_limit_retains_search_at_the_same_observation_position() {
        let Trace::Emission { depth, tail, .. } = observe(nested(Policy::Planned(0)), 2) else {
            panic!("two slots give one required report");
        };
        assert_eq!(depth, 0);
        let Trace::FuelLimit(state) = *tail else {
            panic!("the incomplete search must remain resumable");
        };
        let Trace::Emission { depth, .. } = observe(state, 1) else {
            panic!("the next reserved slot must continue required search");
        };
        assert_eq!(depth, 1);
    }

    #[test]
    fn observe_delivers_nested_completion_with_paused_preview() {
        let config = ScheduledConfig {
            sorts: Vec::new(),
            root_fuel: 8,
            pair_capacity: 0,
            boolean: None,
            word: None,
        };
        let policy = Policy::Optimized(config);
        let mut trace = observe(nested(policy), 8);
        let mut next_depth = 0;
        loop {
            match trace {
                Trace::Emission { depth, tail, .. } => {
                    assert_eq!(depth, next_depth);
                    next_depth += 1;
                    trace = *tail;
                }
                Trace::Complete { depth, answers, .. } => {
                    assert_eq!(depth, next_depth);
                    assert!(matches!(answers, Answers::Cons(..)));
                    assert!(depth > 0);
                    break;
                }
                _ => panic!("the nested query must complete"),
            }
        }
    }
}
