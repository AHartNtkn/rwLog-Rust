//! Two private source search policies with protected slots and optional advice.

use crate::{
    eval::{Answers, Expr, Unfolding},
    portfolio,
    required_schedule::Policy,
    search::{Search, SearchInit, SearchStep},
};

#[derive(Clone, Copy)]
pub enum Side {
    Required,
    Alternative,
}

struct Lane {
    search: Search,
    policy: Policy,
}

pub struct CompetingSearch {
    required: Option<Lane>,
    alternative: Option<Lane>,
    slot: usize,
}

pub enum Init {
    Ready(CompetingSearch),
    Invalid(Unfolding),
}

pub enum LinearizedInit {
    /// `changed` reports whether the alternative compiled the selected definition.
    Ready {
        changed: bool,
        cursor: CompetingSearch,
    },
    Invalid(Unfolding),
}

pub enum Turn {
    Emitted {
        side: Side,
        depth: usize,
        answers: Answers,
        next: CompetingSearch,
    },
    /// An exact final report for the common source query.
    Complete {
        side: Side,
        depth: usize,
        answers: Answers,
        unfolding: Unfolding,
        remaining: CompetingSearch,
    },
    /// Only this policy hit its depth limit. The other can still complete.
    DepthLimit {
        side: Side,
        depth: usize,
        answers: Answers,
        unfolding: Unfolding,
        next: CompetingSearch,
    },
    Idle {
        side: Side,
        next: CompetingSearch,
    },
    Exhausted(CompetingSearch),
    SlotLimit(CompetingSearch),
}

pub struct Tick {
    pub selection_checks: usize,
    pub turn: Turn,
}

fn select(slot: usize, advice: Side) -> (Side, usize) {
    let (owner, checks) = portfolio::select(slot);
    let side = match owner {
        0 => Side::Required,
        1 => Side::Alternative,
        _ => advice,
    };
    (side, checks)
}

fn place(side: Side, selected: Option<Lane>, other: Option<Lane>, slot: usize) -> CompetingSearch {
    let (required, alternative) = match side {
        Side::Required => (selected, other),
        Side::Alternative => (other, selected),
    };
    CompetingSearch {
        required,
        alternative,
        slot,
    }
}

fn run_lane(side: Side, selected: Option<Lane>, other: Option<Lane>, slot: usize) -> Turn {
    let Some(Lane { search, policy }) = selected else {
        return Turn::Idle {
            side,
            next: place(side, None, other, slot),
        };
    };
    match policy.advance(search) {
        SearchStep::Emitted {
            depth,
            answers,
            next,
        } => Turn::Emitted {
            side,
            depth,
            answers,
            next: place(
                side,
                Some(Lane {
                    search: next,
                    policy,
                }),
                other,
                slot,
            ),
        },
        SearchStep::Complete {
            depth,
            answers,
            unfolding,
        } => Turn::Complete {
            side,
            depth,
            answers,
            unfolding,
            remaining: place(side, None, other, slot),
        },
        SearchStep::DepthLimit {
            depth,
            answers,
            unfolding,
        } => Turn::DepthLimit {
            side,
            depth,
            answers,
            unfolding,
            next: place(side, None, other, slot),
        },
    }
}

impl CompetingSearch {
    /// Check the source once and start two private cursors from that snapshot.
    pub fn start(unfolding: Unfolding, query: Expr, required: Policy, alternative: Policy) -> Init {
        let cursor = match Search::new_checked(unfolding, query) {
            SearchInit::Ready(cursor) => cursor,
            SearchInit::Invalid(unfolding) => return Init::Invalid(unfolding),
        };
        let other = cursor.fork_source();
        Init::Ready(Self {
            required: Some(Lane {
                search: cursor,
                policy: required,
            }),
            alternative: Some(Lane {
                search: other,
                policy: alternative,
            }),
            slot: 0,
        })
    }

    /// Check the original source, then try to linearize one definition in the
    /// alternative's private copy. The required cursor uses the original source.
    pub fn start_linearized(
        unfolding: Unfolding,
        query: Expr,
        required: Policy,
        alternative: Policy,
        index: usize,
    ) -> LinearizedInit {
        let cursor = match Search::new_checked(unfolding, query) {
            SearchInit::Ready(cursor) => cursor,
            SearchInit::Invalid(unfolding) => return LinearizedInit::Invalid(unfolding),
        };
        let (changed, other) = cursor.fork_linearized(index);
        LinearizedInit::Ready {
            changed,
            cursor: Self {
                required: Some(Lane {
                    search: cursor,
                    policy: required,
                }),
                alternative: Some(Lane {
                    search: other,
                    policy: alternative,
                }),
                slot: 0,
            },
        }
    }

    fn exhausted(&self) -> bool {
        self.required.is_none() && self.alternative.is_none()
    }

    fn run_selected(self, side: Side, slot: usize) -> Turn {
        match side {
            Side::Required => run_lane(side, self.required, self.alternative, slot),
            Side::Alternative => run_lane(side, self.alternative, self.required, slot),
        }
    }

    /// Give the checked selected policy one step. Advice only owns spare slots.
    pub fn tick(self, advice: Side) -> Tick {
        if self.slot == usize::MAX {
            return Tick {
                selection_checks: 0,
                turn: Turn::SlotLimit(self),
            };
        }
        if self.exhausted() {
            return Tick {
                selection_checks: 0,
                turn: Turn::Exhausted(self),
            };
        }
        let (side, selection_checks) = select(self.slot, advice);
        let slot = self.slot + 1;
        Tick {
            selection_checks,
            turn: self.run_selected(side, slot),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        span::Span,
        store::{Node, Store},
    };

    fn start(length: usize) -> CompetingSearch {
        let mut arena = Store::new();
        let atom = arena.alloc(Node::Sym(0));
        let nil = arena.alloc(Node::Nil);
        let mut definitions = Vec::new();
        for index in 0..length {
            definitions.push(Expr::Call(index + 1));
        }
        definitions.push(Expr::Span(Span {
            l: atom,
            r: atom,
            c: nil,
        }));
        let source = Unfolding::new(arena, definitions);
        let Init::Ready(cursor) = CompetingSearch::start(
            source,
            Expr::Call(0),
            Policy::Planned(0),
            Policy::Planned(1),
        ) else {
            panic!("the source is a valid productive alias chain");
        };
        cursor
    }

    fn start_closure(index: usize) -> LinearizedInit {
        let mut arena = Store::new();
        let nil = arena.alloc(Node::Nil);
        let mut seed = Expr::Zero;
        let mut left = arena.alloc(Node::Sym(0));
        for name in 1..=5 {
            let right = arena.alloc(Node::Sym(name));
            let edge = Expr::Span(Span {
                l: left,
                r: right,
                c: nil,
            });
            seed = Expr::Or(Box::new(edge), Box::new(seed));
            left = right;
        }
        let both = Expr::Seq(Box::new(Expr::Call(0)), Box::new(Expr::Call(0)));
        let binary = Expr::Or(Box::new(Expr::Call(1)), Box::new(both));
        CompetingSearch::start_linearized(
            Unfolding::new(arena, vec![binary, seed]),
            Expr::Call(0),
            Policy::Planned(0),
            Policy::Planned(0),
            index,
        )
    }

    #[test]
    fn the_linearized_alternative_keeps_its_own_round_sequence() {
        let LinearizedInit::Ready {
            changed: true,
            mut cursor,
        } = start_closure(0)
        else {
            panic!("the shared seed supports checked closure linearization");
        };
        let mut original = None;
        let mut compiled = None;
        for _ in 0..10 {
            let Turn::Emitted {
                side,
                depth,
                mut answers,
                next,
            } = cursor.tick(Side::Alternative).turn
            else {
                panic!("both recursive closures remain open at these depths");
            };
            if depth == 4 {
                let mut count = 0;
                while let Answers::Cons(_, rest) = answers {
                    count += 1;
                    answers = *rest;
                }
                match side {
                    Side::Required => original = Some(count),
                    Side::Alternative => compiled = Some(count),
                }
            }
            cursor = next;
        }
        let (Some(original), Some(compiled)) = (original, compiled) else {
            panic!("both policies must visit depth four");
        };
        assert!(original > compiled && compiled > 5);
    }

    #[test]
    fn an_inapplicable_edit_leaves_both_lanes_available() {
        let LinearizedInit::Ready {
            changed: false,
            cursor,
        } = start_closure(2)
        else {
            panic!("an absent edit target declines the optional compilation");
        };
        let Turn::Emitted {
            side: Side::Required,
            depth: 0,
            next,
            ..
        } = cursor.tick(Side::Alternative).turn
        else {
            panic!("the required source round remains available");
        };
        assert!(matches!(
            next.tick(Side::Required).turn,
            Turn::Emitted {
                side: Side::Alternative,
                depth: 0,
                ..
            }
        ));
    }

    #[test]
    fn forced_slots_ignore_advice_and_preserve_each_depth_sequence() {
        for length in 3..8 {
            let Turn::Emitted {
                side: Side::Required,
                depth: 0,
                next,
                ..
            } = start(length).tick(Side::Alternative).turn
            else {
                panic!("slot zero is required");
            };
            let Turn::Emitted {
                side: Side::Alternative,
                depth: 0,
                next,
                ..
            } = next.tick(Side::Required).turn
            else {
                panic!("slot one is alternative");
            };
            let Turn::Emitted {
                side: Side::Required,
                depth: 1,
                next,
                ..
            } = next.tick(Side::Alternative).turn
            else {
                panic!("slot two is required");
            };
            assert!(matches!(
                next.tick(Side::Alternative).turn,
                Turn::Emitted {
                    side: Side::Alternative,
                    depth: 1,
                    ..
                }
            ));
        }
    }

    #[test]
    fn protected_visits_complete_with_the_shared_source_answer() {
        let mut cursor = start(2);
        for _ in 0..16 {
            match cursor.tick(Side::Alternative).turn {
                Turn::Emitted { next, .. } => cursor = next,
                Turn::Complete {
                    depth: 3,
                    answers: Answers::Cons(..),
                    ..
                } => return,
                _ => panic!("a live policy must eventually return the seed"),
            }
        }
        panic!("protected visits must complete the nested source chain");
    }

    #[test]
    fn an_alternative_plan_can_finish_without_advancing_the_required_cursor() {
        let mut arena = Store::new();
        let x = arena.alloc(Node::Sym(0));
        let y = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let span = |l, r| Expr::Span(Span { l, r, c: nil });
        let edges = Expr::Or(Box::new(span(x, y)), Box::new(span(y, x)));
        let recurrence = Expr::Seq(Box::new(Expr::Call(0)), Box::new(edges));
        let body = Expr::Or(Box::new(span(x, x)), Box::new(recurrence));
        let Init::Ready(cursor) = CompetingSearch::start(
            Unfolding::new(arena, vec![body]),
            Expr::Call(0),
            Policy::Planned(0),
            Policy::Planned(4),
        ) else {
            panic!("the transitive closure is structurally valid");
        };
        let Turn::Emitted {
            side: Side::Required,
            depth: 0,
            next,
            ..
        } = cursor.tick(Side::Alternative).turn
        else {
            panic!("the insufficient required plan leaves the query open");
        };
        let Turn::Complete {
            side: Side::Alternative,
            depth: 0,
            answers: Answers::Cons(_, tail),
            remaining,
            ..
        } = next.tick(Side::Required).turn
        else {
            panic!("the alternative plan closes on its reserved slot");
        };
        assert!(matches!(*tail, Answers::Cons(..)));
        assert!(matches!(
            remaining.tick(Side::Alternative).turn,
            Turn::Emitted {
                side: Side::Required,
                depth: 1,
                ..
            }
        ));
    }

    #[test]
    fn exhausted_and_slot_limit_are_separate_from_completion() {
        let mut cursor = start(1);
        cursor.required = None;
        cursor.alternative = None;
        assert!(matches!(
            cursor.tick(Side::Alternative).turn,
            Turn::Exhausted(_)
        ));
        let mut cursor = start(1);
        cursor.slot = usize::MAX;
        assert!(matches!(
            cursor.tick(Side::Required).turn,
            Turn::SlotLimit(_)
        ));
    }
}
