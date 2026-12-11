//! A resumable driver for depth-bounded symbolic rounds.

use crate::{eval::{append, Answers, Expr, Unfolding}, store::{Node, TermId}};

/// One immutable query and the unfolding cache of its program snapshot.
pub struct Search {
    unfolding: Unfolding,
    query: Expr,
    depth: usize,
    flags: Vec<bool>,
}

/// The observation from evaluating one depth of a search.
/// Every variant emits its answers, including a complete final report.
pub enum SearchStep {
    /// The current round is open. Its answer list can repeat earlier answers.
    Emitted {
        depth: usize,
        answers: Answers,
        next: Search,
    },
    /// An emission that also gives the exact final report for the query.
    Complete {
        depth: usize,
        answers: Answers,
        unfolding: Unfolding,
    },
    /// The last representable depth is open. The answers are partial.
    DepthLimit {
        depth: usize,
        answers: Answers,
        unfolding: Unfolding,
    },
}

fn finish_round(
    unfolding: Unfolding,
    query: Expr,
    depth: usize,
    flags: Vec<bool>,
    answers: Answers,
    closed: bool,
) -> SearchStep {
    if closed {
        SearchStep::Complete {
            depth,
            answers,
            unfolding,
        }
    } else if depth == usize::MAX {
        SearchStep::DepthLimit {
            depth,
            answers,
            unfolding,
        }
    } else {
        SearchStep::Emitted {
            depth,
            answers,
            next: Search {
                unfolding,
                query,
                depth: depth + 1,
                flags,
            },
        }
    }
}

impl Search {
    pub fn new(unfolding: Unfolding, query: Expr) -> Self {
        let flags = unfolding.infer_productivity();
        Self {
            unfolding,
            query,
            depth: 0,
            flags,
        }
    }

    /// Try the inferred productivity certificate, then evaluate if needed.
    pub fn advance(self) -> SearchStep {
        let Self {
            unfolding,
            query,
            depth,
            flags,
        } = self;
        let ((answers, closed), unfolding) = unfolding.evaluate_certified(depth, &query, &flags);
        finish_round(unfolding, query, depth, flags, answers, closed)
    }

    /// Also service the pinned normalization round when unfolding is open.
    pub fn advance_pinned(self) -> SearchStep {
        let Self { unfolding, query, depth, flags } = self;
        let ((answers, closed), unfolding) = unfolding.evaluate_certified(depth, &query, &flags);
        if closed {
            return finish_round(unfolding, query, depth, flags, answers, true);
        }
        let ((pinned, closed), unfolding) = unfolding.evaluate_epoch(depth, &query);
        let report = if closed { pinned } else { append(answers, pinned) };
        finish_round(unfolding, query, depth, flags, report, closed)
    }

    /// Read a term from this continuation's arena, including emitted spans.
    pub fn inspect(&mut self, term: TermId) -> Option<Node> {
        self.unfolding.inspect(term)
    }

    /// Try caller-supplied flags for this round. The continuation keeps
    /// the inferred flags for later calls to `advance`.
    pub fn advance_certified(self, supplied: &[bool]) -> SearchStep {
        let Self {
            unfolding,
            query,
            depth,
            flags,
        } = self;
        let ((answers, closed), unfolding) = unfolding.evaluate_certified(depth, &query, supplied);
        finish_round(unfolding, query, depth, flags, answers, closed)
    }

    /// Recover the cached unfolding session when giving up this continuation.
    pub fn into_unfolding(self) -> Unfolding {
        self.unfolding
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        span::Span,
        store::{Node, Store},
    };

    #[test]
    fn starts_at_zero_and_resumes_until_the_exact_final_round() {
        let mut arena = Store::new();
        let x = arena.alloc(Node::Sym(1));
        let y = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let definitions = vec![Expr::Call(1), Expr::Span(Span { l: x, r: y, c: nil })];
        let mut search = Search::new(Unfolding::new(arena, definitions), Expr::Call(0));

        for expected_depth in [0, 1] {
            let SearchStep::Emitted {
                depth,
                answers,
                next,
            } = search.advance()
            else {
                panic!("calls are still pending");
            };
            assert_eq!(depth, expected_depth);
            assert!(matches!(answers, Answers::Nil));
            search = next;
        }

        let SearchStep::Complete {
            depth,
            answers,
            unfolding,
        } = search.advance()
        else {
            panic!("the two calls are now unfolded");
        };
        assert_eq!(depth, 2);
        let Answers::Cons(answer, rest) = answers else {
            panic!("the final report should contain the span");
        };
        assert!(matches!(*rest, Answers::Nil));
        let mut arena = unfolding.into_arena();
        assert!(arena.same(answer.l, x));
        assert!(arena.same(answer.r, y));
        assert!(arena.same(answer.c, nil));
    }

    #[test]
    fn open_rounds_can_emit_answers_and_preserve_the_continuation() {
        let mut arena = Store::new();
        let z = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let seed = Span { l: z, r: z, c: nil };
        let definitions = vec![Expr::Or(
            Box::new(Expr::Span(seed)),
            Box::new(Expr::Call(0)),
        )];
        let mut search = Search::new(Unfolding::new(arena, definitions), Expr::Call(0));

        for expected_depth in 0..=3 {
            let SearchStep::Emitted {
                depth,
                mut answers,
                next,
            } = search.advance()
            else {
                panic!("the recursive call is still pending");
            };
            assert_eq!(depth, expected_depth);
            for _ in 0..depth {
                let Answers::Cons(_, rest) = answers else {
                    panic!("the round should retain a span from each unfolded call");
                };
                answers = *rest;
            }
            assert!(matches!(answers, Answers::Nil));
            search = next;
        }

        let _ = search.into_unfolding();
    }

    #[test]
    fn a_certificate_closes_an_empty_query_but_an_inconclusive_check_resumes() {
        let definitions = vec![Expr::Call(0)];
        let search = Search::new(Unfolding::new(Store::new(), definitions), Expr::Call(0));
        let SearchStep::Emitted {
            depth: 0,
            answers: Answers::Nil,
            next,
        } = search.advance_certified(&[])
        else {
            panic!("a mismatched certificate leaves the first round open");
        };
        assert!(matches!(
            next.advance_certified(&[false]),
            SearchStep::Complete {
                depth: 1,
                answers: Answers::Nil,
                ..
            }
        ));
    }

    #[test]
    fn default_advance_completes_an_unseeded_cycle_at_depth_zero() {
        let definitions = vec![Expr::Call(1), Expr::Call(0)];
        let search = Search::new(Unfolding::new(Store::new(), definitions), Expr::Call(0));
        assert!(matches!(
            search.advance(),
            SearchStep::Complete {
                depth: 0,
                answers: Answers::Nil,
                ..
            }
        ));
    }

    #[test]
    fn default_advance_uses_inferred_flags_after_an_explicit_override() {
        let definitions = vec![Expr::Call(1), Expr::Call(0)];
        let search = Search::new(Unfolding::new(Store::new(), definitions), Expr::Call(0));
        let SearchStep::Emitted {
            depth: 0,
            answers: Answers::Nil,
            next,
        } = search.advance_certified(&[true, true])
        else {
            panic!("the explicit flags do not certify the cycle as empty");
        };
        assert!(matches!(
            next.advance(),
            SearchStep::Complete {
                depth: 1,
                answers: Answers::Nil,
                ..
            }
        ));
    }

    #[test]
    fn a_depth_limit_keeps_partial_answers_and_does_not_overrule_completion() {
        let mut arena = Store::new();
        let z = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let seed = Span { l: z, r: z, c: nil };
        let cached = Unfolding::new(arena, vec![]);
        let report = Answers::Cons(seed, Box::new(Answers::Nil));
        let SearchStep::DepthLimit {
            depth,
            answers: Answers::Cons(partial, rest),
            unfolding,
        } = finish_round(cached, Expr::Span(seed), usize::MAX, vec![], report, false)
        else {
            panic!("an open maximum depth must report the limit");
        };
        assert_eq!(depth, usize::MAX);
        assert!(matches!(*rest, Answers::Nil));
        assert!(matches!(
            finish_round(
                unfolding,
                Expr::Span(seed),
                usize::MAX,
                vec![],
                Answers::Cons(partial, Box::new(Answers::Nil)),
                true,
            ),
            SearchStep::Complete {
                depth: usize::MAX,
                answers: Answers::Cons(..),
                ..
            }
        ));
    }
}
