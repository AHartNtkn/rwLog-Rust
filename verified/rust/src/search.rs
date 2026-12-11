//! A resumable driver for depth-bounded symbolic rounds.

use crate::{
    eval::{append, Answers, Expr, Unfolding},
    finite_plan::PlanResult,
    finite_source::{Decision as BooleanDecision, Symbols as BooleanSymbols},
    sort_decision::Declaration,
    store::{Node, TermId},
    word_plan::{Decision, WordSymbols},
};

/// One immutable query and the unfolding cache of its program snapshot.
pub struct Search {
    unfolding: Unfolding,
    query: Expr,
    depth: usize,
    flags: Vec<bool>,
}

/// Initializing a structurally checked search either starts a cursor or
/// returns the unfolding snapshot for another query.
pub enum SearchInit {
    Ready(Search),
    Invalid(Unfolding),
}

/// Source symbols and resource limits for a guarded Boolean attempt.
#[derive(Clone, Copy)]
pub struct BooleanConfig {
    pub symbols: BooleanSymbols,
    pub inputs: usize,
    pub gate_capacity: usize,
}

/// A complete empty report or a cursor kept at the same source depth.
pub enum SeedlessObservation {
    Complete {
        depth: usize,
        keys: Vec<usize>,
        unfolding: Unfolding,
    },
    Refused {
        reason: crate::demand_scc::Refusal,
        cursor: Search,
    },
    CapacityLimit(Search),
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

/// A checked exact nonlinear observation or the retained search cursor.
pub enum NonlinearObservation {
    Complete {
        depth: usize,
        answers: Answers,
        unfolding: Unfolding,
    },
    Unsupported(Search),
    CapacityLimit(Search),
    InvalidSource(Search),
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
    /// Try the checked unary source plan for the current query. The same
    /// cursor remains available for ordinary unfolding after a refusal.
    pub fn observe_context(
        &mut self,
        record_limit: usize,
        allowance: usize,
    ) -> crate::context_source::Report {
        self.unfolding
            .observe_context(&self.query, record_limit, allowance)
    }

    pub fn new(unfolding: Unfolding, query: Expr) -> Self {
        let flags = unfolding.infer_productivity();
        Self {
            unfolding,
            query,
            depth: 0,
            flags,
        }
    }

    pub(crate) fn copy_answer_arena(&self) -> crate::store::Store {
        self.unfolding.copy_answer_arena()
    }

    /// Start another policy on this source with independent working state.
    pub(crate) fn fork_source(&self) -> Self {
        Self::new(self.unfolding.fork_source(), crate::eval::copy_expr(&self.query))
    }

    pub(crate) fn fork_linearized(&self, index: usize) -> (bool, Self) {
        let (changed, source) = self.unfolding.fork_linearized(index);
        (changed, Self::new(source, crate::eval::copy_expr(&self.query)))
    }

    pub(crate) fn fork_factored(
        &self,
        index: usize,
        direction: crate::union_factor::Direction,
        node_cap: usize,
    ) -> (crate::union_factor::Report, Self) {
        let (report, source) = self.unfolding.fork_factored(index, direction, node_cap);
        (report, Self::new(source, crate::eval::copy_expr(&self.query)))
    }

    /// Start a search only for structurally valid source definitions and query.
    /// The source sort condition is checked independently.
    pub fn new_checked(unfolding: Unfolding, query: Expr) -> SearchInit {
        let (valid, unfolding) = unfolding.validate_source(&query);
        if valid {
            SearchInit::Ready(Self::new(unfolding, query))
        } else {
            SearchInit::Invalid(unfolding)
        }
    }

    pub(crate) fn capture_failure_source(
        self,
        fuel: usize,
        capacity: usize,
    ) -> (crate::failure_capture::CaptureReport, Self) {
        let Self { unfolding, query, depth, flags } = self;
        let (report, unfolding) = unfolding.capture_failure_source(&query, fuel, capacity);
        (report, Self { unfolding, query, depth, flags })
    }

    pub(crate) fn compare_failure_query(
        self,
        request: &Expr,
        fuel: usize,
    ) -> (crate::source_failures::Compared, Self) {
        let Self { unfolding, query, depth, flags } = self;
        let (comparison, unfolding) = unfolding.compare_failure_query(&query, request, fuel);
        (comparison, Self { unfolding, query, depth, flags })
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

    /// Try finite closure at depth zero with `pair_capacity` fact slots.
    /// Unsupported queries and capacity limits fall back to the pinned search.
    pub fn advance_planned(self, pair_capacity: usize) -> SearchStep {
        if self.depth != 0 {
            return self.advance_pinned();
        }
        let Self { unfolding, query, depth, flags } = self;
        let (result, unfolding) = unfolding.try_finite_plan(&query, pair_capacity);
        match result {
            PlanResult::Complete(answers) => finish_round(unfolding, query, depth, flags, answers, true),
            PlanResult::Unsupported | PlanResult::CapacityLimit => {
                Self { unfolding, query, depth, flags }.advance_pinned()
            }
        }
    }

    /// Report the entire finite binary recursive relation when recognized.
    /// A refusal preserves the query and the current unfolding depth.
    pub fn observe_nonlinear(self, pair_capacity: usize) -> NonlinearObservation {
        let Self { unfolding, query, depth, flags } = self;
        let (valid, unfolding) = unfolding.validate_source(&query);
        if !valid {
            return NonlinearObservation::InvalidSource(Self { unfolding, query, depth, flags });
        }

        let (result, unfolding) = unfolding.try_nonlinear_plan(&query, pair_capacity);
        match result {
            PlanResult::Complete(answers) => NonlinearObservation::Complete {
                depth,
                answers,
                unfolding,
            },
            PlanResult::Unsupported => NonlinearObservation::Unsupported(Self {
                unfolding, query, depth, flags,
            }),
            PlanResult::CapacityLimit => NonlinearObservation::CapacityLimit(Self {
                unfolding, query, depth, flags,
            }),
        }
    }

    /// Try a finite triangle at depth zero using the requested pair slot bound.
    /// A declined triangle follows the finite-closure and pinned search policy.
    pub fn advance_triangle(self, pair_capacity: usize) -> SearchStep {
        if self.depth != 0 {
            return self.advance_planned(pair_capacity);
        }
        let Self { unfolding, query, depth, flags } = self;
        let (result, unfolding) = unfolding.try_triangle_plan(&query, pair_capacity);
        match result {
            PlanResult::Complete(answers) => finish_round(unfolding, query, depth, flags, answers, true),
            PlanResult::Unsupported | PlanResult::CapacityLimit => {
                Self { unfolding, query, depth, flags }.advance_planned(pair_capacity)
            }
        }
    }

    /// Try the indexed ground triangle at depth zero with separate pair and
    /// prefix-record caps. Declines resume the earlier triangle and pinned policy.
    pub fn advance_indexed_triangle(
        self,
        pair_capacity: usize,
        record_capacity: usize,
    ) -> SearchStep {
        use crate::prefix_triangle::Outcome;

        if self.depth != 0 {
            return self.advance_triangle(pair_capacity);
        }
        let Self { unfolding, query, depth, flags } = self;
        let (result, unfolding) = unfolding.try_indexed_triangle(&query, pair_capacity, record_capacity);
        match result {
            Outcome::Complete { answers, .. } => {
                finish_round(unfolding, query, depth, flags, answers, true)
            }
            Outcome::Unsupported | Outcome::CapacityLimit => {
                Self { unfolding, query, depth, flags }.advance_triangle(pair_capacity)
            }
        }
    }

    /// Check for an empty deterministic preimage on the initial round.
    /// An inconclusive or nonempty result takes the pinned search step.
    pub fn advance_preimage(self, config: crate::word_preimage_plan::Config<'_>) -> SearchStep {
        use crate::word_preimage_plan::Decision;

        if self.depth != 0 {
            return self.advance_pinned();
        }
        let Self {
            unfolding,
            query,
            depth,
            flags,
        } = self;
        let (result, unfolding) = unfolding.try_preimage_plan(&query, config);
        match result {
            Decision::DecidedEmpty(true) => {
                finish_round(unfolding, query, depth, flags, Answers::Nil, true)
            }
            Decision::DecidedEmpty(false)
            | Decision::Unsupported
            | Decision::RowLimit
            | Decision::Capacity(_)
            | Decision::WorkLimit => Self {
                unfolding,
                query,
                depth,
                flags,
            }
            .advance_pinned(),
        }
    }

    /// Try the checked binary-word plan at depth zero. An empty product
    /// completes the query while all other results use the planned step.
    pub fn advance_word(self, symbols: WordSymbols, pair_capacity: usize) -> SearchStep {
        if self.depth != 0 {
            return self.advance_planned(pair_capacity);
        }
        let Self { unfolding, query, depth, flags } = self;
        let (decision, unfolding) = unfolding.try_word_plan(&query, symbols, pair_capacity);
        match decision {
            Decision::DecidedEmpty(true) => {
                finish_round(unfolding, query, depth, flags, Answers::Nil, true)
            }
            Decision::DecidedEmpty(false) | Decision::Unsupported | Decision::CapacityLimit => {
                Self { unfolding, query, depth, flags }.advance_planned(pair_capacity)
            }
        }
    }

    /// Refute an incompatible constructor/arity boundary at depth zero.
    /// An inconclusive check continues with word-planned search.
    pub fn advance_root(
        self,
        fuel: usize,
        symbols: WordSymbols,
        pair_capacity: usize,
    ) -> SearchStep {
        if self.depth != 0 {
            return self.advance_word(symbols, pair_capacity);
        }
        let Self { unfolding, query, depth, flags } = self;
        let (rejected, unfolding) = unfolding.try_root_boundary(&query, fuel);
        if rejected {
            finish_round(unfolding, query, depth, flags, Answers::Nil, true)
        } else {
            Self { unfolding, query, depth, flags }.advance_word(symbols, pair_capacity)
        }
    }

    /// Try finite Boolean refutation at depth zero. A witness, an unsupported
    /// shape, or a capacity limit resumes the pinned evaluation.
    pub fn advance_boolean(self, sorts: &[Declaration], config: BooleanConfig) -> SearchStep {
        if self.depth != 0 {
            return self.advance_pinned();
        }
        let Self { unfolding, query, depth, flags } = self;
        let (result, unfolding) = unfolding.try_boolean_plan(
            &query,
            sorts,
            config.symbols,
            config.inputs,
            config.gate_capacity,
        );
        match result {
            BooleanDecision::Refuted => {
                finish_round(unfolding, query, depth, flags, Answers::Nil, true)
            }
            BooleanDecision::Witness(_) | BooleanDecision::Unsupported | BooleanDecision::CapacityLimit => {
                Self { unfolding, query, depth, flags }.advance_pinned()
            }
        }
    }

    /// Run the enabled empty-result checks before finite joins and general
    /// search. All later depths use the required pinned search.
    pub fn advance_optimized(
        self,
        sorts: &[Declaration],
        config: crate::optimization_plan::Config<'_>,
    ) -> SearchStep {
        if self.depth != 0 {
            return self.advance_triangle(config.pair_capacity);
        }
        let Self { unfolding, query, depth, flags } = self;
        let (empty, unfolding) = unfolding.try_optimized_empty(&query, sorts, config);
        if empty {
            finish_round(unfolding, query, depth, flags, Answers::Nil, true)
        } else {
            Self { unfolding, query, depth, flags }.advance_triangle(config.pair_capacity)
        }
    }

    /// Try a demanded alias chain at depth zero, then use the optimized policy.
    /// The pair capacity bounds the dense index; root fuel bounds inspected bodies.
    /// This check does not touch the arena or reduce the fallback allowance.
    pub fn advance_alias(
        self,
        sorts: &[Declaration],
        config: crate::optimization_plan::Config<'_>,
    ) -> SearchStep {
        if self.depth != 0 {
            return self.advance_optimized(sorts, config);
        }
        if self.unfolding.check_demand_alias(&self.query, config.pair_capacity, config.root_fuel) {
            let Self { unfolding, query, depth, flags } = self;
            finish_round(unfolding, query, depth, flags, Answers::Nil, true)
        } else {
            self.advance_optimized(sorts, config)
        }
    }

    /// Check a reachable group before unfolding the query. Every refusal
    /// returns the original cursor and the number of inspected body nodes.
    pub fn observe_seedless(self, capacity: usize, fuel: usize) -> (SeedlessObservation, usize) {
        use crate::demand_scc::Outcome;

        let report = self.unfolding.check_demand_scc(&self.query, capacity, fuel);
        let observation = match report.outcome {
            Outcome::Empty(keys) => SeedlessObservation::Complete {
                depth: self.depth,
                keys,
                unfolding: self.unfolding,
            },
            Outcome::Refused(reason) => SeedlessObservation::Refused {
                reason,
                cursor: self,
            },
            Outcome::CapacityLimit => SeedlessObservation::CapacityLimit(self),
        };
        (observation, report.inspected)
    }

    /// Try the supplied refutation checks in order before optimized search.
    /// The returned count includes the closing attempt. At later depths
    /// the checks are skipped and the count is zero.
    pub fn advance_with_plans(
        self,
        sorts: &[Declaration],
        fallback: crate::optimization_plan::Config<'_>,
        plans: &[crate::optimization_plan::InitialPlan],
    ) -> (SearchStep, usize) {
        if self.depth != 0 {
            return (self.advance_optimized(sorts, fallback), 0);
        }
        let Self { unfolding, query, depth, flags } = self;
        let (empty, attempted, unfolding) = unfolding.run_initial_plans(&query, sorts, plans);
        let event = if empty {
            finish_round(unfolding, query, depth, flags, Answers::Nil, true)
        } else {
            Self { unfolding, query, depth, flags }.advance_optimized(sorts, fallback)
        };
        (event, attempted)
    }

    /// Try a checked atomic-join refutation at depth zero. The returned work
    /// counts source capture and replay against one optional allowance.
    pub fn advance_failure_replay(
        self,
        sorts: &[Declaration],
        config: crate::optimization_plan::Config<'_>,
        fuel: usize,
        entry_capacity: usize,
    ) -> (SearchStep, usize) {
        if self.depth != 0 {
            return (self.advance_optimized(sorts, config), 0);
        }
        let Self { unfolding, query, depth, flags } = self;
        let (checked, unfolding) = unfolding.try_failure_empty(&query, fuel, entry_capacity);
        let event = if checked.empty {
            finish_round(unfolding, query, depth, flags, Answers::Nil, true)
        } else {
            Self { unfolding, query, depth, flags }.advance_optimized(sorts, config)
        };
        (event, checked.charged)
    }

    /// Try the checked Boolean union plan at depth zero and report its
    /// gate and solver work. Only a refutation can finish the query early.
    pub fn advance_boolean_union(
        self,
        config: BooleanConfig,
    ) -> (SearchStep, crate::boolean_union_solver::Work) {
        if self.depth != 0 {
            return (self.advance_pinned(), crate::boolean_union_solver::NO_WORK);
        }
        let Self { unfolding, query, depth, flags } = self;
        let ((result, work), unfolding) = unfolding.try_boolean_union(
            &query,
            config.symbols,
            config.inputs,
            config.gate_capacity,
        );
        let event = match result {
            BooleanDecision::Refuted => {
                finish_round(unfolding, query, depth, flags, Answers::Nil, true)
            }
            BooleanDecision::Witness(_) | BooleanDecision::Unsupported | BooleanDecision::CapacityLimit => {
                Self { unfolding, query, depth, flags }.advance_pinned()
            }
        };
        (event, work)
    }

    /// Try the checked word pair at depth zero. A refutation publishes an
    /// exact empty report. All other outcomes retain the pinned search.
    pub fn advance_word_pair(
        self,
        states: &[usize],
        symbols: crate::word_plan::WordSymbols,
        row_capacity: usize,
        pair_capacity: usize,
    ) -> (SearchStep, crate::word_pair_source::Attempt) {
        use crate::word_pair_source::Attempt;

        if self.depth != 0 {
            return (self.advance_pinned(), Attempt::NotAttempted);
        }
        let Self { unfolding, query, depth, flags } = self;
        let (attempt, unfolding) = unfolding.try_word_pair(
            &query, states, symbols, row_capacity, pair_capacity,
        );
        let close = match &attempt {
            Attempt::Checked(check) => check.empty,
            _ => false,
        };
        let event = if close {
            finish_round(unfolding, query, depth, flags, Answers::Nil, true)
        } else {
            Self { unfolding, query, depth, flags }.advance_pinned()
        };
        (event, attempt)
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

pub mod migration;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        span::Span,
        store::{Node, Store},
    };

    #[test]
    fn nonlinear_observation_keeps_the_cursor_across_refusal() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(0));
        let b = arena.alloc(Node::Sym(1));
        let c = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let seed = Expr::Or(
            Box::new(Expr::Span(Span { l: a, r: b, c: nil })),
            Box::new(Expr::Span(Span { l: b, r: c, c: nil })),
        );
        let product = Expr::Seq(Box::new(Expr::Call(0)), Box::new(Expr::Call(0)));
        let body = Expr::Or(Box::new(seed), Box::new(product));
        let initial = Search::new(Unfolding::new(arena, vec![body]), Expr::Call(0));
        let SearchStep::Emitted { next: active, .. } = initial.advance_pinned() else {
            panic!("the starting unfolding round should remain open");
        };
        let NonlinearObservation::CapacityLimit(resumed) = active.observe_nonlinear(8) else {
            panic!("the three vertices need nine slots");
        };
        assert_eq!(resumed.depth, 1);
        assert!(matches!(resumed.query, Expr::Call(0)));
        let SearchStep::Emitted { next: resumed, .. } = resumed.advance_pinned() else {
            panic!("the returned cursor should take the next pinned step");
        };
        let NonlinearObservation::Complete { depth, mut answers, unfolding } =
            resumed.observe_nonlinear(9)
        else {
            panic!("the binary recursive closure should complete");
        };
        assert_eq!(depth, 2);
        let mut arena = unfolding.into_arena();
        for (left, right) in [(a, b), (b, c), (a, c)] {
            let Answers::Cons(span, tail) = answers else {
                panic!("source pair missing");
            };
            assert!(arena.same(left, span.l) && arena.same(right, span.r));
            answers = *tail;
        }
        assert!(matches!(answers, Answers::Nil));
    }

    #[test]
    fn nonlinear_observation_distinguishes_invalid_source_and_unsupported_shape() {
        let invalid = Search::new(Unfolding::new(Store::new(), vec![]), Expr::Call(0));
        let NonlinearObservation::InvalidSource(saved) = invalid.observe_nonlinear(9) else {
            panic!("the undefined call must be rejected");
        };
        assert!(matches!(saved.query, Expr::Call(0)));
        assert_eq!(saved.depth, 0);

        let unsupported = Search::new(Unfolding::new(Store::new(), vec![]), Expr::Zero);
        let NonlinearObservation::Unsupported(saved) = unsupported.observe_nonlinear(9) else {
            panic!("the zero query is valid and uses pinned evaluation");
        };
        assert!(matches!(saved.advance_pinned(), SearchStep::Complete { depth: 0, .. }));
    }

    #[test]
    fn replay_search_pays_capture_and_probe_before_closing() {
        fn state(middle: u32) -> Search {
            let mut arena = Store::new();
            let left = arena.alloc(Node::Sym(0));
            let key = arena.alloc(Node::Sym(1));
            let right = arena.alloc(Node::Sym(2));
            let other = arena.alloc(Node::Sym(middle));
            let c = arena.alloc(Node::Nil);
            let query = Expr::Seq(
                Box::new(Expr::Span(Span { l: left, r: key, c })),
                Box::new(Expr::Span(Span { l: other, r: right, c })),
            );
            Search::new(Unfolding::new(arena, Vec::new()), query)
        }

        let config = crate::optimization_plan::Config {
            root_fuel: 0,
            pair_capacity: 0,
            boolean: None,
            word: None,
        };
        use crate::optimization_plan::InitialPlan;
        let plans = [
            InitialPlan::Alias { capacity: 0, fuel: 0 },
            InitialPlan::FailureReplay { fuel: 14, entry_capacity: 2 },
            InitialPlan::SingleGuard { ne: 4, key_limit: 0, disequality_limit: 0 },
        ];
        let (empty, count) = state(3).advance_with_plans(&[], config, &plans);
        assert!(matches!(empty, SearchStep::Complete { depth: 0, answers: Answers::Nil, .. }));
        assert_eq!(count, 2);

        let (nonempty, count) = state(1).advance_with_plans(&[], config, &plans);
        assert!(matches!(
            nonempty,
            SearchStep::Complete { answers: Answers::Cons(_, _), .. } | SearchStep::Emitted { .. }
        ));
        assert_eq!(count, 3);

        let (empty, spent) = state(3).advance_failure_replay(&[], config, 14, 2);
        assert!(matches!(empty, SearchStep::Complete { depth: 0, answers: Answers::Nil, .. }));
        assert_eq!(spent, 14);

        let (_, spent) = state(3).advance_failure_replay(&[], config, 14, 1);
        assert_eq!(spent, 3);
        let (_, spent) = state(3).advance_failure_replay(&[], config, 13, 2);
        assert_eq!(spent, 6);

        let (covered, spent) = state(1).advance_failure_replay(&[], config, 14, 2);
        assert_eq!(spent, 14);
        match covered {
            SearchStep::Complete { answers: Answers::Cons(_, _), .. } => {}
            SearchStep::Emitted { next, .. } => {
                let (_, spent) = next.advance_failure_replay(&[], config, 14, 2);
                assert_eq!(spent, 0);
            }
            _ => panic!("replay witness must fall back to the source search"),
        }

        let mut continued = state(1);
        continued.depth = 1;
        let mut registry_continued = state(1);
        registry_continued.depth = 1;
        let (_, attempted) = registry_continued.advance_with_plans(&[], config, &plans);
        assert_eq!(attempted, 0);
        let (_, spent) = continued.advance_failure_replay(&[], config, 14, 2);
        assert_eq!(spent, 0);

        let Search { unfolding, query, .. } = state(1);
        let Expr::Seq(left, _) = query else {
            unreachable!("the fixture starts at a join");
        };
        let (_, spent) = Search::new(unfolding, *left).advance_failure_replay(&[], config, 14, 2);
        assert_eq!(spent, 1);
    }

    #[test]
    fn seedless_observation_preserves_the_cursor_until_an_exact_report() {
        use crate::demand_scc::Refusal;

        let defs = vec![
            Expr::Or(Box::new(Expr::Call(1)), Box::new(Expr::Call(2))),
            Expr::Or(Box::new(Expr::Call(0)), Box::new(Expr::Zero)),
            Expr::Zero,
        ];
        let cursor = Search::new(Unfolding::new(Store::new(), defs), Expr::Call(0));
        let ticks = cursor.unfolding.ticks();
        let (observation, inspected) = cursor.observe_seedless(2, 7);
        let SeedlessObservation::CapacityLimit(cursor) = observation else {
            panic!("the dense table needs three slots");
        };
        assert_eq!(inspected, 0);
        let (observation, inspected) = cursor.observe_seedless(3, 6);
        let SeedlessObservation::Refused { reason: Refusal::WorkLimit, cursor } = observation else {
            panic!("the zero exit still needs one unit of work");
        };
        assert_eq!(inspected, 6);
        assert_eq!(cursor.unfolding.ticks(), ticks);
        let (observation, inspected) = cursor.observe_seedless(3, 7);
        let SeedlessObservation::Complete { depth, keys, unfolding } = observation else {
            panic!("all reachable definitions should close together");
        };
        assert_eq!(depth, 0);
        assert_eq!(keys, [0, 1, 2]);
        assert_eq!(inspected, 7);
        assert_eq!(unfolding.ticks(), ticks);
    }

    #[test]
    fn seedless_registry_honors_order_and_individual_caps() {
        use crate::optimization_plan::{Config, InitialPlan};

        let defs = vec![
            Expr::Or(Box::new(Expr::Call(1)), Box::new(Expr::Call(2))),
            Expr::Or(Box::new(Expr::Call(0)), Box::new(Expr::Zero)),
            Expr::Zero,
        ];
        let before = Search::new(Unfolding::new(Store::new(), defs), Expr::Call(0));
        let ticks = before.unfolding.ticks();
        let fallback = Config {
            root_fuel: 0,
            pair_capacity: 0,
            boolean: None,
            word: None,
        };
        let plans = [
            InitialPlan::Seedless { capacity: 2, fuel: 7 },
            InitialPlan::Seedless { capacity: 3, fuel: 6 },
            InitialPlan::Seedless { capacity: 3, fuel: 7 },
            InitialPlan::Alias { capacity: 0, fuel: 0 },
        ];
        let (event, count) = before.advance_with_plans(&[], fallback, &plans);
        let SearchStep::Complete { depth: 0, answers: Answers::Nil, unfolding } = event else {
            panic!("the third plan should close the reachable group");
        };
        assert_eq!(count, 3);
        assert_eq!(unfolding.ticks(), ticks);
    }

    #[test]
    fn checked_initialization_distinguishes_invalid_and_empty_queries() {
        let mut arena = Store::new();
        let atom = arena.alloc(Node::Sym(7));
        let session = Unfolding::new(arena, vec![]);
        let SearchInit::Invalid(mut session) = Search::new_checked(session, Expr::Call(0)) else {
            panic!("the undefined call should be rejected");
        };
        assert!(matches!(session.inspect(atom), Some(Node::Sym(7))));
        let SearchInit::Ready(state) = Search::new_checked(session, Expr::Zero) else {
            panic!("the valid empty query should start");
        };
        assert!(matches!(
            state.advance(),
            SearchStep::Complete {
                depth: 0,
                answers: Answers::Nil,
                ..
            }
        ));

        let broken_program = Unfolding::new(Store::new(), vec![Expr::Call(1)]);
        assert!(matches!(
            Search::new_checked(broken_program, Expr::Zero),
            SearchInit::Invalid(_)
        ));
    }

    fn boolean_guarded(constant: bool) -> (Search, [Declaration; 1], BooleanConfig) {
        use crate::sort_decision::Case;

        let mut arena = Store::new();
        let x = arena.root();
        let symbols = BooleanSymbols { tuple: 0, unit: 1, bit: 2, bit0: 3, bit1: 4, ne: 5 };
        let tuple = arena.alloc(Node::Sym(symbols.tuple));
        let tag = arena.alloc(Node::Sym(symbols.unit));
        let bit = arena.alloc(Node::Sym(symbols.bit));
        let one = arena.alloc(Node::Sym(symbols.bit1));
        let ne = arena.alloc(Node::Sym(symbols.ne));
        let input = arena.alloc(Node::App(tuple, x));
        let guard = arena.alloc(Node::App(bit, x));
        let ne_head = arena.alloc(Node::App(ne, x));
        let diseq = arena.alloc(Node::App(ne_head, if constant { one } else { x }));
        let nil = arena.alloc(Node::Nil);
        let tail = arena.alloc(Node::App(diseq, nil));
        let constraints = arena.alloc(Node::App(guard, tail));
        let query = Expr::Span(Span { l: input, r: tag, c: constraints });
        let sorts = [Declaration {
            name: symbols.bit,
            cases: vec![
                Case { constructor: symbols.bit0, children: vec![] },
                Case { constructor: symbols.bit1, children: vec![] },
            ],
            default: None,
        }];
        let SearchInit::Ready(search) = Search::new_checked(Unfolding::new(arena, vec![]), query)
        else {
            panic!("the guarded span has valid source structure");
        };
        (search, sorts, BooleanConfig { symbols, inputs: 1, gate_capacity: 10 })
    }

    #[test]
    fn boolean_refutation_closes_without_publishing_a_symbolic_candidate() {
        let (state, sorts, config) = boolean_guarded(false);
        assert!(matches!(state.advance_boolean(&sorts, config), SearchStep::Complete {
            depth: 0, answers: Answers::Nil, ..
        }));
    }

    #[test]
    fn optimized_driver_uses_checked_refutation_and_finite_closure() {
        let (state, sorts, boolean) = boolean_guarded(false);
        let mut config = crate::optimization_plan::Config {
            root_fuel: 8,
            pair_capacity: 4,
            boolean: Some(boolean),
            word: None,
        };
        assert!(matches!(state.advance_optimized(&sorts, config), SearchStep::Complete {
            depth: 0, answers: Answers::Nil, ..
        }));
        let (state, x, y) = ground_cycle();
        config.boolean = None;
        let SearchStep::Complete { depth: 0, answers: Answers::Cons(first, rest), unfolding } =
            state.advance_optimized(&[], config)
        else {
            panic!("finite closure should complete through the same driver");
        };
        let Answers::Cons(second, tail) = *rest else {
            panic!("the finite cycle has two answers");
        };
        assert!(matches!(*tail, Answers::Nil));
        let mut arena = unfolding.into_arena();
        assert!(arena.same(first.l, x) && arena.same(first.r, x));
        assert!(arena.same(second.l, x) && arena.same(second.r, y));
    }

    #[test]
    fn boolean_witness_and_capacity_limit_take_the_pinned_step() {
        let (state, sorts, config) = boolean_guarded(true);
        assert!(matches!(state.advance_boolean(&sorts, config), SearchStep::Complete {
            depth: 0, answers: Answers::Cons(_, _), ..
        }));
        let (state, sorts, mut config) = boolean_guarded(false);
        config.gate_capacity = 0;
        // The pinned span result can carry an inconsistent residual store.
        assert!(matches!(state.advance_boolean(&sorts, config), SearchStep::Complete {
            depth: 0, answers: Answers::Cons(_, _), ..
        }));
    }

    fn ground_cycle() -> (Search, TermId, TermId) {
        let mut arena = Store::new();
        let x = arena.alloc(Node::Sym(0));
        let y = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let ground = |l, r| Expr::Span(Span { l, r, c: nil });
        let edge = Expr::Or(Box::new(ground(x, y)), Box::new(ground(y, x)));
        let recurrence = Expr::Seq(Box::new(Expr::Call(0)), Box::new(edge));
        let definitions = vec![Expr::Or(Box::new(ground(x, x)), Box::new(recurrence))];
        (Search::new(Unfolding::new(arena, definitions), Expr::Call(0)), x, y)
    }

    #[test]
    fn finite_plan_completes_a_cycle_while_unfolding_stays_open() {
        let (mut naive, _, _) = ground_cycle();
        let (mut pinned, _, _) = ground_cycle();
        for depth in 0..4 {
            let SearchStep::Emitted { depth: naive_depth, next, .. } = naive.advance() else {
                panic!("the recursive unfolding should stay open");
            };
            assert_eq!(naive_depth, depth);
            naive = next;
            let SearchStep::Emitted { depth: pinned_depth, next, .. } = pinned.advance_pinned() else {
                panic!("the pinned round still contains a recursive product");
            };
            assert_eq!(pinned_depth, depth);
            pinned = next;
        }

        let (planned, x, y) = ground_cycle();
        let SearchStep::Complete {
            depth: 0,
            answers: Answers::Cons(first, rest),
            unfolding,
        } = planned.advance_planned(4) else {
            panic!("the finite plan should close at depth zero");
        };
        let Answers::Cons(second, end) = *rest else {
            panic!("the other vertex is reachable");
        };
        assert!(matches!(*end, Answers::Nil));
        let mut arena = unfolding.into_arena();
        assert!(arena.same(first.l, x) && arena.same(first.r, x));
        assert!(arena.same(second.l, x) && arena.same(second.r, y));
    }

    #[test]
    fn an_insufficient_plan_capacity_leaves_the_pinned_continuation() {
        let (planned, _, _) = ground_cycle();
        let SearchStep::Emitted {
            depth: 0,
            answers: Answers::Nil,
            next,
        } = planned.advance_planned(3) else {
            panic!("the capacity limit should leave an open pinned round");
        };
        assert!(matches!(
            next.advance_planned(4),
            SearchStep::Emitted { depth: 1, answers: Answers::Cons(..), .. }
        ));
    }

    #[test]
    fn a_declined_triangle_keeps_the_planned_search_step() {
        let (planned, _, _) = ground_cycle();
        assert!(matches!(
            planned.advance_triangle(4),
            SearchStep::Complete { depth: 0, answers: Answers::Cons(..), .. }
        ));

        let (planned, _, _) = ground_cycle();
        let SearchStep::Emitted { depth: 0, next, .. } = planned.advance_triangle(3) else {
            panic!("both plans decline within three pair slots");
        };
        assert!(matches!(next.advance_triangle(4), SearchStep::Emitted { depth: 1, .. }));
    }

    #[test]
    fn indexed_triangle_publishes_both_witnesses_or_uses_ground_fallback() {
        fn triangle() -> Search {
            let mut arena = Store::new();
            let x = arena.alloc(Node::Sym(0));
            let b1 = arena.alloc(Node::Sym(1));
            let b2 = arena.alloc(Node::Sym(2));
            let z = arena.alloc(Node::Sym(3));
            let nil = arena.alloc(Node::Nil);
            let fact = |l, r| Box::new(Expr::Span(Span { l, r, c: nil }));
            let ab = Expr::Or(fact(x, b1), fact(x, b2));
            let bc = Expr::Or(fact(b1, z), fact(b2, z));
            let seq = Expr::Seq(Box::new(ab), Box::new(bc));
            let query = Expr::And(Box::new(seq), fact(x, z));
            Search::new(Unfolding::new(arena, vec![]), query)
        }

        let SearchStep::Complete {
            depth: 0,
            answers: Answers::Cons(first, rest),
            unfolding,
        } = triangle().advance_indexed_triangle(16, 5) else {
            panic!("the indexed ground triangle should finish on its first round");
        };
        let Answers::Cons(second, end) = *rest else {
            panic!("the indexed answer must contain both positional witnesses");
        };
        assert!(matches!(*end, Answers::Nil));
        let mut arena = unfolding.into_arena();
        assert!(arena.same(first.l, second.l) && arena.same(first.r, second.r));

        let SearchStep::Complete { depth: 0, answers: Answers::Cons(_, rest), .. } =
            triangle().advance_indexed_triangle(16, 4)
        else {
            panic!("the old ground triangle must keep its own capacity allowance");
        };
        assert!(matches!(*rest, Answers::Nil));
    }

    #[test]
    fn an_unsupported_indexed_triangle_preserves_required_rounds() {
        let (search, _, _) = ground_cycle();
        let SearchStep::Emitted { depth: 0, answers: Answers::Nil, next } =
            search.advance_indexed_triangle(3, 10)
        else {
            panic!("the unsupported initial attempt should take the same open required step");
        };
        assert!(matches!(
            next.advance_indexed_triangle(4, 10),
            SearchStep::Emitted { depth: 1, answers: Answers::Cons(..), .. }
        ));
    }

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

#[cfg(test)]
mod context_source_tests {
    use super::*;
    use crate::{
        context_source::{Outcome, Refusal},
        span::Span,
        store::Store,
    };

    #[test]
    fn compressed_source_observation_keeps_the_live_search_cursor() {
        let mut arena = Store::new();
        let x = arena.alloc(Node::V0);
        let nil = arena.alloc(Node::Nil);
        let atom = arena.alloc(Node::Sym(7));
        let extended = arena.alloc(Node::App(atom, x));
        let definitions = vec![Expr::Span(Span {
            l: x,
            r: extended,
            c: nil,
        })];
        let query = Expr::And(Box::new(Expr::Call(0)), Box::new(Expr::Call(0)));
        let mut cursor = Search::new(Unfolding::new(arena, definitions), query);
        let before = cursor.unfolding.ticks();
        let refused = cursor.observe_context(0, 32);
        assert!(matches!(
            refused.outcome,
            Outcome::Refused(Refusal::RecordLimit)
        ));
        assert_eq!(cursor.unfolding.ticks(), before);
        let result = cursor.observe_context(1, 2);
        assert!(matches!(result.outcome, Outcome::Graph(_)));
        assert_eq!(cursor.unfolding.ticks() - before, 5);
        assert_eq!(cursor.depth, 0);
        assert!(matches!(
            cursor.advance_pinned(),
            SearchStep::Emitted { depth: 0, .. }
        ));
    }
}
