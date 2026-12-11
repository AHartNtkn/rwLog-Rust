//! Depth-bounded enumeration of symbolic spans.

use crate::{
    span::{compose, meet, Span},
    store::Store,
};

pub mod productive;

pub enum Expr {
    Zero,
    Span(Span),
    Or(Box<Expr>, Box<Expr>),
    Seq(Box<Expr>, Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Conv(Box<Expr>),
    Call(usize),
}

pub(crate) fn copy_expr(expr: &Expr) -> Expr {
    match expr {
        Expr::Zero => Expr::Zero,
        Expr::Span(value) => Expr::Span(*value),
        Expr::Or(a, b) => Expr::Or(Box::new(copy_expr(a)), Box::new(copy_expr(b))),
        Expr::Seq(a, b) => Expr::Seq(Box::new(copy_expr(a)), Box::new(copy_expr(b))),
        Expr::And(a, b) => Expr::And(Box::new(copy_expr(a)), Box::new(copy_expr(b))),
        Expr::Conv(inner) => Expr::Conv(Box::new(copy_expr(inner))),
        Expr::Call(index) => Expr::Call(*index),
    }
}

pub enum Answers {
    Nil,
    Cons(Span, Box<Answers>),
}

pub(crate) fn append(left: Answers, right: Answers) -> Answers {
    match left {
        Answers::Nil => right,
        Answers::Cons(value, rest) => Answers::Cons(value, Box::new(append(*rest, right))),
    }
}

pub(crate) fn converse(answers: Answers) -> Answers {
    match answers {
        Answers::Nil => Answers::Nil,
        Answers::Cons(value, rest) => Answers::Cons(
            Span {
                l: value.r,
                r: value.l,
                c: value.c,
            },
            Box::new(converse(*rest)),
        ),
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Operation {
    Compose,
    Meet,
}

fn row(arena: &mut Store, op: Operation, left: Span, right: &Answers) -> Answers {
    match right {
        Answers::Nil => Answers::Nil,
        Answers::Cons(value, rest) => {
            let answer = match op {
                Operation::Compose => compose(arena, left, *value),
                Operation::Meet => meet(arena, left, *value),
            };
            let tail = row(arena, op, left, rest);
            match answer {
                None => tail,
                Some(value) => Answers::Cons(value, Box::new(tail)),
            }
        }
    }
}

pub(crate) fn product(arena: &mut Store, op: Operation, left: &Answers, right: &Answers) -> Answers {
    match left {
        Answers::Nil => Answers::Nil,
        Answers::Cons(value, rest) => {
            let head = row(arena, op, *value, right);
            let tail = product(arena, op, rest, right);
            append(head, tail)
        }
    }
}

/// Enumerate all spans at the given call depth. The flag is true when all
/// calls were explored. Each span's term IDs must belong to `arena`.
pub fn round(
    arena: &mut Store,
    definitions: &[Expr],
    depth: usize,
    query: &Expr,
) -> (Answers, bool) {
    match query {
        Expr::Zero => (Answers::Nil, true),
        Expr::Span(value) => (Answers::Cons(*value, Box::new(Answers::Nil)), true),
        Expr::Or(left, right) => {
            let (a, ac) = round(arena, definitions, depth, left);
            let (b, bc) = round(arena, definitions, depth, right);
            (append(a, b), ac && bc)
        }
        Expr::Seq(left, right) => {
            let (a, ac) = round(arena, definitions, depth, left);
            let (b, bc) = round(arena, definitions, depth, right);
            (product(arena, Operation::Compose, &a, &b), ac && bc)
        }
        Expr::And(left, right) => {
            let (a, ac) = round(arena, definitions, depth, left);
            let (b, bc) = round(arena, definitions, depth, right);
            (product(arena, Operation::Meet, &a, &b), ac && bc)
        }
        Expr::Conv(inner) => {
            let (answers, closed) = round(arena, definitions, depth, inner);
            (converse(answers), closed)
        }
        Expr::Call(index) => {
            if depth == 0 {
                (Answers::Nil, false)
            } else if *index < definitions.len() {
                round(arena, definitions, depth - 1, &definitions[*index])
            } else {
                (Answers::Nil, true)
            }
        }
    }
}

enum Memo {
    Empty,
    Entry(usize, usize, Answers, bool, Box<Memo>),
}

pub(crate) fn copy_answers(answers: &Answers) -> Answers {
    match answers {
        Answers::Nil => Answers::Nil,
        Answers::Cons(value, rest) => Answers::Cons(*value, Box::new(copy_answers(rest))),
    }
}

fn lookup(memo: &Memo, index: usize, depth: usize) -> Option<(Answers, bool)> {
    match memo {
        Memo::Empty => None,
        Memo::Entry(cached_index, cached_depth, answers, closed, rest) => {
            if *cached_index == index && *cached_depth == depth {
                Some((copy_answers(answers), *closed))
            } else {
                lookup(rest, index, depth)
            }
        }
    }
}

fn run_memoized(
    arena: &mut Store,
    definitions: &[Expr],
    depth: usize,
    query: &Expr,
    memo: Memo,
) -> (Answers, bool, Memo) {
    match query {
        Expr::Zero => (Answers::Nil, true, memo),
        Expr::Span(value) => (Answers::Cons(*value, Box::new(Answers::Nil)), true, memo),
        Expr::Or(left, right) => {
            let (a, ac, memo) = run_memoized(arena, definitions, depth, left, memo);
            let (b, bc, memo) = run_memoized(arena, definitions, depth, right, memo);
            (append(a, b), ac && bc, memo)
        }
        Expr::Seq(left, right) => {
            let (a, ac, memo) = run_memoized(arena, definitions, depth, left, memo);
            let (b, bc, memo) = run_memoized(arena, definitions, depth, right, memo);
            (product(arena, Operation::Compose, &a, &b), ac && bc, memo)
        }
        Expr::And(left, right) => {
            let (a, ac, memo) = run_memoized(arena, definitions, depth, left, memo);
            let (b, bc, memo) = run_memoized(arena, definitions, depth, right, memo);
            (product(arena, Operation::Meet, &a, &b), ac && bc, memo)
        }
        Expr::Conv(inner) => {
            let (answers, closed, memo) = run_memoized(arena, definitions, depth, inner, memo);
            (converse(answers), closed, memo)
        }
        Expr::Call(index) => {
            if depth == 0 {
                (Answers::Nil, false, memo)
            } else if *index >= definitions.len() {
                (Answers::Nil, true, memo)
            } else if let Some((answers, closed)) = lookup(&memo, *index, depth) {
                (answers, closed, memo)
            } else {
                let (answers, closed, memo) =
                    run_memoized(arena, definitions, depth - 1, &definitions[*index], memo);
                let entry = Memo::Entry(
                    *index,
                    depth,
                    copy_answers(&answers),
                    closed,
                    Box::new(memo),
                );
                (answers, closed, entry)
            }
        }
    }
}

/// Enumerate a round while sharing repeated calls at the same remaining depth.
/// The memo belongs to this round's definition table and arena.
pub fn memoized_round(
    arena: &mut Store,
    definitions: &[Expr],
    depth: usize,
    query: &Expr,
) -> (Answers, bool) {
    let (answers, closed, _) = run_memoized(arena, definitions, depth, query, Memo::Empty);
    (answers, closed)
}

/// A cache owned by one immutable definition table and its term arena.
pub struct Unfolding {
    definitions: Vec<Expr>,
    arena: Store,
    memo: Memo,
}

impl Unfolding {
    pub(crate) fn observe_context(
        &mut self,
        query: &Expr,
        record_limit: usize,
        allowance: usize,
    ) -> crate::context_source::Report {
        crate::context_source::run(
            &mut self.arena,
            &self.definitions,
            query,
            record_limit,
            allowance,
        )
    }

    pub fn new(arena: Store, definitions: Vec<Expr>) -> Self {
        Self {
            definitions,
            arena,
            memo: Memo::Empty,
        }
    }

    /// Copy the immutable source and arena for a fresh cursor with an empty memo.
    pub(crate) fn fork_source(&self) -> Self {
        let mut definitions = Vec::new();
        while definitions.len() < self.definitions.len() {
            definitions.push(copy_expr(&self.definitions[definitions.len()]));
        }
        Self::new(self.arena.fork(), definitions)
    }

    pub(crate) fn fork_linearized(&self, index: usize) -> (bool, Self) {
        let mut fork = self.fork_source();
        let changed = crate::closure_compile::linearize(&mut fork.definitions, index);
        (changed, fork)
    }

    pub(crate) fn fork_factored(
        &self,
        index: usize,
        direction: crate::union_factor::Direction,
        node_cap: usize,
    ) -> (crate::union_factor::Report, Self) {
        let mut fork = self.fork_source();
        let report = crate::union_factor::factor(
            &mut fork.arena,
            &mut fork.definitions,
            index,
            direction,
            node_cap,
        );
        (report, fork)
    }

    /// Evaluate a demand and return the updated snapshot for later depths or
    /// queries using the same definitions and arena.
    pub fn evaluate(self, depth: usize, query: &Expr) -> ((Answers, bool), Self) {
        let Self {
            definitions,
            mut arena,
            memo,
        } = self;
        let (answers, closed, memo) = run_memoized(&mut arena, &definitions, depth, query, memo);
        (
            (answers, closed),
            Self {
                definitions,
                arena,
                memo,
            },
        )
    }

    /// Infer candidate productivity flags from the immutable definition table.
    pub fn infer_productivity(&self) -> Vec<bool> {
        crate::productivity_infer::infer(&self.definitions)
    }

    /// Decide a recognized word intersection while retaining the definition table and memo.
    pub(crate) fn try_word_plan(
        mut self,
        query: &Expr,
        symbols: crate::word_plan::WordSymbols,
        pair_capacity: usize,
    ) -> (crate::word_plan::Decision, Self) {
        let result = crate::word_plan::try_empty(
            &mut self.arena,
            &self.definitions,
            query,
            symbols,
            pair_capacity,
        );
        (result, self)
    }

    /// Compile an exact, compact unary recurrence report.
    pub(crate) fn try_recurrence_report(
        self,
        query: &Expr,
        symbols: crate::recurrence_plan::Symbols,
        stride_limit: usize,
    ) -> (crate::recurrence_plan::Compilation, Self) {
        let Self { definitions, mut arena, memo } = self;
        let result = crate::recurrence_plan::try_summary(&mut arena, &definitions, query, symbols, stride_limit);
        (result, Self { definitions, arena, memo })
    }

    pub(crate) fn classify_recurrence_pair(
        &mut self,
        summary: &crate::recurrence_plan::Summary,
        left: crate::store::TermId,
        right: crate::store::TermId,
        conversion_limit: usize,
    ) -> crate::recurrence_plan::Membership {
        summary.contains_ground(&mut self.arena, left, right, conversion_limit)
    }

    pub(crate) fn materialize_recurrence_pair(
        &mut self,
        summary: &crate::recurrence_plan::Summary,
        right: usize,
        conversion_limit: usize,
    ) -> crate::recurrence_plan::Materialization {
        summary.materialize(&mut self.arena, right, conversion_limit)
    }

    /// Compile an exact word report while keeping the definition table and memo.
    pub(crate) fn try_word_report(
        mut self,
        query: &Expr,
        symbols: crate::word_plan::WordSymbols,
        states: &[usize],
        state_capacity: usize,
    ) -> (crate::word_grammar::Compilation, Self) {
        let compiled = crate::word_grammar::try_report(
            &mut self.arena,
            &self.definitions,
            query,
            states,
            symbols,
            state_capacity,
        );
        (compiled, self)
    }

    pub(crate) fn classify_word_output(
        &mut self,
        report: &crate::word_grammar::Report,
        output: crate::store::TermId,
    ) -> crate::word_automata::SourceObservation {
        report.classify_output(&mut self.arena, output)
    }

    pub(crate) fn try_word_pair_report(
        mut self,
        query: &Expr,
        states: &[usize],
        symbols: crate::word_plan::WordSymbols,
        row_capacity: usize,
        pair_capacity: usize,
    ) -> (crate::word_pair_source::Compilation, Self) {
        let compiled = crate::word_pair_source::try_report(
            &mut self.arena,
            &self.definitions,
            query,
            states,
            symbols,
            row_capacity,
            pair_capacity,
        );
        (compiled, self)
    }

    pub(crate) fn try_word_pair_union_report(
        mut self,
        query: &Expr,
        states: &[usize],
        symbols: crate::word_plan::WordSymbols,
        limits: crate::word_pair_union_source::Limits,
    ) -> (
        (
            crate::word_pair_union_source::Compilation,
            crate::word_pair_union_source::Work,
        ),
        Self,
    ) {
        let report = crate::word_pair_union_source::try_report(
            &mut self.arena,
            &self.definitions,
            query,
            states,
            symbols,
            limits,
        );
        (report, self)
    }

    pub(crate) fn contains_word_pair_union(
        &mut self,
        report: &crate::word_pair_union::Report,
        left: crate::store::TermId,
        right: crate::store::TermId,
    ) -> bool {
        report.contains(&mut self.arena, left, right)
    }

    pub(crate) fn contains_word_pair(
        &mut self,
        report: &crate::word_pair_source::Report,
        left: crate::store::TermId,
        right: crate::store::TermId,
    ) -> bool {
        report.contains(&mut self.arena, left, right)
    }

    pub(crate) fn try_boolean_product(
        mut self,
        query: &Expr,
        symbols: crate::finite_source::Symbols,
        inputs: usize,
        coordinate_capacity: usize,
    ) -> (crate::finite_product_plan::Report, Self) {
        let report = crate::boolean_union_plan::try_product(
            &mut self.arena,
            query,
            symbols,
            inputs,
            coordinate_capacity,
        );
        (report, self)
    }

    pub(crate) fn capture_failure_source(
        mut self,
        query: &Expr,
        fuel: usize,
        capacity: usize,
    ) -> (crate::failure_capture::CaptureReport, Self) {
        let report = crate::failure_capture::capture(&mut self.arena, query, fuel, capacity);
        (report, self)
    }

    pub(crate) fn compare_failure_query(
        mut self,
        original: &Expr,
        request: &Expr,
        fuel: usize,
    ) -> (crate::source_failures::Compared, Self) {
        let comparison = crate::source_failures::compare(&mut self.arena, original, request, fuel);
        (comparison, self)
    }

    pub(crate) fn try_failure_empty(
        mut self,
        query: &Expr,
        fuel: usize,
        entry_capacity: usize,
    ) -> (crate::failure_search::Check, Self) {
        let checked = crate::failure_search::try_empty(&mut self.arena, query, fuel, entry_capacity);
        (checked, self)
    }

    fn attempt_initial_plan(
        mut self,
        query: &Expr,
        sorts: &[crate::sort_decision::Declaration],
        plan: &crate::optimization_plan::InitialPlan,
    ) -> (bool, Self) {
        use crate::optimization_plan::InitialPlan;
        let empty = match plan {
            InitialPlan::Alias { capacity, fuel } => self.check_demand_alias(query, *capacity, *fuel),
            InitialPlan::Seedless { capacity, fuel } => matches!(
                self.check_demand_scc(query, *capacity, *fuel).outcome,
                crate::demand_scc::Outcome::Empty(_)
            ),
            InitialPlan::FailureReplay { fuel, entry_capacity } => {
                crate::failure_search::try_empty(&mut self.arena, query, *fuel, *entry_capacity)
                    .empty
            }
            InitialPlan::Preimage(config) => matches!(
                crate::word_preimage_plan::try_empty_multi(
                    &mut self.arena,
                    &self.definitions,
                    query,
                    crate::word_preimage_plan::MultiConfig {
                        transform_states: &config.transform_states,
                        config: crate::word_preimage_plan::Config {
                            symbols: config.symbols,
                            transducer_rows: &config.transducer_rows,
                            output_states: &config.output_states,
                            row_limit: config.row_limit,
                            pair_limit: config.pair_limit,
                            emitted_limit: config.emitted_limit,
                        },
                    },
                ),
                crate::word_preimage_plan::Decision::DecidedEmpty(true)
            ),
            InitialPlan::SingleGuard { ne, key_limit, disequality_limit } => matches!(
                crate::single_guard::try_decide(
                    &mut self.arena,
                    sorts,
                    query,
                    *ne,
                    *key_limit,
                    *disequality_limit,
                ),
                crate::single_guard::Decision::Report(crate::single_guard::Report::Empty)
            ),
        };
        (empty, self)
    }

    pub(crate) fn run_initial_plans(
        mut self,
        query: &Expr,
        sorts: &[crate::sort_decision::Declaration],
        plans: &[crate::optimization_plan::InitialPlan],
    ) -> (bool, usize, Self) {
        let mut attempted = 0;
        while attempted < plans.len() {
            let (empty, next) = self.attempt_initial_plan(query, sorts, &plans[attempted]);
            self = next;
            attempted += 1;
            if empty {
                return (true, attempted, self);
            }
        }
        (false, attempted, self)
    }

    /// Test the enabled empty-result plans on the retained query snapshot.
    pub(crate) fn try_optimized_empty(
        mut self,
        query: &Expr,
        sorts: &[crate::sort_decision::Declaration],
        config: crate::optimization_plan::Config<'_>,
    ) -> (bool, Self) {
        let empty = crate::optimization_plan::try_empty(
            &mut self.arena, &self.definitions, query, sorts, config,
        );
        (empty, self)
    }

    /// Check an exact empty alias chain using only the immutable definitions.
    pub(crate) fn check_demand_alias(&self, query: &Expr, capacity: usize, fuel: usize) -> bool {
        use crate::demand_alias::{try_close, Outcome};

        matches!(try_close(&self.definitions, query, capacity, fuel).outcome, Outcome::Empty(_))
    }

    /// Check only the reachable immutable source definitions.
    pub(crate) fn check_demand_scc(
        &self,
        query: &Expr,
        capacity: usize,
        fuel: usize,
    ) -> crate::demand_scc::Observation {
        crate::demand_scc::try_close(&self.definitions, query, capacity, fuel)
    }

    /// Check a join boundary before allocating any matching intermediates.
    pub(crate) fn try_root_boundary(
        mut self,
        query: &Expr,
        fuel: usize,
    ) -> (bool, Self) {
        let rejected = crate::root_boundary::refutes(&mut self.arena, query, fuel);
        (rejected, self)
    }

    /// Try a guarded Boolean decision while retaining definitions and memo.
    pub(crate) fn try_boolean_plan(
        mut self,
        query: &Expr,
        sorts: &[crate::sort_decision::Declaration],
        symbols: crate::finite_source::Symbols,
        inputs: usize,
        gate_capacity: usize,
    ) -> (crate::finite_source::Decision, Self) {
        let result = crate::finite_source::try_decide(
            &mut self.arena,
            sorts,
            query,
            symbols,
            inputs,
            gate_capacity,
        );
        (result, self)
    }

    /// Decide a coupled test over a checked source Boolean union product.
    pub(crate) fn try_boolean_union(
        mut self,
        query: &Expr,
        symbols: crate::finite_source::Symbols,
        inputs: usize,
        gate_capacity: usize,
    ) -> ((crate::finite_source::Decision, crate::boolean_union_solver::Work), Self) {
        let result = crate::boolean_union_solver::try_decide(
            &mut self.arena,
            query,
            symbols,
            inputs,
            gate_capacity,
        );
        (result, self)
    }

    pub(crate) fn try_word_pair(
        mut self,
        query: &Expr,
        states: &[usize],
        symbols: crate::word_plan::WordSymbols,
        row_capacity: usize,
        pair_capacity: usize,
    ) -> (crate::word_pair_source::Attempt, Self) {
        let result = crate::word_pair_source::try_empty(
            &mut self.arena,
            &self.definitions,
            query,
            states,
            symbols,
            row_capacity,
            pair_capacity,
        );
        (result, self)
    }

    /// Validate source structure and retain the definition table and memo.
    pub fn validate_source(self, query: &Expr) -> (bool, Self) {
        let Self {
            definitions,
            mut arena,
            memo,
        } = self;
        let valid = crate::source_validation::check(&mut arena, &definitions, query);
        (
            valid,
            Self {
                definitions,
                arena,
                memo,
            },
        )
    }

    /// Check a source preimage while retaining the definition table and memo.
    pub(crate) fn try_preimage_plan(
        self,
        query: &Expr,
        config: crate::word_preimage_plan::Config<'_>,
    ) -> (crate::word_preimage_plan::Decision, Self) {
        let Self {
            definitions,
            mut arena,
            memo,
        } = self;
        let result = crate::word_preimage_plan::try_empty(&mut arena, &definitions, query, config);
        (
            result,
            Self {
                definitions,
                arena,
                memo,
            },
        )
    }

    pub(crate) fn recognize_parallel(
        self,
        query: &Expr,
    ) -> (Option<crate::parallel_source::Graph>, Self) {
        let Self { definitions, mut arena, memo } = self;
        let graph = crate::parallel_source::recognize(&mut arena, &definitions, query);
        (graph, Self { definitions, arena, memo })
    }

    pub(crate) fn render_parallel(
        self,
        facts: &[crate::finite_closure::Fact],
        vertices: &[crate::store::TermId],
    ) -> (Answers, Self) {
        let Self { definitions, mut arena, memo } = self;
        let answers = crate::parallel_source::render(&mut arena, facts, vertices);
        (answers, Self { definitions, arena, memo })
    }

    /// Try finite closure while retaining the definition table and memo.
    pub(crate) fn try_finite_plan(
        self,
        query: &Expr,
        pair_capacity: usize,
    ) -> (crate::finite_plan::PlanResult, Self) {
        let Self { definitions, mut arena, memo } = self;
        let result = crate::finite_plan::try_close(&mut arena, &definitions, query, pair_capacity);
        (result, Self { definitions, arena, memo })
    }

    /// Try binary recursive closure while retaining the unfolding snapshot.
    pub(crate) fn try_nonlinear_plan(
        self,
        query: &Expr,
        pair_capacity: usize,
    ) -> (crate::finite_plan::PlanResult, Self) {
        let Self { definitions, mut arena, memo } = self;
        let result = crate::nonlinear_closure::try_close(&mut arena, &definitions, query, pair_capacity);
        (result, Self { definitions, arena, memo })
    }

    /// Recognize a finite ground triangle while retaining the session.
    pub(crate) fn try_triangle_plan(
        self,
        query: &Expr,
        pair_capacity: usize,
    ) -> (crate::finite_plan::PlanResult, Self) {
        let Self { definitions, mut arena, memo } = self;
        let result = crate::finite_plan::try_triangle(&mut arena, query, pair_capacity);
        (result, Self { definitions, arena, memo })
    }

    /// Try the indexed triangle while retaining the definitions and memo.
    pub(crate) fn try_indexed_triangle(
        self,
        query: &Expr,
        pair_capacity: usize,
        record_capacity: usize,
    ) -> (crate::prefix_triangle::Outcome, Self) {
        let Self { definitions, mut arena, memo } = self;
        let result = crate::prefix_triangle::try_join(&mut arena, query, pair_capacity, record_capacity);
        (result, Self { definitions, arena, memo })
    }

    /// Try a finite source path while keeping the definitions and unfolding memo.
    pub(crate) fn try_separator_plan(
        self,
        query: &Expr,
        limits: &crate::separator_source::Limits,
    ) -> (crate::finite_plan::PlanResult, Self) {
        let Self { definitions, mut arena, memo } = self;
        let result = crate::separator_source::try_path(&mut arena, query, limits);
        (result, Self { definitions, arena, memo })
    }

    /// Evaluate one fused normalization round of the pinned reference.
    pub fn evaluate_epoch(self, depth: usize, query: &Expr) -> ((Answers, bool), Self) {
        let Self { definitions, mut arena, memo } = self;
        let round = crate::epoch_complete::round(&mut arena, &definitions, depth, query);
        (round, Self { definitions, arena, memo })
    }

    /// Inspect a reported term while retaining the snapshot and its cache.
    pub fn inspect(&mut self, term: crate::store::TermId) -> Option<crate::store::Node> {
        self.arena.inspect(term)
    }

    /// Try an emptiness certificate before unfolding the query.
    pub fn evaluate_certified(
        self,
        depth: usize,
        query: &Expr,
        flags: &[bool],
    ) -> ((Answers, bool), Self) {
        if crate::productivity::certifies_empty(&self.definitions, flags, query) {
            ((Answers::Nil, true), self)
        } else {
            self.evaluate(depth, query)
        }
    }

    /// Evaluate a source proof budget in the same arena and program snapshot.
    pub fn evaluate_graded(
        self,
        budget: usize,
        query: &Expr,
    ) -> (crate::graded::GradedAnswers, Self) {
        let Self {
            definitions,
            mut arena,
            memo,
        } = self;
        let answers = crate::graded::graded_answers(&mut arena, &definitions, budget, query);
        (
            answers,
            Self {
                definitions,
                arena,
                memo,
            },
        )
    }

    /// Prepare a finite source observation in this definition snapshot.
    pub(crate) fn prepare_synthesis_point(
        mut self,
        request: crate::synthesis_point::Request,
        environment: &[u128],
        symbols: crate::synthesis_point::Symbols,
        allowance: usize,
    ) -> (
        Result<crate::synthesis_observation::Point, crate::synthesis_point::Error>,
        Self,
    ) {
        let point = crate::synthesis_point::build(
            &mut self.arena,
            request,
            environment,
            symbols,
            allowance,
        );
        (point, self)
    }

    /// Materialize one selected packed witness in this definition snapshot.
    pub(crate) fn prepare_synthesis_witness(
        mut self,
        index: &crate::synthesis_index::Index,
        selection: crate::synthesis_witness::Selection,
        symbols: crate::synthesis_witness::Symbols,
        allowance: usize,
    ) -> (
        Result<crate::synthesis_witness::Read, crate::synthesis_witness::Error>,
        Self,
    ) {
        let witness =
            crate::synthesis_witness::read(&mut self.arena, index, selection, symbols, allowance);
        (witness, self)
    }

    /// Execute a bounded operation on ground terms in this source snapshot.
    /// Recover the cached definitions and arena with either result.
    pub fn execute_codec(
        mut self,
        ranks: &[u32],
        limits: crate::canonical_map::Limits,
        request: crate::canonical_codec::Request,
    ) -> (
        Result<crate::canonical_codec::Answer, crate::canonical_map::Error>,
        Self,
    ) {
        let result = crate::canonical_codec::execute(&mut self.arena, ranks, limits, request);
        (result, self)
    }

    /// Arena operations charged so far.
    pub fn ticks(&self) -> u64 {
        self.arena.ticks()
    }

    pub(crate) fn same_query(&mut self, left: &Expr, right: &Expr) -> bool {
        crate::revision_reuse::same_expr(&mut self.arena, left, right)
    }

    pub(crate) fn copy_answer_arena(&self) -> Store {
        self.arena.fork()
    }

    /// Close the snapshot and recover its arena for inspection of answers.
    pub fn into_arena(self) -> Store {
        self.arena
    }
}
