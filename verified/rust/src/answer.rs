//! Typed observations from a validated query snapshot.

use crate::{
    eval::{Answers, Expr, Unfolding},
    finite_factors,
    finite_product_plan::{Product, Report as ProductReport},
    optimization_plan::WordConfig,
    prefix_triangle::Outcome as TriangleOutcome,
    recurrence_plan::{
        Compilation as RecurrenceCompilation, Materialization, Membership, Summary, Symbols,
    },
    search::Search,
    store::TermId,
    word_automata::{CapacityError, SourceObservation},
    word_grammar::{Compilation, Report},
    word_pair_source::{
        Compilation as WordPairCompilation, IntersectionResult, IntersectionWork,
        Report as WordPairReport,
    },
    word_pair_union::Report as WordPairUnion,
    word_pair_union_source::{
        Compilation as UnionCompilation, Limits as UnionLimits, Refusal as UnionRefusal,
        Work as UnionWork,
    },
    word_plan::WordSymbols,
};

/// A finite representation of an exact relation from a checked source plan.
pub enum Family {
    Words(Report),
    Recurrence(Summary),
    BooleanProduct(Product),
    WordPairs(WordPairReport),
}

/// Result of an intersection between regular families. Both inputs remain usable.
pub enum RegularIntersection {
    Exact(WordPairReport, IntersectionWork),
    Unsupported,
    IncompatibleAlphabets,
    Limited(CapacityError),
}

fn intersect_pairs(
    left: &WordPairReport,
    right: &WordPairReport,
    capacity: usize,
) -> RegularIntersection {
    match left.intersect_ref(right, capacity) {
        IntersectionResult::Exact(report, work) => RegularIntersection::Exact(report, work),
        IntersectionResult::IncompatibleAlphabets => RegularIntersection::IncompatibleAlphabets,
        IntersectionResult::Limited(error) => RegularIntersection::Limited(error),
    }
}

fn intersect_word(
    left: &WordPairReport,
    right: &Report,
    capacity: usize,
) -> RegularIntersection {
    match WordPairReport::from_words(right, capacity) {
        Ok(right) => intersect_pairs(left, &right, capacity),
        Err(error) => RegularIntersection::Limited(error),
    }
}

impl Family {
    /// Intersect either format of binary-word answers using reachable automaton
    /// products. Capacity bounds each conversion and each endpoint product.
    pub fn intersect_regular(&self, right: &Self, capacity: usize) -> RegularIntersection {
        match (self, right) {
            (Self::WordPairs(left), Self::WordPairs(right)) => intersect_pairs(left, right, capacity),
            (Self::WordPairs(left), Self::Words(right))
            | (Self::Words(right), Self::WordPairs(left)) => intersect_word(left, right, capacity),
            (Self::Words(left), Self::Words(right)) => {
                match WordPairReport::from_words(left, capacity) {
                    Ok(left) => intersect_word(&left, right, capacity),
                    Err(error) => RegularIntersection::Limited(error),
                }
            }
            _ => RegularIntersection::Unsupported,
        }
    }
}

/// An exact final emission and the arena for its original source handles.
pub struct Complete {
    family: Family,
    unfolding: Unfolding,
}

impl Complete {
    pub fn family(&self) -> &Family {
        &self.family
    }

    /// Test a binary word at the nil input.
    pub fn accepts_word(&self, word: &[bool]) -> Option<bool> {
        match &self.family {
            Family::Words(report) => Some(report.accepts_word(word)),
            Family::Recurrence(_) | Family::BooleanProduct(_) | Family::WordPairs(_) => None,
        }
    }

    /// Test an original arena term at the nil input. An invalid handle
    /// remains distinct from a rejected word or a term outside the alphabet.
    pub fn classify_output(&mut self, output: TermId) -> Option<SourceObservation> {
        match &self.family {
            Family::Words(report) => Some(self.unfolding.classify_word_output(report, output)),
            Family::Recurrence(_) | Family::BooleanProduct(_) | Family::WordPairs(_) => None,
        }
    }

    /// Check numeric endpoints for a recurrence report.
    pub fn accepts_numeric(&self, left: usize, right: usize) -> Option<bool> {
        match &self.family {
            Family::Recurrence(summary) => Some(summary.contains(left, right)),
            Family::Words(_) | Family::BooleanProduct(_) | Family::WordPairs(_) => None,
        }
    }

    /// Classify original arena terms using a capped numeral conversion.
    pub fn classify_recurrence(
        &mut self,
        left: TermId,
        right: TermId,
        conversion_limit: usize,
    ) -> Option<Membership> {
        match &self.family {
            Family::Recurrence(summary) => Some(self.unfolding.classify_recurrence_pair(
                summary,
                left,
                right,
                conversion_limit,
            )),
            Family::Words(_) | Family::BooleanProduct(_) | Family::WordPairs(_) => None,
        }
    }

    /// Render one chosen recurrence member within the conversion limit.
    pub fn materialize_recurrence(
        &mut self,
        right: usize,
        conversion_limit: usize,
    ) -> Option<Materialization> {
        match &self.family {
            Family::Recurrence(summary) => Some(self.unfolding.materialize_recurrence_pair(
                summary,
                right,
                conversion_limit,
            )),
            Family::Words(_) | Family::BooleanProduct(_) | Family::WordPairs(_) => None,
        }
    }

    /// Test one ordered tuple in a Boolean product report.
    pub fn accepts_tuple(&self, values: &[bool]) -> Option<bool> {
        match &self.family {
            Family::BooleanProduct(product) => {
                Some(finite_factors::accepts(product.factors(), values))
            }
            Family::Words(_) | Family::Recurrence(_) | Family::WordPairs(_) => None,
        }
    }

    /// Test original arena handles as a pair of finite binary words.
    pub fn contains_word_pair(&mut self, left: TermId, right: TermId) -> Option<bool> {
        match &self.family {
            Family::WordPairs(report) => {
                Some(self.unfolding.contains_word_pair(report, left, right))
            }
            Family::Words(_) | Family::Recurrence(_) | Family::BooleanProduct(_) => None,
        }
    }

    /// An observation limit leaves the exact report available for membership.
    pub fn is_empty(&self, pair_capacity: usize) -> Result<bool, CapacityError> {
        match &self.family {
            Family::Words(report) => report.is_empty(pair_capacity),
            Family::Recurrence(_) => Ok(false),
            Family::BooleanProduct(product) => Ok(finite_factors::is_empty(product.factors())),
            Family::WordPairs(report) => match report.check(pair_capacity) {
                Ok(check) => Ok(check.empty),
                Err(error) => Err(error),
            },
        }
    }

    /// Move the symbolic family out for operations that consume it.
    pub fn into_parts(self) -> (Family, Unfolding) {
        (self.family, self.unfolding)
    }

    /// Recover the arena and cached definitions for another query.
    pub fn into_unfolding(self) -> Unfolding {
        self.unfolding
    }
}

/// Starting a valid query emits a complete family or returns a cursor to
/// resume with `Search::advance_optimized` and the chosen plan settings.
pub enum Start {
    Complete(Complete),
    Pending(Search),
    Invalid(Unfolding),
}

fn start_word_checked(unfolding: Unfolding, query: Expr, word: Option<WordConfig<'_>>) -> Start {
    match word {
        Some(WordConfig::Grammar {
            symbols,
            states,
            state_capacity,
        }) => {
            let (compiled, unfolding) =
                unfolding.try_word_report(&query, symbols, states, state_capacity);
            match compiled {
                Compilation::Exact(report) => Start::Complete(Complete {
                    family: Family::Words(report),
                    unfolding,
                }),
                Compilation::Unsupported | Compilation::StateLimit => {
                    Start::Pending(Search::new(unfolding, query))
                }
            }
        }
        _ => Start::Pending(Search::new(unfolding, query)),
    }
}

pub fn start(unfolding: Unfolding, query: Expr, word: Option<WordConfig<'_>>) -> Start {
    let (valid, unfolding) = unfolding.validate_source(&query);
    if !valid {
        return Start::Invalid(unfolding);
    }
    start_word_checked(unfolding, query, word)
}

/// Hints for the legal union-based Boolean tuple encoder.
#[derive(Clone, Copy)]
pub struct ProductConfig {
    pub symbols: crate::finite_source::Symbols,
    pub inputs: usize,
    pub coordinate_capacity: usize,
}

/// Validate the query and report an exact compact product when recognized.
/// A refused attempt leaves the original query available to optimized search.
pub fn start_product(unfolding: Unfolding, query: Expr, config: ProductConfig) -> Start {
    start_configured(unfolding, query, Plans {
        product: Some(config),
        recurrence: None,
        word: None,
    })
}

/// Source symbols and the maximum number of unary constructors in a stride.
#[derive(Clone, Copy)]
pub struct RecurrenceConfig {
    pub symbols: Symbols,
    pub stride_limit: usize,
}

/// Validate one snapshot, then try the enabled exact plans in order.
pub fn start_plans(
    unfolding: Unfolding,
    query: Expr,
    recurrence: Option<RecurrenceConfig>,
    word: Option<WordConfig<'_>>,
) -> Start {
    let (valid, unfolding) = unfolding.validate_source(&query);
    if !valid {
        return Start::Invalid(unfolding);
    }
    start_plans_checked(unfolding, query, recurrence, word)
}

fn start_plans_checked(
    unfolding: Unfolding,
    query: Expr,
    recurrence: Option<RecurrenceConfig>,
    word: Option<WordConfig<'_>>,
) -> Start {
    let Some(recurrence) = recurrence else {
        return start_word_checked(unfolding, query, word);
    };
    let (compiled, unfolding) =
        unfolding.try_recurrence_report(&query, recurrence.symbols, recurrence.stride_limit);
    match compiled {
        RecurrenceCompilation::Complete(summary) => Start::Complete(Complete {
            family: Family::Recurrence(summary),
            unfolding,
        }),
        RecurrenceCompilation::Unsupported | RecurrenceCompilation::CapacityLimit => {
            start_word_checked(unfolding, query, word)
        }
    }
}

/// Enabled exact report plans for one validated source snapshot.
#[derive(Clone, Copy)]
pub struct Plans<'a> {
    pub product: Option<ProductConfig>,
    pub recurrence: Option<RecurrenceConfig>,
    pub word: Option<WordConfig<'a>>,
}

/// Try the independent product, then the recurrence and word plans.
/// Every valid decline retains the general optimized continuation.
pub fn start_configured(unfolding: Unfolding, query: Expr, plans: Plans<'_>) -> Start {
    start_configured_with_word_pair(unfolding, query, plans, None)
}

/// Shared word alphabet and bounds for compiling two endpoint languages.
#[derive(Clone, Copy)]
pub struct WordPairConfig<'a> {
    pub states: &'a [usize],
    pub symbols: WordSymbols,
    pub row_capacity: usize,
    pub pair_capacity: usize,
}

/// Try a word-pair family before the other configured exact plans.
/// The plans share one source validation and keep one continuation on refusal.
pub fn start_configured_with_word_pair(
    unfolding: Unfolding,
    query: Expr,
    plans: Plans<'_>,
    word_pair: Option<WordPairConfig<'_>>,
) -> Start {
    let (valid, unfolding) = unfolding.validate_source(&query);
    if !valid {
        return Start::Invalid(unfolding);
    }
    start_word_pair_checked(unfolding, query, plans, word_pair)
}

fn start_word_pair_checked(
    unfolding: Unfolding,
    query: Expr,
    plans: Plans<'_>,
    word_pair: Option<WordPairConfig<'_>>,
) -> Start {
    let Some(config) = word_pair else {
        return start_configured_checked(unfolding, query, plans);
    };
    let (compiled, unfolding) = unfolding.try_word_pair_report(
        &query,
        config.states,
        config.symbols,
        config.row_capacity,
        config.pair_capacity,
    );
    match compiled {
        WordPairCompilation::Exact(report) => Start::Complete(Complete {
            family: Family::WordPairs(report),
            unfolding,
        }),
        WordPairCompilation::Unsupported
        | WordPairCompilation::StateLimit
        | WordPairCompilation::ProductLimit => start_configured_checked(unfolding, query, plans),
    }
}

/// Capacities of the selected finite ground source plans.
pub struct GroundPlans {
    pub indexed_triangle: Option<TriangleConfig>,
    pub nonlinear_pairs: Option<usize>,
    pub separator_path: Option<crate::separator_source::Limits>,
}

pub struct TriangleConfig {
    pub pair_capacity: usize,
    pub record_capacity: usize,
}

/// A complete ground or symbolic result, or a cursor for general search.
pub enum QueryStart {
    Ground {
        answers: Answers,
        unfolding: Unfolding,
    },
    Symbolic(Complete),
    Pending(Search),
    Invalid(Unfolding),
}

fn try_ground(
    mut unfolding: Unfolding,
    query: &Expr,
    ground: GroundPlans,
) -> (Option<Answers>, Unfolding) {
    if let Some(config) = ground.indexed_triangle {
        let (outcome, next) =
            unfolding.try_indexed_triangle(query, config.pair_capacity, config.record_capacity);
        if let TriangleOutcome::Complete { answers, .. } = outcome {
            return (Some(answers), next);
        }
        unfolding = next;
    }
    try_ground_tail(unfolding, query, ground.nonlinear_pairs, ground.separator_path)
}

fn try_ground_tail(
    mut unfolding: Unfolding,
    query: &Expr,
    nonlinear_pairs: Option<usize>,
    separator_path: Option<crate::separator_source::Limits>,
) -> (Option<Answers>, Unfolding) {
    if let Some(capacity) = nonlinear_pairs {
        let (outcome, next) = unfolding.try_nonlinear_plan(query, capacity);
        if let crate::finite_plan::PlanResult::Complete(answers) = outcome {
            return (Some(answers), next);
        }
        unfolding = next;
    }
    if let Some(limits) = separator_path {
        let (outcome, next) = unfolding.try_separator_plan(query, &limits);
        if let crate::finite_plan::PlanResult::Complete(answers) = outcome {
            return (Some(answers), next);
        }
        unfolding = next;
    }
    (None, unfolding)
}

/// Validate a source snapshot once and try the selected complete report
/// plans. Ground plans run first. A declined plan passes its session and
/// query to the next plan and eventually to ordinary search.
pub fn start_query(
    unfolding: Unfolding,
    query: Expr,
    ground: GroundPlans,
    symbolic: Plans<'_>,
    word_pair: Option<WordPairConfig<'_>>,
) -> QueryStart {
    let (valid, unfolding) = unfolding.validate_source(&query);
    if !valid {
        return QueryStart::Invalid(unfolding);
    }
    start_query_checked(unfolding, query, ground, symbolic, word_pair)
}

fn start_query_checked(
    unfolding: Unfolding,
    query: Expr,
    ground: GroundPlans,
    symbolic: Plans<'_>,
    word_pair: Option<WordPairConfig<'_>>,
) -> QueryStart {
    let (ground, unfolding) = try_ground(unfolding, &query, ground);
    if let Some(answers) = ground {
        return QueryStart::Ground { answers, unfolding };
    }
    match start_word_pair_checked(unfolding, query, symbolic, word_pair) {
        Start::Complete(complete) => QueryStart::Symbolic(complete),
        Start::Pending(search) => QueryStart::Pending(search),
        Start::Invalid(unfolding) => QueryStart::Invalid(unfolding),
    }
}

/// An admitted productive cursor or the selected checked fallback result.
pub enum ProductiveQueryStart {
    Productive(crate::eval::productive::Cursor),
    Fallback(QueryStart, Option<crate::eval::productive::Refusal>),
}

/// Validate once, try productive capture when configured, and keep the same
/// query and unfolding for the remaining plans if capture declines.
pub fn start_query_with_productive(
    unfolding: Unfolding,
    query: Expr,
    ground: GroundPlans,
    symbolic: Plans<'_>,
    word_pair: Option<WordPairConfig<'_>>,
    productive: Option<crate::productive_source::Limits>,
) -> ProductiveQueryStart {
    use crate::eval::productive::{admit, Admission};
    let (valid, unfolding) = unfolding.validate_source(&query);
    if !valid {
        return ProductiveQueryStart::Fallback(QueryStart::Invalid(unfolding), None);
    }
    let Some(limits) = productive else {
        return ProductiveQueryStart::Fallback(
            start_query_checked(unfolding, query, ground, symbolic, word_pair),
            None,
        );
    };
    match admit(unfolding, query, limits) {
        Admission::Ready(cursor) => ProductiveQueryStart::Productive(cursor),
        Admission::Declined(reason, unfolding, query) => ProductiveQueryStart::Fallback(
            start_query_checked(unfolding, query, ground, symbolic, word_pair),
            Some(reason),
        ),
    }
}

/// Grammar inputs and work limits for the opt-in union plan.
pub struct WordPairUnionConfig<'a> {
    pub states: &'a [usize],
    pub symbols: WordSymbols,
    pub limits: UnionLimits,
}

/// A completed source union and the arena for its original handles.
pub struct WordPairUnionComplete {
    report: WordPairUnion,
    unfolding: Unfolding,
    work: UnionWork,
}

impl WordPairUnionComplete {
    pub fn report(&self) -> &WordPairUnion {
        &self.report
    }

    pub fn work(&self) -> &UnionWork {
        &self.work
    }

    /// Test original arena handles as a pair of finite binary words.
    pub fn contains_word_pair(&mut self, left: TermId, right: TermId) -> bool {
        self.unfolding
            .contains_word_pair_union(&self.report, left, right)
    }

    /// A capacity refusal leaves the exact report available.
    pub fn is_empty(&self, pair_capacity: usize) -> Result<bool, CapacityError> {
        self.report.check_empty(pair_capacity)
    }

    /// Recover the owned report, original query arena, and measured work.
    pub fn into_parts(self) -> (WordPairUnion, Unfolding, UnionWork) {
        (self.report, self.unfolding, self.work)
    }
}

/// The opt-in union completes symbolically or returns the original policy's
/// result, together with any observed union refusal.
pub enum WordPairUnionStart {
    Union(WordPairUnionComplete),
    Fallback(QueryStart, Option<(UnionRefusal, UnionWork)>),
}

/// Try the selected union plan after one source validation. A refusal
/// passes the still-checked snapshot to the remaining configured plans.
pub fn start_query_with_word_pair_union(
    unfolding: Unfolding,
    query: Expr,
    ground: GroundPlans,
    symbolic: Plans<'_>,
    word_pair: Option<WordPairConfig<'_>>,
    union: Option<WordPairUnionConfig<'_>>,
) -> WordPairUnionStart {
    let (valid, unfolding) = unfolding.validate_source(&query);
    if !valid {
        return WordPairUnionStart::Fallback(QueryStart::Invalid(unfolding), None);
    }
    let Some(config) = union else {
        return WordPairUnionStart::Fallback(
            start_query_checked(unfolding, query, ground, symbolic, word_pair),
            None,
        );
    };
    let ((compiled, work), unfolding) = unfolding.try_word_pair_union_report(
        &query,
        config.states,
        config.symbols,
        config.limits,
    );
    match compiled {
        UnionCompilation::Exact(report) => {
            WordPairUnionStart::Union(WordPairUnionComplete { report, unfolding, work })
        }
        UnionCompilation::Refused(reason) => WordPairUnionStart::Fallback(
            start_query_checked(unfolding, query, ground, symbolic, word_pair),
            Some((reason, work)),
        ),
    }
}

/// Emit a recognized exact word-pair family or retain the optimized cursor.
pub fn start_word_pair(unfolding: Unfolding, query: Expr, config: WordPairConfig<'_>) -> Start {
    start_configured_with_word_pair(
        unfolding,
        query,
        Plans {
            product: None,
            recurrence: None,
            word: None,
        },
        Some(config),
    )
}

fn start_configured_checked(unfolding: Unfolding, query: Expr, plans: Plans<'_>) -> Start {
    let Some(product) = plans.product else {
        return start_plans_checked(unfolding, query, plans.recurrence, plans.word);
    };
    let (compiled, unfolding) = unfolding.try_boolean_product(
        &query,
        product.symbols,
        product.inputs,
        product.coordinate_capacity,
    );
    match compiled {
        ProductReport::Complete(product) => Start::Complete(Complete {
            family: Family::BooleanProduct(product),
            unfolding,
        }),
        ProductReport::Unsupported | ProductReport::CapacityLimit => {
            start_plans_checked(unfolding, query, plans.recurrence, plans.word)
        }
    }
}

/// Start with the checked unary recurrence plan and retain the normal
/// optimized cursor if the plan declines.
pub fn start_recurrence(
    unfolding: Unfolding,
    query: Expr,
    symbols: Symbols,
    stride_limit: usize,
) -> Start {
    let (valid, unfolding) = unfolding.validate_source(&query);
    if !valid {
        return Start::Invalid(unfolding);
    }
    let (compiled, unfolding) = unfolding.try_recurrence_report(&query, symbols, stride_limit);
    match compiled {
        RecurrenceCompilation::Complete(summary) => Start::Complete(Complete {
            family: Family::Recurrence(summary),
            unfolding,
        }),
        RecurrenceCompilation::Unsupported | RecurrenceCompilation::CapacityLimit => {
            Start::Pending(Search::new(unfolding, query))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::Answers,
        optimization_plan::Config,
        search::SearchStep,
        span::Span,
        store::{Node, Store},
        word_plan::WordSymbols,
    };

    fn start_only_productive(
        unfolding: Unfolding,
        query: Expr,
        productive: Option<crate::productive_source::Limits>,
    ) -> ProductiveQueryStart {
        start_query_with_productive(
            unfolding,
            query,
            GroundPlans {
                indexed_triangle: None,
                separator_path: None,
                nonlinear_pairs: None,
            },
            Plans {
                product: None,
                recurrence: None,
                word: None,
            },
            None,
            productive,
        )
    }

    #[test]
    fn productive_query_reports_exact_answers_after_a_bounded_pause() {
        use crate::eval::productive::Step;
        let mut arena = Store::new();
        let left = arena.alloc(Node::Sym(70));
        let right = arena.alloc(Node::Sym(71));
        let constraints = arena.alloc(Node::Nil);
        let fact = Expr::Span(Span {
            l: left,
            r: right,
            c: constraints,
        });
        let unfolding = Unfolding::new(
            arena,
            vec![
                Expr::Call(1),
                Expr::Or(Box::new(Expr::Call(0)), Box::new(fact)),
            ],
        );
        let ProductiveQueryStart::Productive(cursor) = start_only_productive(
            unfolding,
            Expr::Call(0),
            Some(crate::productive_source::Limits {
                definitions: 2,
                pairs: 2,
                body_nodes: 4,
            }),
        ) else {
            panic!("the finite cycle should be admitted");
        };
        assert_eq!(cursor.keys(), [0, 1]);
        assert_eq!(cursor.body_nodes(), 4);
        let first = cursor.advance(1);
        assert_eq!(first.edge_visits, 1);
        let Step::Pending(cursor) = first.step else {
            panic!("the second delivery still needs fuel");
        };
        let last = cursor.advance(1);
        assert_eq!(last.edge_visits, 1);
        let Step::Complete { answers, unfolding } = last.step else {
            panic!("the second delivery completes the table");
        };
        let Answers::Cons(span, tail) = answers else {
            panic!("the propagated pair is missing");
        };
        assert!(matches!(*tail, Answers::Nil));
        let mut arena = unfolding.into_arena();
        assert!(matches!(arena.inspect(span.l), Some(Node::Sym(70))));
        assert!(matches!(arena.inspect(span.r), Some(Node::Sym(71))));
    }

    #[test]
    fn productive_admission_preserves_the_pinned_fallback_and_invalidity() {
        use crate::eval::productive::Refusal;
        let limits = || crate::productive_source::Limits {
            definitions: 1,
            pairs: 1,
            body_nodes: 0,
        };
        let valid = Unfolding::new(Store::new(), vec![Expr::Zero]);
        let ProductiveQueryStart::Fallback(QueryStart::Pending(search), Some(Refusal::WorkLimit)) =
            start_only_productive(valid, Expr::Call(0), Some(limits()))
        else {
            panic!("the reached definition needs one body visit");
        };
        assert!(matches!(
            search.advance_pinned(),
            SearchStep::Emitted { depth: 0, .. } | SearchStep::Complete { depth: 0, .. }
        ));
        let invalid = Unfolding::new(Store::new(), vec![Expr::Zero]);
        assert!(matches!(
            start_only_productive(invalid, Expr::Call(1), Some(limits())),
            ProductiveQueryStart::Fallback(QueryStart::Invalid(_), None)
        ));
    }

    const SYMBOLS: WordSymbols = WordSymbols {
        nil: 10,
        zero: 11,
        one: 12,
    };

    fn prefix(arena: &mut Store, symbol: u32, successor: usize) -> Expr {
        let symbol = arena.alloc(Node::Sym(symbol));
        let variable = arena.root();
        let out = arena.alloc(Node::App(symbol, variable));
        let constraints = arena.alloc(Node::Nil);
        Expr::Seq(
            Box::new(Expr::Call(successor)),
            Box::new(Expr::Span(Span {
                l: variable,
                r: out,
                c: constraints,
            })),
        )
    }

    fn binary_fixture() -> (Store, Expr, TermId) {
        let mut arena = Store::new();
        let nil = arena.alloc(Node::Sym(SYMBOLS.nil));
        let constraints = arena.alloc(Node::Nil);
        let seed = Expr::Span(Span {
            l: nil,
            r: nil,
            c: constraints,
        });
        let zero = prefix(&mut arena, SYMBOLS.zero, 0);
        let one = prefix(&mut arena, SYMBOLS.one, 0);
        let body = Expr::Or(
            Box::new(seed),
            Box::new(Expr::Or(Box::new(zero), Box::new(one))),
        );
        (arena, body, nil)
    }

    fn grammar_query() -> Expr {
        Expr::And(Box::new(Expr::Call(0)), Box::new(Expr::Call(0)))
    }

    fn single_state() -> (Unfolding, Expr, TermId) {
        let (arena, body, nil) = binary_fixture();
        (Unfolding::new(arena, vec![body]), grammar_query(), nil)
    }

    fn word_plan(state_capacity: usize) -> WordConfig<'static> {
        WordConfig::Grammar {
            symbols: SYMBOLS,
            states: &[0],
            state_capacity,
        }
    }

    fn ground_chain() -> Unfolding {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(0));
        let b = arena.alloc(Node::Sym(1));
        let c = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let first = Expr::Span(Span { l: a, r: b, c: nil });
        let next = Expr::Span(Span { l: b, r: c, c: nil });
        let seed = Expr::Or(Box::new(first), Box::new(next));
        let cycle = Expr::Seq(Box::new(Expr::Call(0)), Box::new(Expr::Call(0)));
        let body = Expr::Or(Box::new(seed), Box::new(cycle));
        Unfolding::new(arena, vec![body])
    }

    fn plans_without_symbolic() -> Plans<'static> {
        Plans {
            product: None,
            recurrence: None,
            word: None,
        }
    }

    fn ground_path_input() -> (Unfolding, Expr) {
        let mut arena = Store::new();
        let start = arena.alloc(Node::Sym(0));
        let middle = arena.alloc(Node::Sym(1));
        let end = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let first = Expr::Span(Span { l: start, r: middle, c: nil });
        let last = Expr::Span(Span { l: middle, r: end, c: nil });
        let query = Expr::Seq(Box::new(first), Box::new(last));
        (Unfolding::new(arena, vec![]), query)
    }

    fn ground_path_config(cells: usize) -> GroundPlans {
        GroundPlans {
            indexed_triangle: Some(TriangleConfig { pair_capacity: 9, record_capacity: 9 }),
            nonlinear_pairs: Some(9),
            separator_path: Some(crate::separator_source::Limits {
                factors: 2,
                facts_per_factor: 1,
                cells,
            }),
        }
    }

    #[test]
    fn shared_startup_publishes_the_ground_path_after_the_earlier_plans_decline() {
        let (unfolding, query) = ground_path_input();
        let result = start_query(unfolding, query, ground_path_config(27), plans_without_symbolic(), None);
        let QueryStart::Ground { answers: Answers::Cons(span, tail), mut unfolding } = result else {
            panic!("the checked path should publish its projected endpoint pair");
        };
        assert!(matches!(*tail, Answers::Nil));
        assert!(matches!(unfolding.inspect(span.l), Some(Node::Sym(0))));
        assert!(matches!(unfolding.inspect(span.r), Some(Node::Sym(2))));
    }

    #[test]
    fn shared_startup_keeps_the_original_query_when_the_path_hits_its_cell_cap() {
        let (unfolding, query) = ground_path_input();
        let result = start_query(unfolding, query, ground_path_config(26), plans_without_symbolic(), None);
        let QueryStart::Pending(cursor) = result else {
            panic!("a declined path should return the original checked search at depth zero");
        };
        let SearchStep::Complete {
            depth: 0, answers: Answers::Cons(span, _), mut unfolding,
        } = cursor.advance_pinned() else {
            panic!("the pinned search should complete the retained ground composition");
        };
        assert!(matches!(unfolding.inspect(span.l), Some(Node::Sym(0))));
        assert!(matches!(unfolding.inspect(span.r), Some(Node::Sym(2))));
    }

    #[test]
    fn shared_startup_publishes_a_complete_nonlinear_ground_report() {
        let result = start_query(
            ground_chain(),
            Expr::Call(0),
            GroundPlans {
                indexed_triangle: Some(TriangleConfig {
                    pair_capacity: 0,
                    record_capacity: 0,
                }),
                nonlinear_pairs: Some(9),
                separator_path: None,
            },
            plans_without_symbolic(),
            None,
        );
        let QueryStart::Ground { mut answers, mut unfolding } = result else {
            panic!("expected a checked finite relation");
        };
        let mut pairs = Vec::new();
        while let Answers::Cons(span, tail) = answers {
            let Some(Node::Sym(left)) = unfolding.inspect(span.l) else {
                panic!("expected an original symbol");
            };
            let Some(Node::Sym(right)) = unfolding.inspect(span.r) else {
                panic!("expected an original symbol");
            };
            pairs.push((left, right));
            answers = *tail;
        }
        assert_eq!(pairs, [(0, 1), (1, 2), (0, 2)]);
    }

    #[test]
    fn shared_startup_preserves_the_pinned_cursor_when_ground_plans_decline() {
        let result = start_query(
            ground_chain(),
            Expr::Call(0),
            GroundPlans {
                indexed_triangle: None,
                nonlinear_pairs: Some(8),
                separator_path: None,
            },
            plans_without_symbolic(),
            None,
        );
        let QueryStart::Pending(cursor) = result else {
            panic!("capacity refusal should resume the original valid query");
        };
        assert!(matches!(cursor.advance_pinned(), SearchStep::Emitted { depth: 0, .. }));
    }

    #[test]
    fn emits_an_infinite_family_and_consumes_it_directly() {
        let (unfolding, q, nil) = single_state();
        let Start::Complete(mut report) = start(unfolding, q, Some(word_plan(1))) else {
            panic!("checked one-state grammar should emit a complete report");
        };
        assert!(matches!(report.family(), Family::Words(_)));
        assert_eq!(report.is_empty(0), Err(CapacityError::PairLimit));
        assert_eq!(report.accepts_word(&[true; 240]), Some(true));
        assert_eq!(
            report.classify_output(nil),
            Some(SourceObservation::Classified(true))
        );
        assert_eq!(report.is_empty(1), Ok(false));
        assert!(matches!(
            start(report.into_unfolding(), Expr::Zero, None),
            Start::Pending(_)
        ));
    }

    fn binary_pair(linked: bool) -> (Unfolding, Expr, TermId, TermId) {
        let (mut arena, body, nil) = binary_fixture();
        let symbol = arena.alloc(Node::Sym(SYMBOLS.one));
        let one = arena.alloc(Node::App(symbol, nil));
        let pair = Expr::Seq(
            Box::new(Expr::Conv(Box::new(grammar_query()))),
            Box::new(grammar_query()),
        );
        let query = if linked {
            let c = arena.alloc(Node::Nil);
            let identity = Expr::Span(Span {
                l: arena.root(),
                r: arena.root(),
                c,
            });
            Expr::And(Box::new(pair), Box::new(identity))
        } else {
            pair
        };
        (Unfolding::new(arena, vec![body]), query, nil, one)
    }

    fn word_pair_plan(pair_capacity: usize) -> WordPairConfig<'static> {
        WordPairConfig {
            states: &[0],
            symbols: SYMBOLS,
            row_capacity: 1,
            pair_capacity,
        }
    }

    #[test]
    fn typed_start_emits_and_queries_exact_word_pairs() {
        for linked in [false, true] {
            let (unfolding, query, nil, one) = binary_pair(linked);
            let Start::Complete(mut complete) =
                start_word_pair(unfolding, query, word_pair_plan(1))
            else {
                panic!("both endpoint generators compile to a complete pair family");
            };
            assert_eq!(complete.is_empty(0), Err(CapacityError::PairLimit));
            assert_eq!(complete.contains_word_pair(nil, one), Some(!linked));
            assert_eq!(complete.contains_word_pair(one, one), Some(true));
            assert_eq!(complete.accepts_word(&[true]), None);
            assert_eq!(complete.is_empty(1), Ok(false));
            let (Family::WordPairs(_), _) = complete.into_parts() else {
                panic!("the typed startup owns the symbolic word-pair report");
            };
        }
    }

    #[test]
    fn intersects_both_word_formats_without_losing_the_input_reports() {
        for linked in [false, true] {
            let (unfolding, query, nil, one) = binary_pair(linked);
            let Start::Complete(mut pairs) = start_word_pair(unfolding, query, word_pair_plan(1))
            else {
                panic!("expected a complete word-pair family");
            };
            let (unfolding, query, _) = single_state();
            let Start::Complete(words) = start(unfolding, query, Some(word_plan(1))) else {
                panic!("expected a complete word family");
            };
            assert!(matches!(
                pairs.family().intersect_regular(words.family(), 1),
                RegularIntersection::Limited(CapacityError::IndexLimit)
            ));
            assert_eq!(pairs.contains_word_pair(one, one), Some(true));
            assert_eq!(words.accepts_word(&[true]), Some(true));

            let RegularIntersection::Exact(forward, work) =
                pairs.family().intersect_regular(words.family(), 2)
            else {
                panic!("the endpoint products fit the bound");
            };
            let RegularIntersection::Exact(reverse, _) =
                words.family().intersect_regular(pairs.family(), 2)
            else {
                panic!("the mixed operation supports either order");
            };
            assert_eq!(work.left_visits, 2);
            assert_eq!(work.right_visits, 1);
            for report in [forward, reverse] {
                assert!(pairs.unfolding.contains_word_pair(&report, nil, nil));
                assert_eq!(pairs.unfolding.contains_word_pair(&report, nil, one), !linked);
                assert!(!pairs.unfolding.contains_word_pair(&report, one, one));
            }
        }
    }

    #[test]
    fn typed_word_pair_decline_preserves_or_reuses_the_validated_cursor() {
        let (unfolding, query, nil, _) = binary_pair(false);
        let Start::Pending(mut cursor) = start_word_pair(unfolding, query, word_pair_plan(0))
        else {
            panic!("capacity refusal keeps the original query ready for search");
        };
        assert!(matches!(cursor.inspect(nil), Some(Node::Sym(key)) if key == SYMBOLS.nil));
        assert!(matches!(
            cursor.advance(),
            SearchStep::Emitted { .. } | SearchStep::Complete { .. }
        ));

        let (unfolding, query, _) = single_state();
        let plans = Plans {
            product: None,
            recurrence: None,
            word: Some(word_plan(1)),
        };
        let Start::Complete(complete) =
            start_configured_with_word_pair(unfolding, query, plans, Some(word_pair_plan(1)))
        else {
            panic!("a word-pair shape decline falls through to the supported word plan");
        };
        assert!(matches!(complete.family(), Family::Words(_)));

        let (unfolding, _, _) = single_state();
        assert!(matches!(
            start_word_pair(unfolding, Expr::Call(7), word_pair_plan(1)),
            Start::Invalid(_)
        ));
    }

    fn no_ground_plans() -> GroundPlans {
        GroundPlans {
            indexed_triangle: None,
            nonlinear_pairs: None,
            separator_path: None,
        }
    }

    fn word_pair_union_plan(nodes: usize) -> WordPairUnionConfig<'static> {
        WordPairUnionConfig {
            states: &[0],
            symbols: SYMBOLS,
            limits: UnionLimits {
                nodes,
                clauses: 1,
                rows: 1,
                pairs: 1,
            },
        }
    }

    #[test]
    fn typed_word_pair_union_publishes_original_handle_membership() {
        let (unfolding, linked, nil, one) = binary_pair(true);
        let query = Expr::Or(Box::new(linked), Box::new(Expr::Zero));
        let WordPairUnionStart::Union(mut complete) = start_query_with_word_pair_union(
            unfolding,
            query,
            no_ground_plans(),
            plans_without_symbolic(),
            None,
            Some(word_pair_union_plan(3)),
        ) else {
            panic!("the linked source union fits the limits");
        };
        assert_eq!(complete.work().visited, 3);
        assert_eq!(complete.work().attempted, 1);
        assert_eq!(complete.is_empty(0), Err(CapacityError::PairLimit));
        assert!(complete.contains_word_pair(one, one));
        assert!(!complete.contains_word_pair(nil, one));
        assert_eq!(complete.is_empty(1), Ok(false));
        let (report, mut unfolding, work) = complete.into_parts();
        assert_eq!(work.visited, 3);
        assert!(unfolding.contains_word_pair_union(&report, nil, nil));
    }

    #[test]
    fn typed_word_pair_union_refusal_reuses_the_single_validation() {
        let (unfolding, query, _, _) = binary_pair(false);
        let QueryStart::Pending(original) = start_query(
            unfolding,
            query,
            no_ground_plans(),
            plans_without_symbolic(),
            None,
        ) else {
            panic!("without plans the source produces a cursor");
        };
        let expected_ticks = original.into_unfolding().ticks();

        let (unfolding, query, _, _) = binary_pair(false);
        let WordPairUnionStart::Fallback(QueryStart::Pending(cursor), None) =
            start_query_with_word_pair_union(
                unfolding,
                query,
                no_ground_plans(),
                plans_without_symbolic(),
                None,
                None,
            )
        else {
            panic!("a disabled union plan keeps the original cursor");
        };
        assert_eq!(cursor.into_unfolding().ticks(), expected_ticks);

        let (unfolding, query, nil, _) = binary_pair(false);
        let WordPairUnionStart::Fallback(
            QueryStart::Pending(mut cursor),
            Some((UnionRefusal::TreeLimit, work)),
        ) = start_query_with_word_pair_union(
            unfolding,
            query,
            no_ground_plans(),
            plans_without_symbolic(),
            None,
            Some(word_pair_union_plan(0)),
        ) else {
            panic!("the union refusal keeps the original cursor");
        };
        assert_eq!((work.visited, work.attempted), (0, 0));
        assert!(matches!(cursor.inspect(nil), Some(Node::Sym(key)) if key == SYMBOLS.nil));
        assert_eq!(cursor.into_unfolding().ticks(), expected_ticks + 1);

        let (unfolding, _, _, _) = binary_pair(false);
        assert!(matches!(
            start_query_with_word_pair_union(
                unfolding,
                Expr::Call(7),
                no_ground_plans(),
                plans_without_symbolic(),
                None,
                Some(word_pair_union_plan(3)),
            ),
            WordPairUnionStart::Fallback(QueryStart::Invalid(_), None)
        ));
    }

    #[test]
    fn typed_word_pair_union_refusal_can_select_the_existing_word_plan() {
        let (unfolding, query, _) = single_state();
        let output = start_query_with_word_pair_union(
            unfolding,
            query,
            no_ground_plans(),
            Plans {
                word: Some(word_plan(1)),
                ..plans_without_symbolic()
            },
            None,
            Some(word_pair_union_plan(1)),
        );
        let WordPairUnionStart::Fallback(
            QueryStart::Symbolic(complete),
            Some((UnionRefusal::Unsupported, work)),
        ) = output else {
            panic!("the word plan completes the original query on union refusal");
        };
        assert_eq!(work.attempted, 1);
        assert!(complete.accepts_word(&[true; 32]).unwrap());
    }

    fn recurrence() -> (Unfolding, TermId) {
        let mut arena = Store::new();
        let zero = arena.alloc(Node::Sym(10));
        let successor = arena.alloc(Node::Sym(11));
        let constraints = arena.alloc(Node::Nil);
        let variable = arena.root();
        let once = arena.alloc(Node::App(successor, variable));
        let twice = arena.alloc(Node::App(successor, once));
        let seed = Expr::Span(Span {
            l: zero,
            r: zero,
            c: constraints,
        });
        let edge = Expr::Span(Span {
            l: variable,
            r: twice,
            c: constraints,
        });
        let body = Expr::Or(
            Box::new(seed),
            Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(edge))),
        );
        (Unfolding::new(arena, vec![body]), zero)
    }

    #[test]
    fn emits_and_consumes_an_exact_recurrence_family() {
        let symbols = Symbols {
            zero: 10,
            successor: 11,
        };
        let (unfolding, _) = recurrence();
        assert!(matches!(
            start_recurrence(unfolding, Expr::Call(0), symbols, 1),
            Start::Pending(_)
        ));
        let (unfolding, zero) = recurrence();
        let Start::Complete(mut report) = start_recurrence(unfolding, Expr::Call(0), symbols, 2)
        else {
            panic!("two unary constructors fit the stride budget");
        };
        assert!(matches!(report.family(), Family::Recurrence(_)));
        assert_eq!(report.accepts_numeric(0, 800_000), Some(true));
        assert_eq!(report.accepts_numeric(0, 799_999), Some(false));
        assert_eq!(report.accepts_word(&[]), None);
        assert_eq!(report.is_empty(0), Ok(false));
        assert!(matches!(
            report.materialize_recurrence(4, 3),
            Some(Materialization::CapacityLimit)
        ));
        let Some(Materialization::Pair(_, end)) = report.materialize_recurrence(4, 4) else {
            panic!("four constructors fit the materialization budget");
        };
        assert_eq!(
            report.classify_recurrence(zero, end, 3),
            Some(Membership::CapacityLimit)
        );
        assert_eq!(
            report.classify_recurrence(zero, end, 4),
            Some(Membership::Decided(true))
        );
    }

    #[test]
    fn tries_independent_plans_after_one_source_check() {
        let options = Some(RecurrenceConfig {
            symbols: Symbols {
                zero: 10,
                successor: 11,
            },
            stride_limit: 2,
        });
        let (unfolding, _) = recurrence();
        let Start::Complete(summary) =
            start_plans(unfolding, Expr::Call(0), options, Some(word_plan(1)))
        else {
            panic!("the explicit recurrence plan should succeed");
        };
        assert_eq!(summary.accepts_numeric(0, 200), Some(true));

        let (unfolding, query, _) = single_state();
        let Start::Complete(summary) = start_plans(unfolding, query, options, Some(word_plan(1)))
        else {
            panic!("the word plan should succeed after the recurrence declines");
        };
        assert_eq!(summary.accepts_word(&[true; 8]), Some(true));

        let (unfolding, query, _) = single_state();
        assert!(matches!(
            start_plans(unfolding, query, options, Some(word_plan(0))),
            Start::Pending(_)
        ));
        let unfolding = Unfolding::new(Store::new(), Vec::new());
        assert!(matches!(
            start_plans(unfolding, Expr::Call(1), options, Some(word_plan(1))),
            Start::Invalid(_)
        ));
    }

    #[test]
    fn combined_entry_preserves_word_reports_when_the_product_is_inapplicable() {
        let (unfolding, query, _) = single_state();
        let plans = Plans {
            product: Some(ProductConfig {
                symbols: crate::finite_source::Symbols {
                    tuple: 20,
                    unit: 21,
                    bit: 22,
                    bit0: 23,
                    bit1: 24,
                    ne: 25,
                },
                inputs: 2,
                coordinate_capacity: 2,
            }),
            recurrence: None,
            word: Some(word_plan(1)),
        };
        let Start::Complete(complete) = start_configured(unfolding, query, plans) else {
            panic!("word planning must continue after the product recognizer declines");
        };
        assert!(matches!(complete.family(), Family::Words(_)));
        assert_eq!(complete.accepts_word(&[true, false, true]), Some(true));
    }

    #[test]
    fn keeps_a_cursor_on_decline_and_reports_invalid_source_separately() {
        let (unfolding, q, _) = single_state();
        assert!(matches!(
            start(unfolding, q, Some(word_plan(0))),
            Start::Pending(_)
        ));
        let unfolding = Unfolding::new(Store::new(), Vec::new());
        let Start::Invalid(unfolding) = start(unfolding, Expr::Call(1), Some(word_plan(1))) else {
            panic!("an undefined call must fail validation");
        };
        let Start::Pending(search) = start(unfolding, Expr::Zero, Some(word_plan(1))) else {
            panic!("the unsupported query should retain a resumable cursor");
        };
        let config = Config {
            root_fuel: 0,
            pair_capacity: 0,
            boolean: None,
            word: Some(word_plan(1)),
        };
        assert!(matches!(
            search.advance_optimized(&[], config),
            SearchStep::Complete {
                depth: 0,
                answers: Answers::Nil,
                ..
            }
        ));
    }
}
