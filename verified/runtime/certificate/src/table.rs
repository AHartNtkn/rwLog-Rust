//! Derivation and closure certificates for tabled demands.

use crate::family_spans::{
    residual_disequality, residual_refutes, Operand, SpanWork, SpanWorkStep,
};
use crate::ground::{self, Scope, Seed};
use crate::machine::{Binary, Input, Row as SpanRow};
use crate::sort_reduction::{ReductionStep, RowSortReduction};
use crate::source::{Instruction, Window, APPLICATION, SYMBOL};
use crate::span_match::{
    memo_pair, new_memo, pattern_node, sort_requirement, Binding, PatternArena,
};
use rwlog_graph::lowering::{stack_pop, stack_push, Stack};
use rwlog_term::Node;

pub type Pair = (usize, usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum Endpoint {
    Ground(usize),
    /// Projection of a checked span onto its physical left or right endpoint.
    Projected(usize, bool),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct DemandKey {
    pub instruction: usize,
    pub left: Option<Endpoint>,
    pub right: Option<Endpoint>,
}

#[derive(Clone, Copy)]
pub struct SeedProjection {
    pub span: usize,
    pub endpoint_right: bool,
    pub demand_right: bool,
}

impl SeedProjection {
    pub fn operand(self) -> RowValue {
        RowValue::Span(self.span, self.endpoint_right == self.demand_right)
    }
}

impl DemandKey {
    pub fn unbound(instruction: usize) -> Self {
        Self {
            instruction,
            left: None,
            right: None,
        }
    }

    pub fn at(self, instruction: usize) -> Self {
        Self {
            instruction,
            left: self.left,
            right: self.right,
        }
    }

    pub fn converse_at(self, instruction: usize) -> Self {
        Self {
            instruction,
            left: self.right,
            right: self.left,
        }
    }

    pub fn sequence_start(self, instruction: usize, reverse: bool) -> Self {
        if reverse {
            Self {
                instruction,
                left: None,
                right: self.right,
            }
        } else {
            Self {
                instruction,
                left: self.left,
                right: None,
            }
        }
    }

    pub fn sequence_follow(self, instruction: usize, outer: RowValue, reverse: bool) -> Self {
        let middle = match outer {
            RowValue::Ground((left, right)) => Endpoint::Ground(if reverse { left } else { right }),
            RowValue::Span(span, flipped) if reverse => Endpoint::Projected(span, flipped),
            RowValue::Span(span, true) => Endpoint::Projected(span, false),
            RowValue::Span(span, false) => Endpoint::Projected(span, true),
        };
        if reverse {
            Self {
                instruction,
                left: self.left,
                right: Some(middle),
            }
        } else {
            Self {
                instruction,
                left: Some(middle),
                right: self.right,
            }
        }
    }

    pub fn accepts(self, pair: Pair) -> bool {
        matches_endpoint(self.left, pair.0) && matches_endpoint(self.right, pair.1)
    }

    pub fn seed_projection(self, demand_right: bool) -> Option<SeedProjection> {
        let endpoint = if demand_right { self.right } else { self.left };
        match endpoint {
            Some(Endpoint::Projected(span, endpoint_right)) => Some(SeedProjection {
                span,
                endpoint_right,
                demand_right,
            }),
            _ => None,
        }
    }
}

/// Prefer a ground outer endpoint or a known finite seed for the first request.
pub fn sequence_reverse(scope: Scope<'_>, key: DemandKey, left: usize, right: usize) -> bool {
    if matches!(key.left, Some(Endpoint::Ground(_))) {
        return false;
    }
    if matches!(key.right, Some(Endpoint::Ground(_))) {
        return true;
    }
    if matches!(ground::seed(scope, left), Seed::Unsupported) {
        return !matches!(ground::seed(scope, right), Seed::Unsupported);
    }
    false
}

pub fn sequence_pair(first: Pair, second: Pair, reverse: bool) -> Pair {
    if reverse {
        (second.0, first.1)
    } else {
        (first.0, second.1)
    }
}

#[derive(Clone, Copy)]
pub enum Reason {
    Leaf,
    One(usize),
    Both(usize, usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum RowValue {
    Ground(Pair),
    /// A borrowed scoped row and its orientation.
    Span(usize, bool),
}

impl RowValue {
    pub fn ground(self) -> Option<Pair> {
        match self {
            Self::Ground(pair) => Some(pair),
            Self::Span(_, _) => None,
        }
    }

    pub fn converse(self) -> Self {
        match self {
            Self::Ground((left, right)) => Self::Ground((right, left)),
            Self::Span(row, reverse) => Self::Span(row, !reverse),
        }
    }
}

#[derive(Clone, Copy)]
enum CompareSpanStep {
    Pending,
    Equal,
    Different,
}

pub(crate) struct CompareSpan {
    pending: Stack<Pair>,
    matched: Vec<Binding>,
    first_node: usize,
    first: SpanRow,
    second: SpanRow,
    guard: usize,
}

impl CompareSpan {
    fn new(first: SpanRow, second: SpanRow, first_node: usize) -> Option<Self> {
        if first.width != second.width || first.visible_width != second.visible_width {
            return None;
        }
        let Some(length) = first.end_guard.checked_sub(first.first_guard) else {
            return None;
        };
        let Some(other_length) = second.end_guard.checked_sub(second.first_guard) else {
            return None;
        };
        if length != other_length {
            return None;
        }
        let mut pending = Stack {
            slots: Vec::new(),
            used: 0,
        };
        stack_push(&mut pending, (first.right, second.right));
        stack_push(&mut pending, (first.left, second.left));
        Some(Self {
            pending,
            matched: new_memo(),
            first_node,
            first,
            second,
            guard: 0,
        })
    }

    fn step(&mut self, expected: &Replay, advertised: &TableArena) -> CompareSpanStep {
        self.step_in(
            &expected.nodes,
            &expected.guards,
            &advertised.nodes,
            &advertised.guards,
        )
    }

    fn step_in(
        &mut self,
        expected_nodes: &[Node],
        expected_guards: &[usize],
        advertised_nodes: &[Node],
        advertised_guards: &[usize],
    ) -> CompareSpanStep {
        let Some((left, right)) = stack_pop(&mut self.pending) else {
            if self.guard >= self.first.end_guard - self.first.first_guard {
                if self.second.end_guard > advertised_guards.len() {
                    return CompareSpanStep::Different;
                }
                return CompareSpanStep::Equal;
            }
            let first = self.first.first_guard + self.guard;
            let second = self.second.first_guard + self.guard;
            let (Some(&a), Some(&b)) = (expected_guards.get(first), advertised_guards.get(second))
            else {
                return CompareSpanStep::Different;
            };
            stack_push(&mut self.pending, (a, b));
            self.guard += 1;
            return CompareSpanStep::Pending;
        };
        let (Some(&a), Some(&b)) = (expected_nodes.get(left), advertised_nodes.get(right)) else {
            return CompareSpanStep::Different;
        };
        let Some(local) = left.checked_sub(self.first_node) else {
            return CompareSpanStep::Different;
        };
        match memo_pair(&mut self.matched, local, right, advertised_nodes.len()) {
            Some(true) => return CompareSpanStep::Pending,
            None => return CompareSpanStep::Different,
            Some(false) => (),
        }
        match (a, b) {
            (Node::Sym(a), Node::Sym(b)) | (Node::Var(a), Node::Var(b)) if a == b => {
                CompareSpanStep::Pending
            }
            (Node::App(f, a), Node::App(g, b))
                if f < left && a < left && g < right && b < right =>
            {
                stack_push(&mut self.pending, (a, b));
                stack_push(&mut self.pending, (f, g));
                CompareSpanStep::Pending
            }
            _ => CompareSpanStep::Different,
        }
    }
}

pub struct TableArena {
    pub nodes: Vec<Node>,
    pub guards: Vec<usize>,
    pub spans: Vec<SpanRow>,
}

#[derive(Clone, Copy)]
pub struct Fact {
    pub demand: DemandKey,
    pub value: RowValue,
    pub reason: Reason,
}

#[derive(Clone, Copy)]
pub struct Row {
    pub value: RowValue,
    pub fact: usize,
}

pub struct DemandRows {
    pub demand: DemandKey,
    pub rows: Vec<Row>,
}

pub struct TableClaim {
    pub facts: Vec<Fact>,
    /// Sorted by instruction and endpoint restrictions. Absent demands are outside the closed graph.
    pub demands: Vec<DemandRows>,
    pub arena: Option<TableArena>,
    pub products: Vec<Product>,
    /// Scoped endpoint refutations, sorted by demand.
    pub clashes: Vec<SeedClash>,
    /// False follows a function and true follows an argument.
    pub clash_paths: Vec<bool>,
}

pub struct SeedClash {
    pub demand: DemandKey,
    pub right: bool,
    pub reason: SeedConflict,
}

#[derive(Clone, Copy)]
pub enum SeedConflict {
    Constructor(Window),
    Sort {
        path: Window,
        source_guard: usize,
        bound_guard: Option<usize>,
    },
    SharedSort {
        path: Window,
        other_path: Window,
        first_guard: usize,
        second_guard: Option<usize>,
    },
}

impl SeedConflict {
    fn path(self) -> Window {
        match self {
            Self::Constructor(path) | Self::Sort { path, .. } | Self::SharedSort { path, .. } => {
                path
            }
        }
    }
}

#[derive(Clone, Copy)]
pub struct EndpointGuards {
    pub term: usize,
    pub window: Window,
}

impl EndpointGuards {
    pub fn source(input: &Input, key: DemandKey, right: bool) -> Option<Self> {
        match input.instructions.get(key.instruction) {
            Some(&Instruction::Span {
                left,
                right: last,
                guards,
            }) => Some(Self {
                term: if right { last } else { left },
                window: guards,
            }),
            _ => None,
        }
    }

    pub fn projected(arena: &TableArena, key: DemandKey, right: bool) -> Option<Self> {
        let bound = if right { key.right } else { key.left };
        let Some(Endpoint::Projected(span, select_right)) = bound else {
            return None;
        };
        let Some(row) = arena.spans.get(span) else {
            return None;
        };
        Some(Self {
            term: if select_right { row.right } else { row.left },
            window: Window {
                first: row.first_guard,
                end: row.end_guard,
            },
        })
    }

    fn requirement(
        self,
        automaton: &ground::Automaton,
        pattern: PatternArena<'_>,
        guards: &[usize],
        offset: usize,
    ) -> Option<(usize, usize)> {
        let Some(index) = self.window.first.checked_add(offset) else {
            return None;
        };
        if index >= self.window.end {
            return None;
        }
        let Some(&guard) = guards.get(index) else {
            return None;
        };
        sort_requirement(automaton, pattern, guard)
    }

    fn column(
        self,
        automaton: &ground::Automaton,
        pattern: PatternArena<'_>,
        guards: &[usize],
        offset: usize,
    ) -> Option<usize> {
        match self.requirement(automaton, pattern, guards, offset) {
            Some((term, column)) if term == self.term => Some(column),
            _ => None,
        }
    }

    pub fn source_requirement(self, scope: Scope<'_>, offset: usize) -> Option<(usize, usize)> {
        self.requirement(
            scope.automaton,
            PatternArena::Source(&scope.input.terms),
            &scope.input.guards,
            offset,
        )
    }

    pub fn projected_requirement(
        self,
        scope: Scope<'_>,
        arena: &TableArena,
        offset: usize,
    ) -> Option<(usize, usize)> {
        self.requirement(
            scope.automaton,
            PatternArena::Generated(&arena.nodes),
            &arena.guards,
            offset,
        )
    }

    fn source_column(self, scope: Scope<'_>, offset: usize) -> Option<usize> {
        self.column(
            scope.automaton,
            PatternArena::Source(&scope.input.terms),
            &scope.input.guards,
            offset,
        )
    }

    fn projected_column(
        self,
        scope: Scope<'_>,
        arena: &TableArena,
        offset: usize,
    ) -> Option<usize> {
        self.column(
            scope.automaton,
            PatternArena::Generated(&arena.nodes),
            &arena.guards,
            offset,
        )
    }
}

#[derive(Clone, Copy)]
pub enum SortProbe {
    Ground(usize, usize),
    Projected(usize, usize, usize, usize),
}

pub enum SortProbeStep {
    Pending(SortProbe),
    Refuted,
    Possible,
}

impl SortProbe {
    fn projected_column_for(
        scope: Scope<'_>,
        arena: Option<&TableArena>,
        key: DemandKey,
        right: bool,
        port: PatternPort,
        offset: usize,
    ) -> Option<usize> {
        let PatternPort::Arena(term) = port else {
            return None;
        };
        let Some(arena) = arena else { return None };
        let Some(endpoint) = EndpointGuards::projected(arena, key, right) else {
            return None;
        };
        let endpoint = EndpointGuards { term, ..endpoint };
        endpoint.projected_column(scope, arena, offset)
    }

    fn against_bound(
        scope: Scope<'_>,
        arena: Option<&TableArena>,
        key: DemandKey,
        right: bool,
        port: PatternPort,
        first: usize,
        guard: Option<usize>,
    ) -> Option<Self> {
        match guard {
            None => match port {
                PatternPort::Source(term) if is_ground(scope.input, term) => {
                    Some(Self::Ground(first, term))
                }
                _ => None,
            },
            Some(offset) => {
                let Some(second) =
                    Self::projected_column_for(scope, arena, key, right, port, offset)
                else {
                    return None;
                };
                let Some(end) = ground::column_size(scope.automaton, first) else {
                    return None;
                };
                Some(Self::Projected(first, second, 0, end))
            }
        }
    }

    pub fn new(
        scope: Scope<'_>,
        arena: Option<&TableArena>,
        key: DemandKey,
        right: bool,
        pair: PatternPair,
        source_guard: usize,
        bound_guard: Option<usize>,
    ) -> Option<Self> {
        let Some(source) = EndpointGuards::source(scope.input, key, right) else {
            return None;
        };
        let source = EndpointGuards {
            term: pair.source,
            ..source
        };
        let Some(first) = source.source_column(scope, source_guard) else {
            return None;
        };
        Self::against_bound(scope, arena, key, right, pair.bound, first, bound_guard)
    }

    pub fn shared(
        scope: Scope<'_>,
        arena: Option<&TableArena>,
        key: DemandKey,
        right: bool,
        first: PatternPair,
        second: PatternPair,
        first_guard: usize,
        second_guard: Option<usize>,
    ) -> Option<Self> {
        if first.source != second.source {
            return None;
        }
        let Some(column) =
            Self::projected_column_for(scope, arena, key, right, first.bound, first_guard)
        else {
            return None;
        };
        Self::against_bound(
            scope,
            arena,
            key,
            !right,
            second.bound,
            column,
            second_guard,
        )
    }

    pub fn step(self, scope: Scope<'_>) -> SortProbeStep {
        match self {
            Self::Ground(column, term) => {
                let Some(state) = ground::source_state(scope.automaton, term) else {
                    return SortProbeStep::Possible;
                };
                match ground::column_member(scope.automaton, column, state) {
                    Some(false) => SortProbeStep::Refuted,
                    _ => SortProbeStep::Possible,
                }
            }
            Self::Projected(first, second, state, end) => {
                if state >= end {
                    return SortProbeStep::Refuted;
                }
                if matches!(
                    ground::column_member(scope.automaton, first, state),
                    Some(false)
                ) || matches!(
                    ground::column_member(scope.automaton, second, state),
                    Some(false)
                ) {
                    SortProbeStep::Pending(Self::Projected(first, second, state + 1, end))
                } else {
                    SortProbeStep::Possible
                }
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum PatternPort {
    Source(usize),
    Arena(usize),
}

impl PatternPort {
    fn node(self, input: &Input, arena: Option<&TableArena>) -> Option<Node> {
        match self {
            Self::Source(id) => pattern_node(PatternArena::Source(&input.terms), id),
            Self::Arena(id) => match arena {
                Some(arena) => pattern_node(PatternArena::Generated(&arena.nodes), id),
                None => None,
            },
        }
    }

    fn child(self, id: usize) -> Self {
        match self {
            Self::Source(_) => Self::Source(id),
            Self::Arena(_) => Self::Arena(id),
        }
    }

    fn index(self) -> usize {
        match self {
            Self::Source(id) | Self::Arena(id) => id,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct PatternPair {
    pub source: usize,
    pub bound: PatternPort,
}

pub enum PatternStep {
    Stop,
    Clash,
    Branch(PatternPair, PatternPair),
}

impl PatternPair {
    pub fn new(
        input: &Input,
        arena: Option<&TableArena>,
        key: DemandKey,
        right: bool,
    ) -> Option<Self> {
        let Some(&Instruction::Span {
            left, right: last, ..
        }) = input.instructions.get(key.instruction)
        else {
            return None;
        };
        let (source, endpoint) = if right {
            (last, key.right)
        } else {
            (left, key.left)
        };
        let bound = match endpoint {
            Some(Endpoint::Ground(term)) if is_ground(input, term) => PatternPort::Source(term),
            Some(Endpoint::Projected(span, right)) => {
                let Some(arena) = arena else { return None };
                let Some(row) = arena.spans.get(span) else {
                    return None;
                };
                PatternPort::Arena(if right { row.right } else { row.left })
            }
            _ => return None,
        };
        Some(Self { source, bound })
    }

    pub fn compare(self, input: &Input, arena: Option<&TableArena>) -> PatternStep {
        match (
            PatternPort::Source(self.source).node(input, arena),
            self.bound.node(input, arena),
        ) {
            (Some(Node::Sym(a)), Some(Node::Sym(b))) if a != b => PatternStep::Clash,
            (Some(Node::App(_, _)), Some(Node::Sym(_)))
            | (Some(Node::Sym(_)), Some(Node::App(_, _))) => PatternStep::Clash,
            (Some(Node::App(f, a)), Some(Node::App(g, b)))
                if f < self.source
                    && a < self.source
                    && g < self.bound.index()
                    && b < self.bound.index() =>
            {
                PatternStep::Branch(
                    Self {
                        source: f,
                        bound: self.bound.child(g),
                    },
                    Self {
                        source: a,
                        bound: self.bound.child(b),
                    },
                )
            }
            _ => PatternStep::Stop,
        }
    }
}

#[derive(Clone, Copy)]
pub struct Product {
    pub compose: bool,
    pub first: RowValue,
    pub second: RowValue,
    pub output: usize,
}

/// Reconstructed rows stay in the same DAG for subsequent derivations.
pub(crate) struct Replay {
    nodes: Vec<Node>,
    guards: Vec<usize>,
    rows: Vec<Option<SpanRow>>,
}

impl Replay {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            guards: Vec::new(),
            rows: Vec::new(),
        }
    }

    fn step(&mut self, input: &Input, work: SpanWork) -> SpanWorkStep {
        work.step(input, &mut self.nodes, &mut self.guards)
    }

    fn operand(&self, input: &Input, value: RowValue) -> Option<Operand> {
        match value {
            RowValue::Ground((left, right))
                if is_ground(input, left) && is_ground(input, right) =>
            {
                Some(Operand::Ground(left, right))
            }
            RowValue::Ground(_) => None,
            RowValue::Span(span, reverse) => match self.rows.get(span) {
                Some(&Some(row)) => Some(Operand::Scoped(row.oriented(reverse))),
                _ => None,
            },
        }
    }

    fn projected_operand(
        &self,
        input: &Input,
        key: DemandKey,
        right: bool,
    ) -> Option<Option<Operand>> {
        match key.seed_projection(right) {
            None => Some(None),
            Some(projection) => match self.operand(input, projection.operand()) {
                None => None,
                Some(operand) => Some(Some(operand)),
            },
        }
    }
}

pub struct ProjectedSeedWork {
    stage: ProjectedSeedStage,
}

enum ProjectedSeedStage {
    Fuse(SpanWork, usize, Option<Operand>),
    Reduce(RowSortReduction),
}

pub enum ProjectedSeedStep {
    Pending(ProjectedSeedWork),
    Refuted,
    Possible,
}

impl ProjectedSeedWork {
    pub fn new(
        source: SpanRow,
        left: Option<Operand>,
        right: Option<Operand>,
        first_node: usize,
        first_guard: usize,
    ) -> Option<Self> {
        let source = Operand::Scoped(source);
        if let Some(left) = left {
            return Self::fuse(left, source, right, first_node, first_guard);
        }
        match right {
            Some(right) => Self::fuse(source, right, None, first_node, first_guard),
            None => None,
        }
    }

    fn fuse(
        first: Operand,
        second: Operand,
        suffix: Option<Operand>,
        first_node: usize,
        first_guard: usize,
    ) -> Option<Self> {
        match SpanWork::operands(Binary::Compose, first, second, first_guard) {
            Some(work) => Some(Self {
                stage: ProjectedSeedStage::Fuse(work, first_node, suffix),
            }),
            None => None,
        }
    }

    pub fn is_fusing(&self) -> bool {
        matches!(self.stage, ProjectedSeedStage::Fuse(..))
    }

    /// Use the actual projected row's scope and guards during composition.
    pub fn step(
        self,
        scope: Scope<'_>,
        nodes: &mut Vec<Node>,
        guards: &mut Vec<usize>,
    ) -> ProjectedSeedStep {
        match self.stage {
            ProjectedSeedStage::Fuse(work, first_node, suffix) => {
                match work.step(scope.input, nodes, guards) {
                    SpanWorkStep::Pending(work) => ProjectedSeedStep::Pending(Self {
                        stage: ProjectedSeedStage::Fuse(work, first_node, suffix),
                    }),
                    SpanWorkStep::Ready(row) => match suffix {
                        Some(right) => match Self::fuse(
                            Operand::Scoped(row),
                            right,
                            None,
                            nodes.len(),
                            guards.len(),
                        ) {
                            Some(work) => ProjectedSeedStep::Pending(work),
                            None => ProjectedSeedStep::Possible,
                        },
                        None => match RowSortReduction::new(row, first_node, nodes.len()) {
                            Some(work) => ProjectedSeedStep::Pending(Self {
                                stage: ProjectedSeedStage::Reduce(work),
                            }),
                            None => ProjectedSeedStep::Possible,
                        },
                    },
                    SpanWorkStep::Empty => ProjectedSeedStep::Refuted,
                    SpanWorkStep::Unavailable | SpanWorkStep::DiscardReadback => {
                        ProjectedSeedStep::Possible
                    }
                }
            }
            ProjectedSeedStage::Reduce(mut work) => match work.step(scope, nodes, guards) {
                ReductionStep::Pending => ProjectedSeedStep::Pending(Self {
                    stage: ProjectedSeedStage::Reduce(work),
                }),
                ReductionStep::Refuted => ProjectedSeedStep::Refuted,
                ReductionStep::Possible => ProjectedSeedStep::Possible,
            },
        }
    }
}

pub(crate) struct CheckState {
    pub(crate) scan: Scan,
    replay: Replay,
}

impl CheckState {
    pub(crate) fn new() -> Self {
        Self {
            scan: Scan::Initial,
            replay: Replay::new(),
        }
    }
}

pub(crate) enum Scan {
    Initial,
    Fact(usize),
    Produce {
        index: usize,
        span: usize,
        first_node: usize,
        work: SpanWork,
    },
    Compare {
        index: usize,
        span: usize,
        comparison: CompareSpan,
    },
    Record {
        index: usize,
        span: usize,
        row: SpanRow,
    },
    Row(usize, usize),
    RowsDone,
    Closure(usize),
    RefuteSeed(usize, usize, usize, PatternPair, Option<PatternPair>),
    RefuteSort(usize, SortProbe),
    ReadSeedGuards(usize, usize, SpanWork),
    ReduceSeedGuards(usize, SpanRow, RowSortReduction),
    CheckProjectedSeed(usize, ProjectedSeedWork),
    Copy {
        demand: usize,
        source: usize,
        row: usize,
        next: Option<usize>,
        converse: bool,
    },
    Meet {
        demand: usize,
        first: usize,
        second: usize,
        row: usize,
    },
    ProductMeet {
        demand: usize,
        left: usize,
        right: usize,
        row: usize,
        peer: Option<usize>,
    },
    Join {
        demand: usize,
        outer: usize,
        inner: usize,
        reverse: bool,
        row: usize,
        bucket: Option<(usize, usize)>,
    },
    CloseProduct {
        cursor: ProductCursor,
        expected: Option<usize>,
        first_node: usize,
        work: SpanWork,
    },
    CompareProduct {
        cursor: ProductCursor,
        comparison: CompareSpan,
    },
    RefuteProduct {
        cursor: ProductCursor,
        row: SpanRow,
        guard: usize,
        first_node: usize,
    },
    CompareGuard {
        cursor: ProductCursor,
        row: SpanRow,
        guard: usize,
        comparison: CompareSpan,
    },
    ReduceProductSort(ProductCursor, SpanRow, RowSortReduction),
    Accepted,
    Rejected,
}

#[derive(Clone, Copy)]
pub(crate) enum ProductCursor {
    Meet {
        demand: usize,
        left: usize,
        right: usize,
        row: usize,
        peer: usize,
    },
    Join {
        demand: usize,
        outer: usize,
        inner: usize,
        reverse: bool,
        row: usize,
        source: usize,
        position: usize,
    },
}

impl ProductCursor {
    fn demand(self) -> usize {
        match self {
            Self::Meet { demand, .. } | Self::Join { demand, .. } => demand,
        }
    }

    fn resume(self) -> Scan {
        match self {
            Self::Meet {
                demand,
                left,
                right,
                row,
                peer,
            } => Scan::ProductMeet {
                demand,
                left,
                right,
                row,
                peer: Some(peer + 1),
            },
            Self::Join {
                demand,
                outer,
                inner,
                reverse,
                row,
                source,
                position,
            } => Scan::Join {
                demand,
                outer,
                inner,
                reverse,
                row,
                bucket: Some((source, position + 1)),
            },
        }
    }
}

fn matches_endpoint(bound: Option<Endpoint>, term: usize) -> bool {
    match bound {
        Some(Endpoint::Ground(required)) => required == term,
        // Projected restrictions are interpreted on the demand at delivery.
        // A retained row can have instances beyond that restriction.
        Some(Endpoint::Projected(_, _)) | None => true,
    }
}

fn is_ground(input: &Input, term: usize) -> bool {
    matches!(input.term_ground.get(term), Some(&true))
}

fn valid_bound(input: &Input, bound: Option<Endpoint>) -> bool {
    match bound {
        Some(Endpoint::Ground(term)) => is_ground(input, term),
        Some(Endpoint::Projected(_, _)) | None => true,
    }
}

fn ground_conflict(input: &Input, bound: usize, pattern: usize) -> bool {
    if is_ground(input, pattern) {
        return pattern != bound;
    }
    let Some(&(APPLICATION, function, _)) = input.terms.get(pattern) else {
        return false;
    };
    match input.terms.get(bound) {
        Some(&(SYMBOL, _, _)) => true,
        Some(&(APPLICATION, fixed, _)) => match (
            ground::symbol(input, function),
            ground::symbol(input, fixed),
        ) {
            (Some(pattern_head), Some(bound_head)) => pattern_head != bound_head,
            _ => false,
        },
        _ => false,
    }
}

fn projected_conflict(
    input: &Input,
    arena: &TableArena,
    span: usize,
    right: bool,
    pattern: usize,
) -> bool {
    let Some(row) = arena.spans.get(span) else {
        return false;
    };
    let bound = if right { row.right } else { row.left };
    match (arena.nodes.get(bound), input.terms.get(pattern)) {
        (Some(&Node::Sym(left)), Some(&(SYMBOL, right, _))) => left != right,
        (Some(&Node::Sym(_)), Some(&(APPLICATION, _, _)))
        | (Some(&Node::App(_, _)), Some(&(SYMBOL, _, _))) => true,
        (Some(&Node::App(first, _)), Some(&(APPLICATION, second, _))) => {
            match (arena.nodes.get(first), ground::symbol(input, second)) {
                (Some(&Node::Sym(left)), Some(right)) => left != right,
                _ => false,
            }
        }
        _ => false,
    }
}

fn endpoint_conflict(
    input: &Input,
    arena: Option<&TableArena>,
    bound: Option<Endpoint>,
    pattern: usize,
) -> bool {
    match bound {
        Some(Endpoint::Ground(term)) => ground_conflict(input, term, pattern),
        Some(Endpoint::Projected(span, right)) => match arena {
            Some(arena) => projected_conflict(input, arena, span, right, pattern),
            None => false,
        },
        None => false,
    }
}

/// A mismatch on a known endpoint is decisive before evaluating the other endpoint or guards.
pub fn restricted_seed(scope: Scope<'_>, arena: Option<&TableArena>, key: DemandKey) -> Seed {
    let input = scope.input;
    let Some(&Instruction::Span { left, right, .. }) = input.instructions.get(key.instruction)
    else {
        return Seed::Unsupported;
    };
    if !valid_bound(input, key.left) || !valid_bound(input, key.right) {
        return Seed::Unsupported;
    }
    if endpoint_conflict(input, arena, key.left, left) {
        return Seed::Empty;
    }
    if endpoint_conflict(input, arena, key.right, right) {
        return Seed::Empty;
    }
    ground::seed(scope, key.instruction)
}

fn endpoint_equal(left: Option<Endpoint>, right: Option<Endpoint>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(Endpoint::Ground(left)), Some(Endpoint::Ground(right))) => left == right,
        (Some(Endpoint::Projected(left, lr)), Some(Endpoint::Projected(right, rr))) => {
            left == right && lr == rr
        }
        _ => false,
    }
}

fn endpoint_less(left: Option<Endpoint>, right: Option<Endpoint>) -> bool {
    match (left, right) {
        (None, Some(_)) => true,
        (Some(Endpoint::Ground(left)), Some(Endpoint::Ground(right))) => left < right,
        (Some(Endpoint::Ground(_)), Some(Endpoint::Projected(_, _))) => true,
        (Some(Endpoint::Projected(left, lr)), Some(Endpoint::Projected(right, rr))) => {
            left < right || (left == right && !lr && rr)
        }
        _ => false,
    }
}

fn key_equal(left: DemandKey, right: DemandKey) -> bool {
    left.instruction == right.instruction
        && endpoint_equal(left.left, right.left)
        && endpoint_equal(left.right, right.right)
}

fn key_less(left: DemandKey, right: DemandKey) -> bool {
    if left.instruction != right.instruction {
        left.instruction < right.instruction
    } else if !endpoint_equal(left.left, right.left) {
        endpoint_less(left.left, right.left)
    } else {
        endpoint_less(left.right, right.right)
    }
}

fn equal(left: Pair, right: Pair) -> bool {
    left.0 == right.0 && left.1 == right.1
}

fn earlier(facts: &[Fact], index: usize, premise: usize) -> Option<Fact> {
    if premise >= index {
        return None;
    }
    match facts.get(premise) {
        Some(&fact) => Some(fact),
        None => None,
    }
}

fn derived(scope: Scope<'_>, facts: &[Fact], index: usize, fact: Fact) -> bool {
    let input = scope.input;
    let demand = fact.demand;
    if !accepts_value(demand, fact.value) {
        return false;
    }
    let Some(&instruction) = input.instructions.get(demand.instruction) else {
        return false;
    };
    match fact.reason {
        Reason::Leaf => {
            if let Seed::Pair(a, b) = restricted_seed(scope, None, demand) {
                value_equal(fact.value, RowValue::Ground((a, b)))
            } else {
                false
            }
        }
        Reason::One(premise) => {
            let Some(premise) = earlier(facts, index, premise) else {
                return false;
            };
            match instruction {
                Instruction::Or { left, right } => {
                    (key_equal(premise.demand, demand.at(left))
                        || key_equal(premise.demand, demand.at(right)))
                        && value_equal(premise.value, fact.value)
                }
                Instruction::Conv { body } => {
                    key_equal(premise.demand, demand.converse_at(body))
                        && value_equal(premise.value.converse(), fact.value)
                }
                Instruction::Call { definition } => match input.bodies.get(definition) {
                    Some(&body) => {
                        key_equal(premise.demand, demand.at(body))
                            && value_equal(premise.value, fact.value)
                    }
                    None => false,
                },
                _ => false,
            }
        }
        Reason::Both(left_id, right_id) => {
            let Some(left) = earlier(facts, index, left_id) else {
                return false;
            };
            let Some(right) = earlier(facts, index, right_id) else {
                return false;
            };
            let (Some(first), Some(second), Some(pair)) = (
                left.value.ground(),
                right.value.ground(),
                fact.value.ground(),
            ) else {
                return false;
            };
            match instruction {
                Instruction::And { left: a, right: b } => {
                    key_equal(left.demand, demand.at(a))
                        && key_equal(right.demand, demand.at(b))
                        && equal(first, pair)
                        && equal(second, pair)
                }
                Instruction::Seq { left: a, right: b } => {
                    left.demand.instruction == a
                        && right.demand.instruction == b
                        && first.1 == second.0
                        && equal((first.0, second.1), pair)
                }
                _ => false,
            }
        }
    }
}

fn less(left: Pair, right: Pair) -> bool {
    left.0 < right.0 || (left.0 == right.0 && left.1 < right.1)
}

fn value_less(left: RowValue, right: RowValue) -> bool {
    match (left, right) {
        (RowValue::Ground(a), RowValue::Ground(b)) => less(a, b),
        (RowValue::Ground(_), RowValue::Span(_, _)) => true,
        (RowValue::Span(a, ar), RowValue::Span(b, br)) => a < b || (a == b && !ar && br),
        (RowValue::Span(_, _), RowValue::Ground(_)) => false,
    }
}

fn value_equal(left: RowValue, right: RowValue) -> bool {
    match (left, right) {
        (RowValue::Ground(a), RowValue::Ground(b)) => equal(a, b),
        (RowValue::Span(a, ar), RowValue::Span(b, br)) => a == b && ar == br,
        _ => false,
    }
}

fn accepts_value(demand: DemandKey, value: RowValue) -> bool {
    match value {
        RowValue::Ground(pair) => demand.accepts(pair),
        // Symbolic rows are interpreted subject to the enclosing demand.
        RowValue::Span(_, _) => true,
    }
}

fn lower_bound(rows: &[Row], value: RowValue) -> usize {
    let mut first = 0;
    let mut end = rows.len();
    while first < end {
        let middle = first + (end - first) / 2;
        if value_less(rows[middle].value, value) {
            first = middle + 1;
        } else {
            end = middle;
        }
    }
    first
}

fn contains_value(rows: &[Row], value: RowValue) -> bool {
    match rows.get(lower_bound(rows, value)) {
        Some(row) => value_equal(row.value, value),
        None => false,
    }
}

pub(crate) fn contains(rows: &[Row], pair: Pair) -> bool {
    contains_value(rows, RowValue::Ground(pair))
}

pub(crate) fn first_span(rows: &[Row]) -> usize {
    lower_bound(rows, RowValue::Span(0, false))
}

fn find_demand(demands: &[DemandRows], demand: DemandKey) -> Option<usize> {
    let mut first = 0;
    let mut end = demands.len();
    while first < end {
        let middle = first + (end - first) / 2;
        let key = demands[middle].demand;
        if key_equal(key, demand) {
            return Some(middle);
        }
        if key_less(key, demand) {
            first = middle + 1;
        } else {
            end = middle;
        }
    }
    None
}

pub(crate) fn rows(snapshot: &TableClaim, demand: usize) -> Option<&[Row]> {
    restricted_rows(snapshot, DemandKey::unbound(demand))
}

pub(crate) fn restricted_rows(snapshot: &TableClaim, demand: DemandKey) -> Option<&[Row]> {
    let Some(index) = find_demand(&snapshot.demands, demand) else {
        return None;
    };
    match snapshot.demands.get(index) {
        Some(entry) => Some(&entry.rows),
        None => None,
    }
}

fn begin_copy(snapshot: &TableClaim, demand: usize, source: DemandKey, converse: bool) -> Scan {
    let Some(source) = find_demand(&snapshot.demands, source) else {
        return Scan::Rejected;
    };
    Scan::Copy {
        demand,
        source,
        row: 0,
        next: None,
        converse,
    }
}

fn find_seed_clash(clashes: &[SeedClash], demand: DemandKey) -> Option<usize> {
    let mut first = 0;
    let mut end = clashes.len();
    while first < end {
        let middle = first + (end - first) / 2;
        let key = clashes[middle].demand;
        if key_equal(key, demand) {
            return Some(middle);
        }
        if key_less(key, demand) {
            first = middle + 1;
        } else {
            end = middle;
        }
    }
    None
}

fn begin_seed_refutation(scope: Scope<'_>, snapshot: &TableClaim, demand: usize) -> Scan {
    let key = snapshot.demands[demand].demand;
    let Some(clash) = find_seed_clash(&snapshot.clashes, key) else {
        return Scan::Rejected;
    };
    let Some(witness) = snapshot.clashes.get(clash) else {
        return Scan::Rejected;
    };
    if !key_equal(witness.demand, key) {
        return Scan::Rejected;
    }
    let arena = match &snapshot.arena {
        Some(arena) => Some(arena),
        None => None,
    };
    let path = witness.reason.path();
    if path.first > path.end || path.end > snapshot.clash_paths.len() {
        return Scan::Rejected;
    }
    match PatternPair::new(scope.input, arena, key, witness.right) {
        Some(pair) => Scan::RefuteSeed(demand, clash, path.first, pair, None),
        None => Scan::Rejected,
    }
}

fn check_seed_refutation(
    scope: Scope<'_>,
    snapshot: &TableClaim,
    demand: usize,
    clash: usize,
    position: usize,
    pair: PatternPair,
    first: Option<PatternPair>,
) -> Scan {
    let Some(witness) = snapshot.clashes.get(clash) else {
        return Scan::Rejected;
    };
    let arena = match &snapshot.arena {
        Some(arena) => Some(arena),
        None => None,
    };
    let path = match (witness.reason, first) {
        (SeedConflict::SharedSort { other_path, .. }, Some(_)) => other_path,
        _ => witness.reason.path(),
    };
    if position == path.end {
        return match (witness.reason, first) {
            (SeedConflict::Constructor(_), None) => {
                if matches!(pair.compare(scope.input, arena), PatternStep::Clash) {
                    Scan::Closure(demand + 1)
                } else {
                    Scan::Rejected
                }
            }
            (
                SeedConflict::Sort {
                    source_guard,
                    bound_guard,
                    ..
                },
                None,
            ) => match SortProbe::new(
                scope,
                arena,
                witness.demand,
                witness.right,
                pair,
                source_guard,
                bound_guard,
            ) {
                Some(probe) => Scan::RefuteSort(demand, probe),
                None => Scan::Rejected,
            },
            (SeedConflict::SharedSort { other_path, .. }, None) => {
                if other_path.first > other_path.end || other_path.end > snapshot.clash_paths.len()
                {
                    return Scan::Rejected;
                }
                match PatternPair::new(scope.input, arena, witness.demand, !witness.right) {
                    Some(root) => {
                        Scan::RefuteSeed(demand, clash, other_path.first, root, Some(pair))
                    }
                    None => Scan::Rejected,
                }
            }
            (
                SeedConflict::SharedSort {
                    first_guard,
                    second_guard,
                    ..
                },
                Some(first),
            ) => {
                match SortProbe::shared(
                    scope,
                    arena,
                    witness.demand,
                    witness.right,
                    first,
                    pair,
                    first_guard,
                    second_guard,
                ) {
                    Some(probe) => Scan::RefuteSort(demand, probe),
                    None => Scan::Rejected,
                }
            }
            _ => Scan::Rejected,
        };
    }
    let Some(&right) = snapshot.clash_paths.get(position) else {
        return Scan::Rejected;
    };
    match pair.compare(scope.input, arena) {
        PatternStep::Branch(function, argument) => {
            let child = if right { argument } else { function };
            Scan::RefuteSeed(demand, clash, position + 1, child, first)
        }
        _ => Scan::Rejected,
    }
}

fn check_sort_refutation(scope: Scope<'_>, demand: usize, probe: SortProbe) -> Scan {
    match probe.step(scope) {
        SortProbeStep::Pending(next) => Scan::RefuteSort(demand, next),
        SortProbeStep::Refuted => Scan::Closure(demand + 1),
        SortProbeStep::Possible => Scan::Rejected,
    }
}

fn begin_seed_guards(scope: Scope<'_>, key: DemandKey, demand: usize, replay: &Replay) -> Scan {
    match SpanWork::source(scope.input, key.instruction, replay.guards.len()) {
        Some(work) => Scan::ReadSeedGuards(demand, replay.nodes.len(), work),
        None => Scan::Rejected,
    }
}

fn read_seed_guards(
    scope: Scope<'_>,
    snapshot: &TableClaim,
    replay: &mut Replay,
    demand: usize,
    first_node: usize,
    work: SpanWork,
) -> Scan {
    match replay.step(scope.input, work) {
        SpanWorkStep::Pending(work) => Scan::ReadSeedGuards(demand, first_node, work),
        SpanWorkStep::Ready(row) => {
            match RowSortReduction::new(row, first_node, replay.nodes.len()) {
                Some(work) => Scan::ReduceSeedGuards(demand, row, work),
                None => begin_projected_seed(scope, snapshot, replay, demand, row),
            }
        }
        _ => Scan::Rejected,
    }
}

fn reduce_seed_guards(
    scope: Scope<'_>,
    snapshot: &TableClaim,
    replay: &Replay,
    demand: usize,
    row: SpanRow,
    mut work: RowSortReduction,
) -> Scan {
    match work.step(scope, &replay.nodes, &replay.guards) {
        ReductionStep::Pending => Scan::ReduceSeedGuards(demand, row, work),
        ReductionStep::Refuted => Scan::Closure(demand + 1),
        ReductionStep::Possible => begin_projected_seed(scope, snapshot, replay, demand, row),
    }
}

fn begin_projected_seed(
    scope: Scope<'_>,
    snapshot: &TableClaim,
    replay: &Replay,
    demand: usize,
    row: SpanRow,
) -> Scan {
    let Some(entry) = snapshot.demands.get(demand) else {
        return Scan::Rejected;
    };
    let Some(left) = replay.projected_operand(scope.input, entry.demand, false) else {
        return Scan::Rejected;
    };
    let Some(right) = replay.projected_operand(scope.input, entry.demand, true) else {
        return Scan::Rejected;
    };
    match ProjectedSeedWork::new(row, left, right, replay.nodes.len(), replay.guards.len()) {
        Some(work) => Scan::CheckProjectedSeed(demand, work),
        None => Scan::Rejected,
    }
}

fn check_projected_seed(
    scope: Scope<'_>,
    replay: &mut Replay,
    demand: usize,
    work: ProjectedSeedWork,
) -> Scan {
    match work.step(scope, &mut replay.nodes, &mut replay.guards) {
        ProjectedSeedStep::Pending(work) => Scan::CheckProjectedSeed(demand, work),
        ProjectedSeedStep::Refuted => Scan::Closure(demand + 1),
        ProjectedSeedStep::Possible => Scan::Rejected,
    }
}

fn begin_closure(scope: Scope<'_>, snapshot: &TableClaim, demand: usize, replay: &Replay) -> Scan {
    let Some(entry) = snapshot.demands.get(demand) else {
        return Scan::Accepted;
    };
    let input = scope.input;
    let key = entry.demand;
    let Some(&instruction) = input.instructions.get(key.instruction) else {
        return Scan::Rejected;
    };
    match instruction {
        Instruction::Zero => Scan::Closure(demand + 1),
        Instruction::Span { .. } => {
            let arena = match &snapshot.arena {
                Some(arena) => Some(arena),
                None => None,
            };
            match restricted_seed(scope, arena, key) {
                Seed::Pair(a, b) if contains(&entry.rows, (a, b)) => Scan::Closure(demand + 1),
                Seed::Empty => Scan::Closure(demand + 1),
                Seed::Unsupported => match entry.rows.get(0) {
                    Some(Row {
                        value: RowValue::Span(_, false),
                        ..
                    }) => Scan::Closure(demand + 1),
                    None if find_seed_clash(&snapshot.clashes, key).is_none() => {
                        begin_seed_guards(scope, key, demand, replay)
                    }
                    _ => begin_seed_refutation(scope, snapshot, demand),
                },
                _ => begin_seed_refutation(scope, snapshot, demand),
            }
        }
        Instruction::Conv { body } => begin_copy(snapshot, demand, key.converse_at(body), true),
        Instruction::Call { definition } => {
            let Some(&body) = input.bodies.get(definition) else {
                return Scan::Rejected;
            };
            begin_copy(snapshot, demand, key.at(body), false)
        }
        Instruction::Seq { left, right } => {
            let reverse = sequence_reverse(scope, key, left, right);
            let (outer, inner) = if reverse {
                (right, left)
            } else {
                (left, right)
            };
            let Some(outer) = find_demand(&snapshot.demands, key.sequence_start(outer, reverse))
            else {
                return Scan::Rejected;
            };
            Scan::Join {
                demand,
                outer,
                inner,
                reverse,
                row: 0,
                bucket: None,
            }
        }
        Instruction::Or { left, right } | Instruction::And { left, right } => {
            let Some(left) = find_demand(&snapshot.demands, key.at(left)) else {
                return Scan::Rejected;
            };
            let Some(right) = find_demand(&snapshot.demands, key.at(right)) else {
                return Scan::Rejected;
            };
            match instruction {
                Instruction::Or { .. } => Scan::Copy {
                    demand,
                    source: left,
                    row: 0,
                    next: Some(right),
                    converse: false,
                },
                Instruction::And { .. } => {
                    let left_rows = &snapshot.demands[left].rows;
                    let right_rows = &snapshot.demands[right].rows;
                    if first_span(left_rows) < left_rows.len()
                        || first_span(right_rows) < right_rows.len()
                    {
                        return Scan::ProductMeet {
                            demand,
                            left,
                            right,
                            row: 0,
                            peer: None,
                        };
                    }
                    let (first, second) = if snapshot.demands[left].rows.len()
                        <= snapshot.demands[right].rows.len()
                    {
                        (left, right)
                    } else {
                        (right, left)
                    };
                    Scan::Meet {
                        demand,
                        first,
                        second,
                        row: 0,
                    }
                }
                _ => Scan::Rejected,
            }
        }
    }
}

fn check_row(scope: Scope<'_>, snapshot: &TableClaim, demand: usize, index: usize) -> Scan {
    let Some(entry) = snapshot.demands.get(demand) else {
        return Scan::RowsDone;
    };
    if index == 0 {
        if !valid_bound(scope.input, entry.demand.left)
            || !valid_bound(scope.input, entry.demand.right)
        {
            return Scan::Rejected;
        }
        if demand > 0 {
            if !key_less(snapshot.demands[demand - 1].demand, entry.demand) {
                return Scan::Rejected;
            }
        }
    }
    let Some(row) = entry.rows.get(index) else {
        return Scan::Row(demand + 1, 0);
    };
    let Some(fact) = snapshot.facts.get(row.fact) else {
        return Scan::Rejected;
    };
    if !key_equal(fact.demand, entry.demand) || !value_equal(row.value, fact.value) {
        return Scan::Rejected;
    }
    if !accepts_value(entry.demand, row.value) {
        return Scan::Rejected;
    }
    if index > 0 {
        if !value_less(entry.rows[index - 1].value, row.value) {
            return Scan::Rejected;
        }
    }
    Scan::Row(demand, index + 1)
}

fn check_copy(
    snapshot: &TableClaim,
    demand: usize,
    source: usize,
    row: usize,
    next: Option<usize>,
    converse: bool,
) -> Scan {
    let Some(&input) = snapshot.demands[source].rows.get(row) else {
        return match next {
            Some(source) => Scan::Copy {
                demand,
                source,
                row: 0,
                next: None,
                converse,
            },
            None => Scan::Closure(demand + 1),
        };
    };
    let value = if converse {
        input.value.converse()
    } else {
        input.value
    };
    if !contains_value(&snapshot.demands[demand].rows, value) {
        return Scan::Rejected;
    }
    Scan::Copy {
        demand,
        source,
        row: row + 1,
        next,
        converse,
    }
}

fn check_meet(
    snapshot: &TableClaim,
    demand: usize,
    first: usize,
    second: usize,
    row: usize,
) -> Scan {
    let Some(input) = snapshot.demands[first].rows.get(row) else {
        return Scan::Closure(demand + 1);
    };
    let Some(pair) = input.value.ground() else {
        return Scan::Rejected;
    };
    let peers = &snapshot.demands[second].rows;
    if first_span(peers) != peers.len() {
        return Scan::Rejected;
    }
    if contains(peers, pair) {
        if !contains(&snapshot.demands[demand].rows, pair) {
            return Scan::Rejected;
        }
    }
    Scan::Meet {
        demand,
        first,
        second,
        row: row + 1,
    }
}

fn check_join(
    scope: Scope<'_>,
    snapshot: &TableClaim,
    replay: &Replay,
    demand: usize,
    outer: usize,
    inner: usize,
    reverse: bool,
    row: usize,
    bucket: Option<(usize, usize)>,
) -> Scan {
    let Some(&input) = snapshot.demands[outer].rows.get(row) else {
        return Scan::Closure(demand + 1);
    };
    let (source, position) = match bucket {
        None => {
            let key = snapshot.demands[demand].demand;
            let key = key.sequence_follow(inner, input.value, reverse);
            let Some(source) = find_demand(&snapshot.demands, key) else {
                return Scan::Rejected;
            };
            (source, 0)
        }
        Some(location) => location,
    };
    if let Some(candidate) = snapshot.demands[source].rows.get(position) {
        if let (Some(outer_pair), Some(inner_pair)) =
            (input.value.ground(), candidate.value.ground())
        {
            let pair = sequence_pair(outer_pair, inner_pair, reverse);
            if !contains(&snapshot.demands[demand].rows, pair) {
                return Scan::Rejected;
            }
            return Scan::Join {
                demand,
                outer,
                inner,
                reverse,
                row,
                bucket: Some((source, position + 1)),
            };
        }
        let (first, second) = if reverse {
            (candidate.value, input.value)
        } else {
            (input.value, candidate.value)
        };
        let cursor = ProductCursor::Join {
            demand,
            outer,
            inner,
            reverse,
            row,
            source,
            position,
        };
        return begin_product(scope, snapshot, replay, cursor, true, first, second);
    }
    Scan::Join {
        demand,
        outer,
        inner,
        reverse,
        row: row + 1,
        bucket: None,
    }
}

fn check_product_meet(
    scope: Scope<'_>,
    snapshot: &TableClaim,
    replay: &Replay,
    demand: usize,
    left: usize,
    right: usize,
    row: usize,
    peer: Option<usize>,
) -> Scan {
    let Some(first) = snapshot.demands[left].rows.get(row) else {
        return Scan::Closure(demand + 1);
    };
    let peers = &snapshot.demands[right].rows;
    let peer = match peer {
        Some(i) => i,
        None => match first.value.ground() {
            None => 0,
            Some(pair) => {
                if contains(peers, pair) && !contains(&snapshot.demands[demand].rows, pair) {
                    return Scan::Rejected;
                }
                first_span(peers)
            }
        },
    };
    match peers.get(peer) {
        None => Scan::ProductMeet {
            demand,
            left,
            right,
            row: row + 1,
            peer: None,
        },
        Some(second) => begin_product(
            scope,
            snapshot,
            replay,
            ProductCursor::Meet {
                demand,
                left,
                right,
                row,
                peer,
            },
            false,
            first.value,
            second.value,
        ),
    }
}

fn find_product(
    products: &[Product],
    compose: bool,
    first: RowValue,
    second: RowValue,
) -> Option<usize> {
    let mut start = 0;
    let mut end = products.len();
    while start < end {
        let middle = start + (end - start) / 2;
        let item = products[middle];
        if item.compose != compose {
            if item.compose {
                end = middle;
            } else {
                start = middle + 1;
            }
        } else if value_less(item.first, first) {
            start = middle + 1;
        } else if value_less(first, item.first) {
            end = middle;
        } else if value_less(item.second, second) {
            start = middle + 1;
        } else if value_less(second, item.second) {
            end = middle;
        } else {
            return Some(item.output);
        }
    }
    None
}

fn begin_product(
    scope: Scope<'_>,
    snapshot: &TableClaim,
    replay: &Replay,
    cursor: ProductCursor,
    compose: bool,
    first: RowValue,
    second: RowValue,
) -> Scan {
    let expected = find_product(&snapshot.products, compose, first, second);
    if let Some(output) = expected {
        if !contains_value(
            &snapshot.demands[cursor.demand()].rows,
            RowValue::Span(output, false),
        ) {
            return Scan::Rejected;
        }
    }
    let (Some(first), Some(second)) = (
        replay.operand(scope.input, first),
        replay.operand(scope.input, second),
    ) else {
        return Scan::Rejected;
    };
    let operation = if compose {
        Binary::Compose
    } else {
        Binary::Meet
    };
    match SpanWork::operands(operation, first, second, replay.guards.len()) {
        Some(work) => Scan::CloseProduct {
            cursor,
            expected,
            first_node: replay.nodes.len(),
            work,
        },
        None => Scan::Rejected,
    }
}

fn term_comparison(
    row: SpanRow,
    first_node: usize,
    left: usize,
    right: usize,
) -> Option<CompareSpan> {
    let first = SpanRow {
        left,
        right: left,
        first_guard: 0,
        end_guard: 0,
        ..row
    };
    let second = SpanRow {
        left: right,
        right,
        ..first
    };
    CompareSpan::new(first, second, first_node)
}

fn check_refute_product(
    scope: Scope<'_>,
    replay: &Replay,
    cursor: ProductCursor,
    row: SpanRow,
    guard: usize,
    first_node: usize,
) -> Scan {
    if guard >= row.end_guard {
        return match RowSortReduction::new(row, first_node, replay.nodes.len()) {
            Some(work) => Scan::ReduceProductSort(cursor, row, work),
            None => Scan::Rejected,
        };
    }
    let Some(&handle) = replay.guards.get(guard) else {
        return Scan::Rejected;
    };
    if residual_refutes(scope.input, &replay.nodes, handle) {
        return cursor.resume();
    }
    if let Some((left, right)) = residual_disequality(scope.input, &replay.nodes, handle) {
        if let Some(comparison) = term_comparison(row, first_node, left, right) {
            return Scan::CompareGuard {
                cursor,
                row,
                guard,
                comparison,
            };
        }
    }
    Scan::RefuteProduct {
        cursor,
        row,
        guard: guard + 1,
        first_node,
    }
}

fn check_reduce_product_sort(
    scope: Scope<'_>,
    replay: &Replay,
    cursor: ProductCursor,
    row: SpanRow,
    mut work: RowSortReduction,
) -> Scan {
    match work.step(scope, &replay.nodes, &replay.guards) {
        ReductionStep::Pending => Scan::ReduceProductSort(cursor, row, work),
        ReductionStep::Refuted => cursor.resume(),
        ReductionStep::Possible => Scan::Rejected,
    }
}

fn check_compare_guard(
    replay: &Replay,
    cursor: ProductCursor,
    row: SpanRow,
    guard: usize,
    mut comparison: CompareSpan,
) -> Scan {
    let first_node = comparison.first_node;
    match comparison.step_in(&replay.nodes, &replay.guards, &replay.nodes, &replay.guards) {
        CompareSpanStep::Pending => Scan::CompareGuard {
            cursor,
            row,
            guard,
            comparison,
        },
        CompareSpanStep::Equal => cursor.resume(),
        CompareSpanStep::Different => Scan::RefuteProduct {
            cursor,
            row,
            guard: guard + 1,
            first_node,
        },
    }
}

fn fact_work(
    scope: Scope<'_>,
    facts: &[Fact],
    index: usize,
    fact: Fact,
    replay: &Replay,
) -> Option<SpanWork> {
    let demand = fact.demand;
    match fact.reason {
        Reason::Leaf => SpanWork::source(scope.input, demand.instruction, replay.guards.len()),
        Reason::One(_) => None,
        Reason::Both(left_id, right_id) => {
            let Some(left) = earlier(facts, index, left_id) else {
                return None;
            };
            let Some(right) = earlier(facts, index, right_id) else {
                return None;
            };
            let operation = match scope.input.instructions.get(demand.instruction) {
                Some(&Instruction::And { left: a, right: b })
                    if key_equal(left.demand, demand.at(a))
                        && key_equal(right.demand, demand.at(b)) =>
                {
                    Binary::Meet
                }
                Some(&Instruction::Seq { left: a, right: b })
                    if left.demand.instruction == a && right.demand.instruction == b =>
                {
                    Binary::Compose
                }
                _ => return None,
            };
            let (Some(first), Some(second)) = (
                replay.operand(scope.input, left.value),
                replay.operand(scope.input, right.value),
            ) else {
                return None;
            };
            SpanWork::operands(operation, first, second, replay.guards.len())
        }
    }
}

/// Check one fact, row, or closure obligation. A join retains its bucket cursor.
pub(crate) fn check_step(
    scope: Scope<'_>,
    snapshot: &TableClaim,
    mut state: CheckState,
) -> CheckState {
    state.scan = check_scan(scope, snapshot, state.scan, &mut state.replay);
    state
}

fn check_scan(scope: Scope<'_>, snapshot: &TableClaim, state: Scan, replay: &mut Replay) -> Scan {
    match state {
        Scan::Initial => Scan::Fact(0),
        Scan::Fact(index) => match snapshot.facts.get(index) {
            Some(&fact) if derived(scope, &snapshot.facts, index, fact) => Scan::Fact(index + 1),
            Some(
                &fact @ Fact {
                    value: RowValue::Span(span, false),
                    ..
                },
            ) => match fact_work(scope, &snapshot.facts, index, fact, replay) {
                Some(work) => Scan::Produce {
                    index,
                    span,
                    first_node: replay.nodes.len(),
                    work,
                },
                None => Scan::Rejected,
            },
            Some(_) => Scan::Rejected,
            None => Scan::Row(0, 0),
        },
        Scan::Produce {
            index,
            span,
            first_node,
            work,
        } => {
            let Some(arena) = &snapshot.arena else {
                return Scan::Rejected;
            };
            let Some(&expected) = arena.spans.get(span) else {
                return Scan::Rejected;
            };
            match replay.step(scope.input, work) {
                SpanWorkStep::Pending(work) => Scan::Produce {
                    index,
                    span,
                    first_node,
                    work,
                },
                SpanWorkStep::Ready(row) => match CompareSpan::new(row, expected, first_node) {
                    Some(comparison) => Scan::Compare {
                        index,
                        span,
                        comparison,
                    },
                    None => Scan::Rejected,
                },
                _ => Scan::Rejected,
            }
        }
        Scan::Compare {
            index,
            span,
            mut comparison,
        } => {
            let Some(arena) = &snapshot.arena else {
                return Scan::Rejected;
            };
            if comparison.first.end_guard > replay.guards.len() {
                return Scan::Rejected;
            }
            match comparison.step(replay, arena) {
                CompareSpanStep::Pending => Scan::Compare {
                    index,
                    span,
                    comparison,
                },
                CompareSpanStep::Equal => Scan::Record {
                    index,
                    span,
                    row: comparison.first,
                },
                CompareSpanStep::Different => Scan::Rejected,
            }
        }
        Scan::Record { index, span, row } => {
            if replay.rows.len() <= span {
                replay.rows.push(None);
                return Scan::Record { index, span, row };
            }
            replay.rows[span] = Some(row);
            Scan::Fact(index + 1)
        }
        Scan::Row(demand, row) => check_row(scope, snapshot, demand, row),
        Scan::RowsDone => Scan::Closure(0),
        Scan::Closure(demand) => begin_closure(scope, snapshot, demand, replay),
        Scan::RefuteSeed(demand, clash, position, pair, first) => {
            check_seed_refutation(scope, snapshot, demand, clash, position, pair, first)
        }
        Scan::RefuteSort(demand, probe) => check_sort_refutation(scope, demand, probe),
        Scan::ReadSeedGuards(demand, first_node, work) => {
            read_seed_guards(scope, snapshot, replay, demand, first_node, work)
        }
        Scan::ReduceSeedGuards(demand, row, work) => {
            reduce_seed_guards(scope, snapshot, replay, demand, row, work)
        }
        Scan::CheckProjectedSeed(demand, work) => check_projected_seed(scope, replay, demand, work),
        Scan::Copy {
            demand,
            source,
            row,
            next,
            converse,
        } => check_copy(snapshot, demand, source, row, next, converse),
        Scan::Meet {
            demand,
            first,
            second,
            row,
        } => check_meet(snapshot, demand, first, second, row),
        Scan::ProductMeet {
            demand,
            left,
            right,
            row,
            peer,
        } => check_product_meet(scope, snapshot, replay, demand, left, right, row, peer),
        Scan::Join {
            demand,
            outer,
            inner,
            reverse,
            row,
            bucket,
        } => check_join(
            scope, snapshot, replay, demand, outer, inner, reverse, row, bucket,
        ),
        Scan::CloseProduct {
            cursor,
            expected,
            first_node,
            work,
        } => match replay.step(scope.input, work) {
            SpanWorkStep::Pending(work) => Scan::CloseProduct {
                cursor,
                expected,
                first_node,
                work,
            },
            SpanWorkStep::Empty if expected.is_none() => cursor.resume(),
            SpanWorkStep::Ready(row) => {
                let Some(span) = expected else {
                    return Scan::RefuteProduct {
                        cursor,
                        row,
                        guard: row.first_guard,
                        first_node,
                    };
                };
                let Some(arena) = &snapshot.arena else {
                    return Scan::Rejected;
                };
                let Some(&advertised) = arena.spans.get(span) else {
                    return Scan::Rejected;
                };
                match CompareSpan::new(row, advertised, first_node) {
                    Some(comparison) => Scan::CompareProduct { cursor, comparison },
                    None => Scan::Rejected,
                }
            }
            _ => Scan::Rejected,
        },
        Scan::CompareProduct {
            cursor,
            mut comparison,
        } => {
            let Some(arena) = &snapshot.arena else {
                return Scan::Rejected;
            };
            if comparison.first.end_guard > replay.guards.len() {
                return Scan::Rejected;
            }
            match comparison.step(replay, arena) {
                CompareSpanStep::Pending => Scan::CompareProduct { cursor, comparison },
                CompareSpanStep::Equal => cursor.resume(),
                CompareSpanStep::Different => Scan::Rejected,
            }
        }
        Scan::RefuteProduct {
            cursor,
            row,
            guard,
            first_node,
        } => check_refute_product(scope, replay, cursor, row, guard, first_node),
        Scan::CompareGuard {
            cursor,
            row,
            guard,
            comparison,
        } => check_compare_guard(replay, cursor, row, guard, comparison),
        Scan::ReduceProductSort(cursor, row, work) => {
            check_reduce_product_sort(scope, replay, cursor, row, work)
        }
        Scan::Accepted | Scan::Rejected => state,
    }
}

pub(crate) fn row_at(snapshot: &TableClaim, demand: usize, index: usize) -> Option<Pair> {
    let Some(rows) = rows(snapshot, demand) else {
        return None;
    };
    match rows.get(index) {
        Some(entry) => entry.value.ground(),
        None => None,
    }
}
