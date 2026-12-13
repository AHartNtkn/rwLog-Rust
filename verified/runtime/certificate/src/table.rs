//! Derivation and closure certificates for tabled demands.

use crate::family_spans::{SpanWork, SpanWorkStep};
use crate::ground::{self, Scope, Seed};
use crate::machine::{Input, Row as SpanRow};
use crate::source::Instruction;
use rwlog_graph::lowering::{stack_pop, stack_push, Stack};
use rwlog_term::Node;

pub type Pair = (usize, usize);

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub struct DemandKey {
    pub instruction: usize,
    pub left: Option<usize>,
    pub right: Option<usize>,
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

    pub fn sequence_follow(self, instruction: usize, first: Pair, reverse: bool) -> Self {
        if reverse {
            Self {
                instruction,
                left: self.left,
                right: Some(first.0),
            }
        } else {
            Self {
                instruction,
                left: Some(first.1),
                right: self.right,
            }
        }
    }

    pub fn accepts(self, pair: Pair) -> bool {
        matches_endpoint(self.left, pair.0) && matches_endpoint(self.right, pair.1)
    }
}

/// Prefer a bound outer endpoint or a known finite seed for the first request.
pub fn sequence_reverse(scope: Scope<'_>, key: DemandKey, left: usize, right: usize) -> bool {
    if key.left.is_some() {
        return false;
    }
    if key.right.is_some() {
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
    matched: Vec<Option<usize>>,
    first: SpanRow,
    second: SpanRow,
    guard: usize,
}

impl CompareSpan {
    fn new(first: SpanRow, second: SpanRow) -> Option<Self> {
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
            matched: Vec::new(),
            first,
            second,
            guard: 0,
        })
    }

    fn step(&mut self, expected: &TableArena, advertised: &TableArena) -> CompareSpanStep {
        let Some((left, right)) = stack_pop(&mut self.pending) else {
            if self.guard >= self.first.end_guard - self.first.first_guard {
                if self.second.end_guard > advertised.guards.len() {
                    return CompareSpanStep::Different;
                }
                return CompareSpanStep::Equal;
            }
            let first = self.first.first_guard + self.guard;
            let second = self.second.first_guard + self.guard;
            let (Some(&a), Some(&b)) = (expected.guards.get(first), advertised.guards.get(second))
            else {
                return CompareSpanStep::Different;
            };
            stack_push(&mut self.pending, (a, b));
            self.guard += 1;
            return CompareSpanStep::Pending;
        };
        let (Some(&a), Some(&b)) = (expected.nodes.get(left), advertised.nodes.get(right)) else {
            return CompareSpanStep::Different;
        };
        if self.matched.len() <= left {
            self.matched.push(None);
            stack_push(&mut self.pending, (left, right));
            return CompareSpanStep::Pending;
        }
        if let Some(previous) = self.matched[left] {
            return if previous == right {
                CompareSpanStep::Pending
            } else {
                CompareSpanStep::Different
            };
        }
        self.matched[left] = Some(right);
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
}

pub(crate) enum CheckState {
    Initial,
    Fact(usize),
    Seed {
        index: usize,
        span: usize,
        work: SpanWork,
        scratch: TableArena,
    },
    CompareSeed {
        index: usize,
        comparison: CompareSpan,
        scratch: TableArena,
    },
    Row(usize, usize),
    RowsDone,
    Closure(usize),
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
    Join {
        demand: usize,
        outer: usize,
        inner: usize,
        reverse: bool,
        row: usize,
        bucket: Option<(usize, usize)>,
    },
    Accepted,
    Rejected,
}

fn matches_endpoint(bound: Option<usize>, term: usize) -> bool {
    match bound {
        Some(required) => required == term,
        None => true,
    }
}

fn is_ground(input: &Input, term: usize) -> bool {
    matches!(input.term_ground.get(term), Some(&true))
}

fn valid_bound(input: &Input, bound: Option<usize>) -> bool {
    match bound {
        Some(term) => is_ground(input, term),
        None => true,
    }
}

/// A mismatch on a known endpoint is decisive before evaluating the other endpoint or guards.
pub fn restricted_seed(scope: Scope<'_>, key: DemandKey) -> Seed {
    let input = scope.input;
    let Some(&Instruction::Span { left, right, .. }) = input.instructions.get(key.instruction)
    else {
        return Seed::Unsupported;
    };
    if !valid_bound(input, key.left) || !valid_bound(input, key.right) {
        return Seed::Unsupported;
    }
    if is_ground(input, left) && !matches_endpoint(key.left, left) {
        return Seed::Empty;
    }
    if is_ground(input, right) && !matches_endpoint(key.right, right) {
        return Seed::Empty;
    }
    ground::seed(scope, key.instruction)
}

fn endpoint_equal(left: Option<usize>, right: Option<usize>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left), Some(right)) => left == right,
        _ => false,
    }
}

fn endpoint_less(left: Option<usize>, right: Option<usize>) -> bool {
    match (left, right) {
        (None, Some(_)) => true,
        (Some(left), Some(right)) => left < right,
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
            if let Seed::Pair(a, b) = restricted_seed(scope, demand) {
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
        RowValue::Span(_, _) => demand.left.is_none() && demand.right.is_none(),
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

fn begin_copy(
    snapshot: &TableClaim,
    demand: usize,
    source: DemandKey,
    converse: bool,
) -> CheckState {
    let Some(source) = find_demand(&snapshot.demands, source) else {
        return CheckState::Rejected;
    };
    CheckState::Copy {
        demand,
        source,
        row: 0,
        next: None,
        converse,
    }
}

fn begin_closure(scope: Scope<'_>, snapshot: &TableClaim, demand: usize) -> CheckState {
    let Some(entry) = snapshot.demands.get(demand) else {
        return CheckState::Accepted;
    };
    let input = scope.input;
    let key = entry.demand;
    let Some(&instruction) = input.instructions.get(key.instruction) else {
        return CheckState::Rejected;
    };
    match instruction {
        Instruction::Zero => CheckState::Closure(demand + 1),
        Instruction::Span { .. } => match restricted_seed(scope, key) {
            Seed::Pair(a, b) if contains(&entry.rows, (a, b)) => CheckState::Closure(demand + 1),
            Seed::Empty => CheckState::Closure(demand + 1),
            Seed::Unsupported if entry.demand.left.is_none() && entry.demand.right.is_none() => {
                match entry.rows.get(0) {
                    Some(Row {
                        value: RowValue::Span(_, false),
                        ..
                    }) => CheckState::Closure(demand + 1),
                    _ => CheckState::Rejected,
                }
            }
            _ => CheckState::Rejected,
        },
        Instruction::Conv { body } => begin_copy(snapshot, demand, key.converse_at(body), true),
        Instruction::Call { definition } => {
            let Some(&body) = input.bodies.get(definition) else {
                return CheckState::Rejected;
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
                return CheckState::Rejected;
            };
            CheckState::Join {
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
                return CheckState::Rejected;
            };
            let Some(right) = find_demand(&snapshot.demands, key.at(right)) else {
                return CheckState::Rejected;
            };
            match instruction {
                Instruction::Or { .. } => CheckState::Copy {
                    demand,
                    source: left,
                    row: 0,
                    next: Some(right),
                    converse: false,
                },
                Instruction::And { .. } => {
                    let (first, second) = if snapshot.demands[left].rows.len()
                        <= snapshot.demands[right].rows.len()
                    {
                        (left, right)
                    } else {
                        (right, left)
                    };
                    CheckState::Meet {
                        demand,
                        first,
                        second,
                        row: 0,
                    }
                }
                _ => CheckState::Rejected,
            }
        }
    }
}

fn check_row(scope: Scope<'_>, snapshot: &TableClaim, demand: usize, index: usize) -> CheckState {
    let Some(entry) = snapshot.demands.get(demand) else {
        return CheckState::RowsDone;
    };
    if index == 0 {
        if !valid_bound(scope.input, entry.demand.left)
            || !valid_bound(scope.input, entry.demand.right)
        {
            return CheckState::Rejected;
        }
        if demand > 0 {
            if !key_less(snapshot.demands[demand - 1].demand, entry.demand) {
                return CheckState::Rejected;
            }
        }
    }
    let Some(row) = entry.rows.get(index) else {
        return CheckState::Row(demand + 1, 0);
    };
    let Some(fact) = snapshot.facts.get(row.fact) else {
        return CheckState::Rejected;
    };
    if !key_equal(fact.demand, entry.demand) || !value_equal(row.value, fact.value) {
        return CheckState::Rejected;
    }
    if !accepts_value(entry.demand, row.value) {
        return CheckState::Rejected;
    }
    if index > 0 {
        if !value_less(entry.rows[index - 1].value, row.value) {
            return CheckState::Rejected;
        }
    }
    CheckState::Row(demand, index + 1)
}

fn check_copy(
    snapshot: &TableClaim,
    demand: usize,
    source: usize,
    row: usize,
    next: Option<usize>,
    converse: bool,
) -> CheckState {
    let Some(&input) = snapshot.demands[source].rows.get(row) else {
        return match next {
            Some(source) => CheckState::Copy {
                demand,
                source,
                row: 0,
                next: None,
                converse,
            },
            None => CheckState::Closure(demand + 1),
        };
    };
    let value = if converse {
        input.value.converse()
    } else {
        input.value
    };
    if !contains_value(&snapshot.demands[demand].rows, value) {
        return CheckState::Rejected;
    }
    CheckState::Copy {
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
) -> CheckState {
    let Some(input) = snapshot.demands[first].rows.get(row) else {
        return CheckState::Closure(demand + 1);
    };
    let Some(pair) = input.value.ground() else {
        return CheckState::Rejected;
    };
    let peers = &snapshot.demands[second].rows;
    if first_span(peers) != peers.len() {
        return CheckState::Rejected;
    }
    if contains(peers, pair) {
        if !contains(&snapshot.demands[demand].rows, pair) {
            return CheckState::Rejected;
        }
    }
    CheckState::Meet {
        demand,
        first,
        second,
        row: row + 1,
    }
}

fn check_join(
    snapshot: &TableClaim,
    demand: usize,
    outer: usize,
    inner: usize,
    reverse: bool,
    row: usize,
    bucket: Option<(usize, usize)>,
) -> CheckState {
    let Some(&input) = snapshot.demands[outer].rows.get(row) else {
        return CheckState::Closure(demand + 1);
    };
    let Some(outer_pair) = input.value.ground() else {
        return CheckState::Rejected;
    };
    let (source, position) = match bucket {
        None => {
            let key = snapshot.demands[demand]
                .demand
                .sequence_follow(inner, outer_pair, reverse);
            let Some(source) = find_demand(&snapshot.demands, key) else {
                return CheckState::Rejected;
            };
            (source, 0)
        }
        Some(location) => location,
    };
    if let Some(candidate) = snapshot.demands[source].rows.get(position) {
        let Some(inner_pair) = candidate.value.ground() else {
            return CheckState::Rejected;
        };
        let pair = sequence_pair(outer_pair, inner_pair, reverse);
        if !contains(&snapshot.demands[demand].rows, pair) {
            return CheckState::Rejected;
        }
        return CheckState::Join {
            demand,
            outer,
            inner,
            reverse,
            row,
            bucket: Some((source, position + 1)),
        };
    }
    CheckState::Join {
        demand,
        outer,
        inner,
        reverse,
        row: row + 1,
        bucket: None,
    }
}

/// Check one fact, row, or closure obligation. A join retains its bucket cursor.
pub(crate) fn check_step(scope: Scope<'_>, snapshot: &TableClaim, state: CheckState) -> CheckState {
    match state {
        CheckState::Initial => CheckState::Fact(0),
        CheckState::Fact(index) => match snapshot.facts.get(index) {
            Some(&fact) if derived(scope, &snapshot.facts, index, fact) => {
                CheckState::Fact(index + 1)
            }
            Some(&Fact {
                demand,
                value: RowValue::Span(span, false),
                reason: Reason::Leaf,
            }) if demand.left.is_none() && demand.right.is_none() => {
                match SpanWork::source(scope.input, demand.instruction, 0) {
                    Some(work) => CheckState::Seed {
                        index,
                        span,
                        work,
                        scratch: TableArena {
                            nodes: Vec::new(),
                            guards: Vec::new(),
                            spans: Vec::new(),
                        },
                    },
                    None => CheckState::Rejected,
                }
            }
            Some(_) => CheckState::Rejected,
            None => CheckState::Row(0, 0),
        },
        CheckState::Seed {
            index,
            span,
            work,
            mut scratch,
        } => {
            let Some(arena) = &snapshot.arena else {
                return CheckState::Rejected;
            };
            let Some(&expected) = arena.spans.get(span) else {
                return CheckState::Rejected;
            };
            match work.step(scope.input, &mut scratch.nodes, &mut scratch.guards) {
                SpanWorkStep::Pending(work) => CheckState::Seed {
                    index,
                    span,
                    work,
                    scratch,
                },
                SpanWorkStep::Ready(row) => match CompareSpan::new(row, expected) {
                    Some(comparison) => CheckState::CompareSeed {
                        index,
                        comparison,
                        scratch,
                    },
                    None => CheckState::Rejected,
                },
                _ => CheckState::Rejected,
            }
        }
        CheckState::CompareSeed {
            index,
            mut comparison,
            scratch,
        } => {
            let Some(arena) = &snapshot.arena else {
                return CheckState::Rejected;
            };
            match comparison.step(&scratch, arena) {
                CompareSpanStep::Pending => CheckState::CompareSeed {
                    index,
                    comparison,
                    scratch,
                },
                CompareSpanStep::Equal => CheckState::Fact(index + 1),
                CompareSpanStep::Different => CheckState::Rejected,
            }
        }
        CheckState::Row(demand, row) => check_row(scope, snapshot, demand, row),
        CheckState::RowsDone => CheckState::Closure(0),
        CheckState::Closure(demand) => begin_closure(scope, snapshot, demand),
        CheckState::Copy {
            demand,
            source,
            row,
            next,
            converse,
        } => check_copy(snapshot, demand, source, row, next, converse),
        CheckState::Meet {
            demand,
            first,
            second,
            row,
        } => check_meet(snapshot, demand, first, second, row),
        CheckState::Join {
            demand,
            outer,
            inner,
            reverse,
            row,
            bucket,
        } => check_join(snapshot, demand, outer, inner, reverse, row, bucket),
        CheckState::Accepted | CheckState::Rejected => state,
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
