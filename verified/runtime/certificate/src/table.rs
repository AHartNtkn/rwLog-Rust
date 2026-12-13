//! Closure certificates for tabled demands over checked ground term handles.

use crate::ground::{self, Scope, Seed};
use crate::machine::Input;
use crate::source::Instruction;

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

#[derive(Clone, Copy)]
pub struct Fact {
    pub demand: DemandKey,
    pub pair: Pair,
    pub reason: Reason,
}

#[derive(Clone, Copy)]
pub struct Row {
    pub pair: Pair,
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
}

#[derive(Clone, Copy)]
pub(crate) enum CheckState {
    Initial,
    Fact(usize),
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
    if !demand.accepts(fact.pair) {
        return false;
    }
    let Some(&instruction) = input.instructions.get(demand.instruction) else {
        return false;
    };
    match fact.reason {
        Reason::Leaf => match restricted_seed(scope, demand) {
            Seed::Pair(a, b) => equal(fact.pair, (a, b)),
            _ => false,
        },
        Reason::One(premise) => {
            let Some(premise) = earlier(facts, index, premise) else {
                return false;
            };
            match instruction {
                Instruction::Or { left, right } => {
                    (key_equal(premise.demand, demand.at(left))
                        || key_equal(premise.demand, demand.at(right)))
                        && equal(premise.pair, fact.pair)
                }
                Instruction::Conv { body } => {
                    key_equal(premise.demand, demand.converse_at(body))
                        && equal((premise.pair.1, premise.pair.0), fact.pair)
                }
                Instruction::Call { definition } => match input.bodies.get(definition) {
                    Some(&body) => {
                        key_equal(premise.demand, demand.at(body)) && equal(premise.pair, fact.pair)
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
            match instruction {
                Instruction::And { left: a, right: b } => {
                    key_equal(left.demand, demand.at(a))
                        && key_equal(right.demand, demand.at(b))
                        && equal(left.pair, fact.pair)
                        && equal(right.pair, fact.pair)
                }
                Instruction::Seq { left: a, right: b } => {
                    left.demand.instruction == a
                        && right.demand.instruction == b
                        && left.pair.1 == right.pair.0
                        && equal((left.pair.0, right.pair.1), fact.pair)
                }
                _ => false,
            }
        }
    }
}

fn less(left: Pair, right: Pair) -> bool {
    left.0 < right.0 || (left.0 == right.0 && left.1 < right.1)
}

fn lower_bound(rows: &[Row], pair: Pair) -> usize {
    let mut first = 0;
    let mut end = rows.len();
    while first < end {
        let middle = first + (end - first) / 2;
        if less(rows[middle].pair, pair) {
            first = middle + 1;
        } else {
            end = middle;
        }
    }
    first
}

pub(crate) fn contains(rows: &[Row], pair: Pair) -> bool {
    match rows.get(lower_bound(rows, pair)) {
        Some(row) => equal(row.pair, pair),
        None => false,
    }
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
    if !key_equal(fact.demand, entry.demand) || !equal(row.pair, fact.pair) {
        return CheckState::Rejected;
    }
    if !entry.demand.accepts(row.pair) {
        return CheckState::Rejected;
    }
    if index > 0 {
        if !less(entry.rows[index - 1].pair, row.pair) {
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
    let (left, right) = input.pair;
    let pair = if converse {
        (right, left)
    } else {
        (left, right)
    };
    if !contains(&snapshot.demands[demand].rows, pair) {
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
    if contains(&snapshot.demands[second].rows, input.pair) {
        if !contains(&snapshot.demands[demand].rows, input.pair) {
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
    let (source, position) = match bucket {
        None => {
            let key = snapshot.demands[demand]
                .demand
                .sequence_follow(inner, input.pair, reverse);
            let Some(source) = find_demand(&snapshot.demands, key) else {
                return CheckState::Rejected;
            };
            (source, 0)
        }
        Some(location) => location,
    };
    if let Some(candidate) = snapshot.demands[source].rows.get(position) {
        let pair = sequence_pair(input.pair, candidate.pair, reverse);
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
            Some(_) => CheckState::Rejected,
            None => CheckState::Row(0, 0),
        },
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
        Some(entry) => Some(entry.pair),
        None => None,
    }
}
