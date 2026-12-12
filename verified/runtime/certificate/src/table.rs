//! Closure certificates for tabled demands over checked ground term handles.

use crate::ground::{self, Scope, Seed};
use crate::source::Instruction;

pub type Pair = (usize, usize);

#[derive(Clone, Copy)]
pub enum Reason {
    Leaf,
    One(usize),
    Both(usize, usize),
}

#[derive(Clone, Copy)]
pub struct Fact {
    pub demand: usize,
    pub pair: Pair,
    pub reason: Reason,
}

#[derive(Clone, Copy)]
pub struct Row {
    pub pair: Pair,
    pub fact: usize,
}

pub struct DemandRows {
    pub demand: usize,
    pub rows: Vec<Row>,
}

pub struct TableClaim {
    pub facts: Vec<Fact>,
    /// Sorted by source instruction. Absent demands are outside the closed graph.
    pub demands: Vec<DemandRows>,
}

#[derive(Clone, Copy)]
pub(crate) enum CheckState {
    Initial,
    Fact(usize),
    Row(usize, usize),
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
        left: usize,
        right: usize,
        row: usize,
        bucket: Option<usize>,
    },
    Accepted,
    Rejected,
}

pub fn dependencies(scope: Scope<'_>, demand: usize) -> Option<(Option<usize>, Option<usize>)> {
    let input = scope.input;
    match input.instructions.get(demand) {
        Some(&Instruction::Or { left, right })
        | Some(&Instruction::And { left, right })
        | Some(&Instruction::Seq { left, right }) => Some((Some(left), Some(right))),
        Some(&Instruction::Conv { body }) => Some((Some(body), None)),
        Some(&Instruction::Call { definition }) => match input.bodies.get(definition) {
            Some(&body) => Some((Some(body), None)),
            None => None,
        },
        Some(Instruction::Zero) => Some((None, None)),
        Some(Instruction::Span { .. }) => match ground::seed(scope, demand) {
            Seed::Unsupported => None,
            Seed::Empty | Seed::Pair(_, _) => Some((None, None)),
        },
        None => None,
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
    let Some(&instruction) = input.instructions.get(fact.demand) else {
        return false;
    };
    match fact.reason {
        Reason::Leaf => match ground::seed(scope, fact.demand) {
            Seed::Pair(a, b) => equal(fact.pair, (a, b)),
            _ => false,
        },
        Reason::One(premise) => {
            let Some(premise) = earlier(facts, index, premise) else {
                return false;
            };
            match instruction {
                Instruction::Or { left, right } => {
                    (premise.demand == left || premise.demand == right)
                        && equal(premise.pair, fact.pair)
                }
                Instruction::Conv { body } => {
                    premise.demand == body && equal((premise.pair.1, premise.pair.0), fact.pair)
                }
                Instruction::Call { definition } => match input.bodies.get(definition) {
                    Some(&body) => body == premise.demand && equal(premise.pair, fact.pair),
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
                    left.demand == a
                        && right.demand == b
                        && equal(left.pair, fact.pair)
                        && equal(right.pair, fact.pair)
                }
                Instruction::Seq { left: a, right: b } => {
                    left.demand == a
                        && right.demand == b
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

fn find_demand(demands: &[DemandRows], demand: usize) -> Option<usize> {
    let mut first = 0;
    let mut end = demands.len();
    while first < end {
        let middle = first + (end - first) / 2;
        let key = demands[middle].demand;
        if key == demand {
            return Some(middle);
        }
        if key < demand {
            first = middle + 1;
        } else {
            end = middle;
        }
    }
    None
}

pub(crate) fn rows(snapshot: &TableClaim, demand: usize) -> Option<&[Row]> {
    let Some(index) = find_demand(&snapshot.demands, demand) else {
        return None;
    };
    match snapshot.demands.get(index) {
        Some(entry) => Some(&entry.rows),
        None => None,
    }
}

fn begin_copy(snapshot: &TableClaim, demand: usize, source: usize, converse: bool) -> CheckState {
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
    let Some(&instruction) = input.instructions.get(entry.demand) else {
        return CheckState::Rejected;
    };
    match instruction {
        Instruction::Zero => CheckState::Closure(demand + 1),
        Instruction::Span { .. } => match ground::seed(scope, entry.demand) {
            Seed::Pair(a, b) if contains(&entry.rows, (a, b)) => CheckState::Closure(demand + 1),
            Seed::Empty => CheckState::Closure(demand + 1),
            _ => CheckState::Rejected,
        },
        Instruction::Conv { body } => begin_copy(snapshot, demand, body, true),
        Instruction::Call { definition } => {
            let Some(&body) = input.bodies.get(definition) else {
                return CheckState::Rejected;
            };
            begin_copy(snapshot, demand, body, false)
        }
        Instruction::Or { left, right }
        | Instruction::And { left, right }
        | Instruction::Seq { left, right } => {
            let Some(left) = find_demand(&snapshot.demands, left) else {
                return CheckState::Rejected;
            };
            let Some(right) = find_demand(&snapshot.demands, right) else {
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
                Instruction::Seq { .. } => CheckState::Join {
                    demand,
                    left,
                    right,
                    row: 0,
                    bucket: None,
                },
                _ => CheckState::Rejected,
            }
        }
    }
}

fn check_row(snapshot: &TableClaim, demand: usize, index: usize) -> CheckState {
    let Some(entry) = snapshot.demands.get(demand) else {
        return CheckState::Closure(0);
    };
    if index == 0 && demand > 0 {
        if snapshot.demands[demand - 1].demand >= entry.demand {
            return CheckState::Rejected;
        }
    }
    let Some(row) = entry.rows.get(index) else {
        return CheckState::Row(demand + 1, 0);
    };
    let Some(fact) = snapshot.facts.get(row.fact) else {
        return CheckState::Rejected;
    };
    if fact.demand != entry.demand || !equal(row.pair, fact.pair) {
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
    left: usize,
    right: usize,
    row: usize,
    bucket: Option<usize>,
) -> CheckState {
    let Some(&input) = snapshot.demands[left].rows.get(row) else {
        return CheckState::Closure(demand + 1);
    };
    let (from, middle) = input.pair;
    let position = match bucket {
        None => lower_bound(&snapshot.demands[right].rows, (middle, 0)),
        Some(position) => position,
    };
    if let Some(candidate) = snapshot.demands[right].rows.get(position) {
        if candidate.pair.0 == middle {
            if !contains(&snapshot.demands[demand].rows, (from, candidate.pair.1)) {
                return CheckState::Rejected;
            }
            return CheckState::Join {
                demand,
                left,
                right,
                row,
                bucket: Some(position + 1),
            };
        }
    }
    CheckState::Join {
        demand,
        left,
        right,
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
        CheckState::Row(demand, row) => check_row(snapshot, demand, row),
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
            left,
            right,
            row,
            bucket,
        } => check_join(snapshot, demand, left, right, row, bucket),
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
