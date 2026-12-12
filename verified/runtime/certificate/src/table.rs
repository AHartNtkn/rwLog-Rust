//! Closure certificates for tabled demands over ground symbol pairs.

use crate::machine::Input;
use crate::source::{Instruction, SYMBOL};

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

pub struct TableClaim {
    pub facts: Vec<Fact>,
    /// An instruction without a table is outside this closed demand graph.
    pub demands: Vec<Option<Vec<Row>>>,
}

fn symbol(input: &Input, term: usize) -> Option<usize> {
    match input.terms.get(term) {
        Some(&(tag, id, tail)) if tag == SYMBOL && tail == 0 => Some(id),
        _ => None,
    }
}

pub fn seed(input: &Input, demand: usize) -> Option<Pair> {
    let Some(&Instruction::Span {
        left,
        right,
        guards,
    }) = input.instructions.get(demand)
    else {
        return None;
    };
    if guards.first != guards.end || guards.end > input.guards.len() {
        return None;
    }
    let Some(left) = symbol(input, left) else {
        return None;
    };
    let Some(right) = symbol(input, right) else {
        return None;
    };
    Some((left, right))
}

pub fn dependencies(input: &Input, demand: usize) -> Option<(Option<usize>, Option<usize>)> {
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
        Some(Instruction::Span { .. }) => {
            if seed(input, demand).is_some() {
                Some((None, None))
            } else {
                None
            }
        }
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

fn derived(input: &Input, facts: &[Fact], index: usize, fact: Fact) -> bool {
    let Some(&instruction) = input.instructions.get(fact.demand) else {
        return false;
    };
    match fact.reason {
        Reason::Leaf => match seed(input, fact.demand) {
            Some(pair) => equal(fact.pair, pair),
            None => false,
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

fn contains(rows: &[Row], pair: Pair) -> bool {
    match rows.get(lower_bound(rows, pair)) {
        Some(row) => equal(row.pair, pair),
        None => false,
    }
}

fn rows_valid(rows: &[Row], demand: usize, facts: &[Fact]) -> bool {
    let mut i = 0;
    let mut last = None;
    while i < rows.len() {
        let row = rows[i];
        let Some(fact) = facts.get(row.fact) else {
            return false;
        };
        if fact.demand != demand || !equal(row.pair, fact.pair) {
            return false;
        }
        if let Some(previous) = last {
            if !less(previous, row.pair) {
                return false;
            }
        }
        last = Some(row.pair);
        i += 1;
    }
    true
}

fn copy_covers(output: &[Row], input: &[Row], converse: bool) -> bool {
    let mut i = 0;
    while i < input.len() {
        let pair = input[i].pair;
        let pair = if converse { (pair.1, pair.0) } else { pair };
        if !contains(output, pair) {
            return false;
        }
        i += 1;
    }
    true
}

fn meet_covers(output: &[Row], first: &[Row], second: &[Row]) -> bool {
    let mut i = 0;
    while i < first.len() {
        let pair = first[i].pair;
        if contains(second, pair) && !contains(output, pair) {
            return false;
        }
        i += 1;
    }
    true
}

fn join_bucket(output: &[Row], second: &[Row], from: usize, middle: usize) -> bool {
    let mut j = lower_bound(second, (middle, 0));
    while j < second.len() {
        let (key, to) = second[j].pair;
        if key != middle {
            return true;
        }
        if !contains(output, (from, to)) {
            return false;
        }
        j += 1;
    }
    true
}

fn join_covers(output: &[Row], first: &[Row], second: &[Row]) -> bool {
    let mut i = 0;
    while i < first.len() {
        let (from, middle) = first[i].pair;
        if !join_bucket(output, second, from, middle) {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) fn rows(snapshot: &TableClaim, demand: usize) -> Option<&[Row]> {
    match snapshot.demands.get(demand) {
        Some(Some(rows)) => Some(rows),
        _ => None,
    }
}

fn closed(input: &Input, snapshot: &TableClaim, demand: usize, output: &[Row]) -> bool {
    let Some(&instruction) = input.instructions.get(demand) else {
        return false;
    };
    match instruction {
        Instruction::Zero => true,
        Instruction::Span { .. } => match seed(input, demand) {
            Some(pair) => contains(output, pair),
            None => false,
        },
        Instruction::Conv { body } => match rows(snapshot, body) {
            Some(body) => copy_covers(output, body, true),
            None => false,
        },
        Instruction::Call { definition } => {
            let Some(&body) = input.bodies.get(definition) else {
                return false;
            };
            match rows(snapshot, body) {
                Some(body) => copy_covers(output, body, false),
                None => false,
            }
        }
        Instruction::Or { left, right }
        | Instruction::And { left, right }
        | Instruction::Seq { left, right } => {
            let Some(left) = rows(snapshot, left) else {
                return false;
            };
            let Some(right) = rows(snapshot, right) else {
                return false;
            };
            match instruction {
                Instruction::Or { .. } => {
                    copy_covers(output, left, false) && copy_covers(output, right, false)
                }
                Instruction::And { .. } => {
                    if left.len() <= right.len() {
                        meet_covers(output, left, right)
                    } else {
                        meet_covers(output, right, left)
                    }
                }
                Instruction::Seq { .. } => join_covers(output, left, right),
                _ => false,
            }
        }
    }
}

fn facts_valid(input: &Input, facts: &[Fact]) -> bool {
    let mut i = 0;
    while i < facts.len() {
        if !derived(input, facts, i, facts[i]) {
            return false;
        }
        i += 1;
    }
    true
}

fn all_rows_valid(snapshot: &TableClaim) -> bool {
    let mut i = 0;
    while i < snapshot.demands.len() {
        if let Some(output) = rows(snapshot, i) {
            if !rows_valid(output, i, &snapshot.facts) {
                return false;
            }
        }
        i += 1;
    }
    true
}

fn all_closed(input: &Input, snapshot: &TableClaim) -> bool {
    let mut i = 0;
    while i < snapshot.demands.len() {
        if let Some(output) = rows(snapshot, i) {
            if !closed(input, snapshot, i, output) {
                return false;
            }
        }
        i += 1;
    }
    true
}

pub(crate) fn check(input: &Input, snapshot: &TableClaim) -> bool {
    snapshot.demands.len() == input.instructions.len()
        && facts_valid(input, &snapshot.facts)
        && all_rows_valid(snapshot)
        && all_closed(input, snapshot)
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
