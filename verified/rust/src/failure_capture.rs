//! Capture the complete finite table of an atomic two-factor source join.

use crate::{
    eval::Expr,
    failure_replay::{self, Candidate, Entry, Fact, Snapshot},
    span::Span,
    store::{Node, Store},
};

type AtomPair = (u32, u32);

#[derive(Clone, Copy)]
pub enum Decline {
    Unsupported,
    BudgetLimit,
    CapacityLimit,
}

pub struct Captured {
    entries: Vec<Entry>,
}

impl Captured {
    /// Public coordinates are the input and output of the source join.
    pub fn snapshot(&self) -> Snapshot<'_> {
        failure_replay::snapshot(2, &self.entries)
    }
}

pub enum CaptureStatus {
    Ready(Captured),
    Declined(Decline),
}

pub struct CaptureReport {
    pub status: CaptureStatus,
    pub charged: usize,
}

struct Rows {
    pairs: Vec<AtomPair>,
    remaining: usize,
    declined: Option<Decline>,
}

fn atomic_span(arena: &mut Store, span: Span) -> Option<AtomPair> {
    let Some(Node::Nil) = arena.inspect(span.c) else {
        return None;
    };
    let Some(Node::Sym(left)) = arena.inspect(span.l) else {
        return None;
    };
    let Some(Node::Sym(right)) = arena.inspect(span.r) else {
        return None;
    };
    Some((left, right))
}

fn read_factor(arena: &mut Store, expr: &Expr, mut rows: Rows) -> Rows {
    if rows.remaining == 0 {
        rows.declined = Some(Decline::BudgetLimit);
        return rows;
    }
    rows.remaining -= 1;
    match expr {
        Expr::Zero => rows,
        Expr::Or(left, right) => {
            let out = read_factor(arena, left, rows);
            if out.declined.is_some() {
                out
            } else {
                read_factor(arena, right, out)
            }
        }
        Expr::Span(span) => {
            match atomic_span(arena, *span) {
                Some(pair) => rows.pairs.push(pair),
                None => rows.declined = Some(Decline::Unsupported),
            }
            rows
        }
        _ => {
            rows.declined = Some(Decline::Unsupported);
            rows
        }
    }
}

// Each entry is smaller than 128 bytes on the supported platforms. Leave
// another factor of two for geometric allocation growth.
const MAX_ENTRIES: usize = isize::MAX as usize / 256;

fn fits(left: usize, right: usize, limit: usize) -> bool {
    if limit == 0 {
        return false;
    }
    if left == 0 {
        return true;
    }
    right <= (limit - 1) / left
}

fn left_fact(pair: AtomPair) -> Fact {
    let mut bindings = Vec::new();
    bindings.push(Some(pair.0));
    bindings.push(None);
    let mut join_values = Vec::new();
    join_values.push(pair.1);
    Fact {
        bindings,
        join_values,
        grade: 1,
    }
}

fn right_fact(pair: AtomPair) -> Fact {
    let mut bindings = Vec::new();
    bindings.push(None);
    bindings.push(Some(pair.1));
    let mut join_values = Vec::new();
    join_values.push(pair.0);
    Fact {
        bindings,
        join_values,
        grade: 1,
    }
}

fn append_right(mut entries: Vec<Entry>, left: AtomPair, right: &[AtomPair]) -> Vec<Entry> {
    let mut j = 0;
    while j < right.len() {
        entries.push(Entry::Candidate(Candidate {
            left: left_fact(left),
            right: right_fact(right[j]),
            unfolded_calls: 0,
        }));
        j += 1;
    }
    entries
}

fn materialize(left: &[AtomPair], right: &[AtomPair]) -> Captured {
    let mut entries = Vec::new();
    entries.push(Entry::Alternative);
    let mut i = 0;
    while i < left.len() {
        entries = append_right(entries, left[i], right);
        i += 1;
    }
    Captured { entries }
}

/// Inspect a single source composition whose factors are zero, unions, or
/// unconstrained ground symbol spans. One unit is reserved per visited
/// expression and per emitted entry. Table capacity is checked before any
/// Cartesian rows are emitted.
pub fn capture(
    arena: &mut Store,
    query: &Expr,
    fuel: usize,
    entry_capacity: usize,
) -> CaptureReport {
    if fuel == 0 {
        return CaptureReport {
            status: CaptureStatus::Declined(Decline::BudgetLimit),
            charged: 0,
        };
    }
    let Expr::Seq(left, right) = query else {
        return CaptureReport {
            status: CaptureStatus::Declined(Decline::Unsupported),
            charged: 1,
        };
    };
    let first = read_factor(
        arena,
        left,
        Rows {
            pairs: Vec::new(),
            remaining: fuel - 1,
            declined: None,
        },
    );
    if let Some(decline) = first.declined {
        return CaptureReport {
            status: CaptureStatus::Declined(decline),
            charged: fuel - first.remaining,
        };
    }
    let second = read_factor(
        arena,
        right,
        Rows {
            pairs: Vec::new(),
            remaining: first.remaining,
            declined: None,
        },
    );
    let charged = fuel - second.remaining;
    if let Some(decline) = second.declined {
        return CaptureReport {
            status: CaptureStatus::Declined(decline),
            charged,
        };
    }
    let l = first.pairs.len();
    let r = second.pairs.len();
    if !fits(l, r, entry_capacity) || !fits(l, r, MAX_ENTRIES) {
        return CaptureReport {
            status: CaptureStatus::Declined(Decline::CapacityLimit),
            charged,
        };
    }
    if !fits(l, r, second.remaining) {
        return CaptureReport {
            status: CaptureStatus::Declined(Decline::BudgetLimit),
            charged,
        };
    }
    let captured = materialize(&first.pairs, &second.pairs);
    let charged = charged + captured.entries.len();
    CaptureReport {
        status: CaptureStatus::Ready(captured),
        charged,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::failure_replay::{reevaluate, EvaluationStatus};

    fn fact(arena: &mut Store, left: u32, right: u32) -> Expr {
        let l = arena.alloc(Node::Sym(left));
        let r = arena.alloc(Node::Sym(right));
        let c = arena.alloc(Node::Nil);
        Expr::Span(Span { l, r, c })
    }

    #[test]
    fn scans_source_and_keeps_capacity_declines_distinct() {
        let mut arena = Store::new();
        let noise = fact(&mut arena, 0, 2);
        let support = fact(&mut arena, 1, 3);
        let filter = fact(&mut arena, 3, 4);
        let query = Expr::Seq(
            Box::new(Expr::Or(Box::new(noise), Box::new(support))),
            Box::new(filter),
        );
        assert!(matches!(
            capture(&mut arena, &query, 4, 3).status,
            CaptureStatus::Declined(Decline::BudgetLimit)
        ));
        assert!(matches!(
            capture(&mut arena, &query, 8, 2).status,
            CaptureStatus::Declined(Decline::CapacityLimit)
        ));
        let report = capture(&mut arena, &query, 8, 3);
        assert_eq!(report.charged, 8);
        let CaptureStatus::Ready(table) = report.status else {
            panic!("capture covers both finite join candidates");
        };
        let EvaluationStatus::Witness(witness) =
            reevaluate(table.snapshot(), &[None, None], 2, 17).status
        else {
            panic!("the second pair is compatible");
        };
        assert_eq!(witness.position(), 2);
        assert_eq!(witness.coordinate(0), Some(1));
        assert_eq!(witness.coordinate(1), Some(4));
        let EvaluationStatus::Exhausted(closed) =
            reevaluate(table.snapshot(), &[Some(0), None], 2, 17).status
        else {
            panic!("both pairs contradict the pinned demand");
        };
        assert_eq!(
            closed
                .exclusion()
                .unwrap()
                .probe(&[Some(0), Some(4)], 2, 3)
                .answer,
            Some(true)
        );
    }
}
