//! A bounded empty-result check for the captured atomic join fragment.

use crate::{
    eval::Expr,
    failure_capture::{self, CaptureStatus},
    failure_replay::{self, EvaluationStatus},
    store::Store,
};

pub(crate) struct Check {
    pub empty: bool,
    pub charged: usize,
}

fn is_exhausted(status: EvaluationStatus<'_>) -> bool {
    match status {
        EvaluationStatus::Exhausted(_) => true,
        _ => false,
    }
}

pub(crate) fn try_empty(
    arena: &mut Store,
    query: &Expr,
    fuel: usize,
    entry_capacity: usize,
) -> Check {
    let report = failure_capture::capture(arena, query, fuel, entry_capacity);
    let CaptureStatus::Ready(table) = report.status else {
        return Check {
            empty: false,
            charged: report.charged,
        };
    };
    let mask = [None, None];
    let available = fuel - report.charged;
    // The recognized fragment has two source leaves and no constraint costs.
    let scan = failure_replay::reevaluate(table.snapshot(), &mask, 2, available);
    Check {
        empty: is_exhausted(scan.status),
        charged: report.charged + scan.charged,
    }
}
