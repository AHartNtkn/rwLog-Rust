//! Check a table's own work and the latest prefix of each registered input.

use crate::{checked_lifecycle, Lifecycle, Outstanding};

#[derive(Clone, Copy)]
pub enum InputProgress {
    Open,
    Unread,
    Drained,
    Empty,
}

pub fn input_progress(closed: bool, cursor: usize, rows: usize) -> InputProgress {
    if !closed {
        InputProgress::Open
    } else if rows == 0 {
        InputProgress::Empty
    } else if cursor == rows {
        InputProgress::Drained
    } else {
        InputProgress::Unread
    }
}

fn drained(input: InputProgress) -> bool {
    matches!(input, InputProgress::Drained | InputProgress::Empty)
}

/// A closed empty operand settles a conjunction even if its other input
/// can still grow. Otherwise every registered input must be fully serviced.
pub fn can_close(pending: usize, join: bool, left: InputProgress, right: InputProgress) -> bool {
    pending == 0
        && ((drained(left) && drained(right))
            || (join
                && (matches!(left, InputProgress::Empty) || matches!(right, InputProgress::Empty))))
}

/// Distinguish global quiescence from a root that is already exact.
pub fn query_lifecycle(
    queued: bool,
    outstanding: Outstanding,
    failed: bool,
    first_ticket: u64,
    next_ticket: u64,
    root_closed: bool,
) -> Lifecycle {
    match checked_lifecycle(queued, outstanding, failed, first_ticket, next_ticket) {
        Lifecycle::Pending if root_closed => Lifecycle::Complete,
        status => status,
    }
}
