//! Checked cursor and lifecycle operations used by the live agenda.

pub mod advance;
pub mod candidates;
pub mod completion;
pub mod component_request;
pub mod delivery;
pub mod producer;
pub mod publication;
pub mod queue;
pub mod reduction;
pub mod registry;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CursorStep {
    pub row: usize,
    pub next: usize,
    pub more: bool,
}

/// Advance one reader over a stable row prefix.
pub fn consume_cursor(next: usize, length: usize) -> Option<CursorStep> {
    if next >= length {
        return None;
    }
    let after = next + 1;
    Some(CursorStep {
        row: next,
        next: after,
        more: after < length,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct JoinStep {
    pub left_seen: usize,
    pub right_seen: usize,
    pub opposite_limit: usize,
}

/// Assign each ordered pair to the arrival that first sees both operands.
/// The arrival must be the next row on its own side.
pub fn join_prefix(
    arrived_left: bool,
    row: usize,
    left_seen: usize,
    right_seen: usize,
) -> Option<JoinStep> {
    let this_seen = if arrived_left { left_seen } else { right_seen };
    if row != this_seen {
        return None;
    }
    let Some(after) = row.checked_add(1) else {
        return None;
    };
    if arrived_left {
        Some(JoinStep {
            left_seen: after,
            right_seen,
            opposite_limit: right_seen,
        })
    } else {
        Some(JoinStep {
            left_seen,
            right_seen: after,
            opposite_limit: left_seen,
        })
    }
}

pub fn resume_prefix(next: usize, limit: usize) -> Option<usize> {
    if next >= limit {
        return None;
    }
    let after = next + 1;
    if after < limit {
        Some(after)
    } else {
        None
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Outstanding {
    pub activations: usize,
    pub deliveries: usize,
    pub pairs: usize,
    pub kernels: usize,
    pub reductions: usize,
    pub publications: usize,
}

impl Outstanding {
    pub fn is_empty(self) -> bool {
        self.activations == 0
            && self.deliveries == 0
            && self.pairs == 0
            && self.kernels == 0
            && self.reductions == 0
            && self.publications == 0
    }
}

/// Check that the popped task has the first pending ticket and that this
/// ticket was issued. The upper bound also makes the increment safe.
pub fn dispatch_ticket(first: u64, allocated: u64, ticket: u64) -> Option<u64> {
    if first != ticket || ticket >= allocated {
        None
    } else {
        Some(first + 1)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Lifecycle {
    Pending,
    Complete,
    Failed,
    Unscheduled,
}

/// An empty queue completes only after every outstanding obligation drains.
pub fn classify(queued: bool, outstanding: Outstanding, failed: bool) -> Lifecycle {
    if failed {
        Lifecycle::Failed
    } else if queued {
        Lifecycle::Pending
    } else if outstanding.is_empty() {
        Lifecycle::Complete
    } else {
        Lifecycle::Unscheduled
    }
}

pub fn checked_lifecycle(
    queued: bool,
    outstanding: Outstanding,
    failed: bool,
    first_ticket: u64,
    next_ticket: u64,
) -> Lifecycle {
    match classify(queued, outstanding, failed) {
        Lifecycle::Failed => Lifecycle::Failed,
        Lifecycle::Pending if first_ticket < next_ticket => Lifecycle::Pending,
        Lifecycle::Complete if first_ticket == next_ticket => Lifecycle::Complete,
        _ => Lifecycle::Unscheduled,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dispatch_checks_ticket_order_and_allocation() {
        assert_eq!(dispatch_ticket(4, 7, 4), Some(5));
        assert_eq!(dispatch_ticket(4, 7, 5), None);
        assert_eq!(dispatch_ticket(u64::MAX, u64::MAX, u64::MAX), None);
    }

    #[test]
    fn pending_kernels_and_unread_rows_block_completion() {
        let debt = Outstanding {
            deliveries: 2,
            kernels: 1,
            ..Outstanding::default()
        };
        assert_eq!(classify(false, debt, false), Lifecycle::Unscheduled);
        assert_eq!(classify(true, debt, false), Lifecycle::Pending);
        assert_eq!(
            classify(false, Outstanding::default(), false),
            Lifecycle::Complete
        );
        assert_eq!(
            classify(false, Outstanding::default(), true),
            Lifecycle::Failed
        );
    }

    #[test]
    fn reader_and_join_bounds_do_not_overflow() {
        assert_eq!(consume_cursor(usize::MAX, usize::MAX), None);
        assert_eq!(resume_prefix(usize::MAX - 1, usize::MAX), None);
        assert_eq!(join_prefix(true, usize::MAX, usize::MAX, 4), None);
        assert_eq!(join_prefix(true, 2, 3, 4), None);
        assert_eq!(
            join_prefix(false, 4, 3, 4),
            Some(JoinStep {
                left_seen: 3,
                right_seen: 5,
                opposite_limit: 3,
            })
        );
    }
}
