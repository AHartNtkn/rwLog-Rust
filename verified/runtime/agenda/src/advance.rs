//! Budgeted service of the live FIFO using its native state adapter.

use crate::{completion::query_lifecycle, Lifecycle, Outstanding};

pub struct QueryState {
    pub queued: bool,
    pub outstanding: Outstanding,
    pub first_ticket: u64,
    pub next_ticket: u64,
    pub root_closed: bool,
}

/// Read the outcome of the same physical agenda and root table used by service.
/// A successful result carries whether the query has completed.
pub fn query_status<Error>(
    state: QueryState,
    failure: Option<Error>,
    invalid: Error,
    unscheduled: Error,
) -> Result<bool, Error> {
    if let Some(error) = failure {
        return Err(error);
    }
    match query_lifecycle(
        state.queued,
        state.outstanding,
        false,
        state.first_ticket,
        state.next_ticket,
        state.root_closed,
    ) {
        Lifecycle::Pending => Ok(false),
        Lifecycle::Complete => Ok(true),
        Lifecycle::Failed => Err(invalid),
        Lifecycle::Unscheduled => Err(unscheduled),
    }
}

pub trait Service {
    type Status;

    fn rows(&self) -> usize;
    fn pump_one(&mut self) -> Option<()>;
    fn status(&self) -> Self::Status;
}

pub struct Report<Status> {
    pub status: Status,
    pub spent: usize,
    pub first: usize,
    pub end: usize,
}

pub fn advance<S: Service>(state: &mut S, work: usize) -> Report<S::Status> {
    let first = state.rows();
    let mut spent = 0;
    while spent < work {
        match state.pump_one() {
            Some(()) => spent += 1,
            None => break,
        }
    }
    Report {
        status: state.status(),
        spent,
        first,
        end: state.rows(),
    }
}
