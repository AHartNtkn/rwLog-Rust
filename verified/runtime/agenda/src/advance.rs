//! Budgeted service of the live FIFO using its native state adapter.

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
