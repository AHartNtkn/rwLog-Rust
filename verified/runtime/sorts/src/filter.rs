//! Resumable stable compaction of a row's constraint handles.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardStep {
    Pending,
    Residual,
    Holds(bool),
}

pub trait GuardPoll<Error> {
    fn poll(&mut self, term: usize) -> Result<GuardStep, Error>;
}

#[derive(Default)]
pub struct Cursor {
    next: usize,
    kept: usize,
}

pub enum FilterStep {
    Pending,
    Done(usize),
    Refuted,
}

/// Use the same slice until completion. Writes affect only the processed
/// prefix, so a suspended observation always resumes with its original term.
pub fn step<Error, Poll: GuardPoll<Error>>(
    cursor: &mut Cursor,
    guards: &mut [usize],
    poll: &mut Poll,
) -> Result<FilterStep, Error> {
    if cursor.next == guards.len() {
        return Ok(FilterStep::Done(cursor.kept));
    }
    let term = guards[cursor.next];
    match poll.poll(term)? {
        GuardStep::Pending => return Ok(FilterStep::Pending),
        GuardStep::Residual => {
            guards[cursor.kept] = term;
            cursor.kept += 1;
        }
        GuardStep::Holds(false) => return Ok(FilterStep::Refuted),
        GuardStep::Holds(true) => {}
    }
    cursor.next += 1;
    Ok(FilterStep::Pending)
}
