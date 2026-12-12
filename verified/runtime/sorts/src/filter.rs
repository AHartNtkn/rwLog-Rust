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

pub trait GuardBuffer {
    fn truncate(guards: &mut Vec<usize>, kept: usize);
}

pub struct VecGuards;

impl GuardBuffer for VecGuards {
    fn truncate(guards: &mut Vec<usize>, kept: usize) {
        guards.truncate(kept);
    }
}

pub enum CheckedRow {
    Pending,
    Refuted,
    Retain,
    Visible,
    Project,
}

/// Finish the live filter before choosing how to handle hidden variables.
pub fn check_row<Buffer: GuardBuffer, Error, Poll: GuardPoll<Error>>(
    cursor: &mut Cursor,
    guards: &mut Vec<usize>,
    poll: &mut Poll,
    width: usize,
    visible: usize,
) -> Result<CheckedRow, Error> {
    let kept = match step(cursor, guards, poll)? {
        FilterStep::Pending => return Ok(CheckedRow::Pending),
        FilterStep::Refuted => return Ok(CheckedRow::Refuted),
        FilterStep::Done(kept) => kept,
    };
    Buffer::truncate(guards, kept);
    Ok(if width == visible {
        CheckedRow::Retain
    } else if guards.is_empty() {
        CheckedRow::Visible
    } else {
        CheckedRow::Project
    })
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
