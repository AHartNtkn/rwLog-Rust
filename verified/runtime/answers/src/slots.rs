//! Allocate at most one empty register per answer-job ticket.

use crate::AnswerError;

pub(crate) trait AllocateSlot<T> {
    fn push_empty(slots: &mut Vec<Option<T>>) -> Result<(), AnswerError>;
}

pub(crate) struct CheckedSlots;

impl<T> AllocateSlot<T> for CheckedSlots {
    fn push_empty(slots: &mut Vec<Option<T>>) -> Result<(), AnswerError> {
        crate::append_checked(slots, None)
    }
}

pub(crate) fn prepare<T, A: AllocateSlot<T>>(
    slots: &mut Vec<Option<T>>,
    width: usize,
) -> Result<bool, AnswerError> {
    if slots.len() == width {
        return Ok(true);
    }
    A::push_empty(slots)?;
    Ok(false)
}
