//! Append one selected pair of scoped columns or one retained constraint.

use crate::columns::{self, JoinAction, JoinPosition};
use crate::{at, Answer, AnswerError, Draft};

pub(crate) trait Reserve {
    fn reserve<T>(items: &mut Vec<T>) -> bool;
}

pub(crate) fn push<T, Space: Reserve>(items: &mut Vec<T>, item: T) -> Result<(), AnswerError> {
    if items.len() == usize::MAX || !Space::reserve(items) {
        return Err(AnswerError::Capacity);
    }
    items.push(item);
    Ok(())
}

/// The two operand buffers are shared. This step copies only their
/// selected handles, with the right operand's fixed slot offset.
pub(crate) fn join<Space: Reserve>(
    left: &Answer,
    right: &Answer,
    position: &mut JoinPosition,
    draft: &mut Draft,
) -> Result<bool, AnswerError> {
    let offset = left.width;
    draft.width = offset
        .checked_add(right.width)
        .ok_or(AnswerError::Capacity)?;
    match columns::select_join(
        &left.columns,
        &right.columns,
        &left.constraints,
        &right.constraints,
        position,
    ) {
        JoinAction::Left((slot, term)) => {
            push::<_, Space>(&mut draft.terms.columns, (slot, at(term, 0)))?;
        }
        JoinAction::Right((slot, term)) => {
            push::<_, Space>(&mut draft.terms.columns, (slot, at(term, offset)))?;
        }
        JoinAction::Shared((slot, term), other) => {
            push::<_, Space>(&mut draft.terms.columns, (slot, at(term, 0)))?;
            push::<_, Space>(&mut draft.equations, (at(term, 0), at(other, offset)))?;
        }
        JoinAction::LeftConstraint(term) => {
            push::<_, Space>(&mut draft.terms.constraints, at(term, 0))?;
        }
        JoinAction::RightConstraint(term) => {
            push::<_, Space>(&mut draft.terms.constraints, at(term, offset))?;
        }
        JoinAction::Done => return Ok(true),
    }
    Ok(false)
}
