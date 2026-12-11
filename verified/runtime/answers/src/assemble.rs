//! Assemble scoped drafts one column or retained constraint at a time.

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

/// A demand restriction shares the two ground handles from its key.
pub(crate) fn restriction<Space: Reserve>(
    first: Option<columns::Column>,
    second: Option<columns::Column>,
) -> Result<Answer, AnswerError> {
    let mut row = Answer::unit();
    if let Some(binding) = first {
        push::<_, Space>(&mut row.columns, binding)?;
    }
    if let Some(binding) = second {
        push::<_, Space>(&mut row.columns, binding)?;
    }
    Ok(row)
}

pub(crate) trait ConstraintIndex {
    fn insert_constraint(&mut self, term: usize) -> Result<bool, AnswerError>;
}

pub(crate) fn write_column<Space: Reserve>(
    row: &mut Answer,
    slot: usize,
    term: usize,
    visible: usize,
) -> Result<(), AnswerError> {
    push::<_, Space>(&mut row.columns, (slot, term))?;
    row.visible_width = visible;
    Ok(())
}

pub(crate) fn write_constraint<Space: Reserve, Index: ConstraintIndex>(
    row: &mut Answer,
    seen: &mut Index,
    term: usize,
) -> Result<(), AnswerError> {
    if seen.insert_constraint(term)? {
        push::<_, Space>(&mut row.constraints, term)?;
    }
    Ok(())
}

pub(crate) fn finish_row(row: &mut Answer, width: usize) -> Answer {
    let mut answer = std::mem::replace(row, Answer::unit());
    answer.width = width;
    answer
}

pub(crate) trait OrderedLocals {
    fn next_local(&mut self) -> Option<(usize, usize)>;
}

/// Emit one original variable handle in public coordinate order.
pub(crate) fn emit_local<Space: Reserve, Locals: OrderedLocals>(
    draft: &mut Draft,
    locals: &mut Locals,
) -> Result<bool, AnswerError> {
    let Some((slot, term)) = locals.next_local() else {
        return Ok(true);
    };
    push::<_, Space>(&mut draft.terms.columns, (slot, at(term, 0)))?;
    Ok(false)
}

pub(crate) fn equation<Space: Reserve>(
    draft: &mut Draft,
    left: usize,
    right: usize,
    left_width: Option<usize>,
    right_width: Option<usize>,
) -> Result<(), AnswerError> {
    let left_width = left_width.ok_or(AnswerError::Malformed)?;
    let right_width = right_width.ok_or(AnswerError::Malformed)?;
    draft.width = if left_width < right_width {
        right_width
    } else {
        left_width
    };
    push::<_, Space>(&mut draft.equations, (at(left, 0), at(right, 0)))
}

pub(crate) fn domain<Space: Reserve>(
    draft: &mut Draft,
    condition: usize,
    width: Option<usize>,
) -> Result<(), AnswerError> {
    draft.width = width.ok_or(AnswerError::Malformed)?;
    push::<_, Space>(&mut draft.terms.constraints, at(condition, 0))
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

#[derive(Clone, Copy)]
pub(crate) enum PortMap {
    Hide(usize),
    Transport(usize, usize),
}

pub(crate) struct MapPosition {
    pub(crate) column: usize,
    pub(crate) constraint: usize,
}

fn transport_column<Space: Reserve>(
    draft: &mut Draft,
    destination: usize,
    term: usize,
) -> Result<(), AnswerError> {
    let columns = &mut draft.terms.columns;
    let input = at(term, 0);
    if columns.len() > 1 {
        return Err(AnswerError::Malformed);
    }
    if let Some(previous) = columns::read_at(columns, 0) {
        if destination == previous.0 {
            return push::<_, Space>(&mut draft.equations, (previous.1, input));
        }
        if destination < previous.0 {
            push::<_, Space>(columns, (destination, input))?;
            columns.swap(0, 1);
            return Ok(());
        }
    }
    push::<_, Space>(columns, (destination, input))
}

/// Change the exposed columns while keeping their original local scope
/// and carrying all constraints into the output draft.
pub(crate) fn map<Space: Reserve>(
    row: &Answer,
    route: PortMap,
    position: &mut MapPosition,
    draft: &mut Draft,
) -> Result<bool, AnswerError> {
    if let Some((slot, term)) = columns::read_at(&row.columns, position.column) {
        match route {
            PortMap::Hide(count) => {
                if let Some(kept) = columns::hide(slot, count) {
                    push::<_, Space>(&mut draft.terms.columns, (kept, at(term, 0)))?;
                }
            }
            PortMap::Transport(left, right) => {
                if let Some(kept) = columns::transport(slot, left, right) {
                    transport_column::<Space>(draft, kept, term)?;
                }
            }
        }
        position.column += 1;
        return Ok(false);
    }
    if let Some(condition) = columns::read_at(&row.constraints, position.constraint) {
        push::<_, Space>(&mut draft.terms.constraints, at(condition, 0))?;
        position.constraint += 1;
        return Ok(false);
    }
    Ok(true)
}
