//! One bounded step of the ordered public-column operations.

pub(crate) type Column = (usize, usize);

pub(crate) enum Merge {
    Left(Column),
    Right(Column),
    Shared(Column, usize),
    End,
}

pub(crate) fn merge(left: Option<Column>, right: Option<Column>) -> Merge {
    match (left, right) {
        (Some(left), Some(right)) => {
            if left.0 < right.0 {
                Merge::Left(left)
            } else if left.0 == right.0 {
                Merge::Shared(left, right.1)
            } else {
                Merge::Right(right)
            }
        }
        (Some(left), None) => Merge::Left(left),
        (None, Some(right)) => Merge::Right(right),
        (None, None) => Merge::End,
    }
}

pub(crate) fn hide(slot: usize, count: usize) -> Option<usize> {
    slot.checked_sub(count)
}

pub(crate) fn transport(slot: usize, left: usize, right: usize) -> Option<usize> {
    match slot {
        0 => Some(left),
        1 => Some(right),
        _ => None,
    }
}

pub(crate) struct JoinPosition {
    pub(crate) left_column: usize,
    pub(crate) right_column: usize,
    pub(crate) left_constraint: usize,
    pub(crate) right_constraint: usize,
}

pub(crate) enum JoinAction {
    Left(Column),
    Right(Column),
    Shared(Column, usize),
    LeftConstraint(usize),
    RightConstraint(usize),
    Done,
}

pub(crate) fn read_at<T: Copy>(items: &[T], index: usize) -> Option<T> {
    if index < items.len() {
        Some(items[index])
    } else {
        None
    }
}

fn contains_ground(items: &[Column], request: (Option<Column>, Option<usize>)) -> bool {
    let (required, candidate) = request;
    let Some((slot, ground)) = required else {
        return true;
    };
    let Some(index) = candidate else {
        return false;
    };
    match read_at(items, index) {
        Some((seen_slot, seen_term)) => slot == seen_slot && ground == seen_term,
        None => false,
    }
}

pub(crate) fn covers_ground(
    items: &[Column],
    first: (Option<Column>, Option<usize>),
    second: (Option<Column>, Option<usize>),
) -> bool {
    contains_ground(items, first) && contains_ground(items, second)
}

/// Consume one ordered merge item, or one constraint after both column
/// prefixes have been exhausted.
pub(crate) fn select_join(
    left: &[Column],
    right: &[Column],
    left_constraints: &[usize],
    right_constraints: &[usize],
    position: &mut JoinPosition,
) -> JoinAction {
    let lhs = read_at(left, position.left_column);
    let rhs = read_at(right, position.right_column);
    match merge(lhs, rhs) {
        Merge::Left(column) => {
            position.left_column += 1;
            JoinAction::Left(column)
        }
        Merge::Right(column) => {
            position.right_column += 1;
            JoinAction::Right(column)
        }
        Merge::Shared(column, other) => {
            position.left_column += 1;
            position.right_column += 1;
            JoinAction::Shared(column, other)
        }
        Merge::End => {
            if let Some(item) = read_at(left_constraints, position.left_constraint) {
                position.left_constraint += 1;
                JoinAction::LeftConstraint(item)
            } else if let Some(item) = read_at(right_constraints, position.right_constraint) {
                position.right_constraint += 1;
                JoinAction::RightConstraint(item)
            } else {
                JoinAction::Done
            }
        }
    }
}
