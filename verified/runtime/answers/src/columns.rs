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
