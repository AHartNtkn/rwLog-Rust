use std::collections::HashMap;

use rwlog_agenda::candidates;
use rwlog_answers::Answer;
use rwlog_graph::Arena;
use rwlog_term::{checked_join_head, JoinHead as HeadKey};

pub(super) fn head_key(row: &Answer, slot: usize, arena: &Arena) -> HeadKey {
    let candidate = row.column_index(slot);
    checked_join_head(arena.nodes(), &row.columns, slot, candidate)
}

/// Each side records rows in their delivery order. Cursors retain the end of
/// each bucket at creation, so later arrivals have their own pair obligations.
#[derive(Default)]
pub(super) struct HeadIndex {
    buckets: HashMap<HeadKey, Vec<usize>>,
}

pub(super) enum IndexError {
    Invalid,
    Capacity,
}

impl HeadIndex {
    pub(super) fn insert(&mut self, key: HeadKey, row: usize) -> Result<(), IndexError> {
        self.buckets
            .try_reserve(1)
            .map_err(|_| IndexError::Capacity)?;
        let bucket = self.buckets.entry(key).or_default();
        bucket.try_reserve(1).map_err(|_| IndexError::Capacity)?;
        if candidates::append_index(bucket, row) {
            Ok(())
        } else {
            Err(IndexError::Invalid)
        }
    }

    fn rows(&self, key: HeadKey) -> &[usize] {
        match self.buckets.get(&key) {
            Some(bucket) => bucket,
            None => &[],
        }
    }

    pub(super) fn bucket_lengths(&self, key: HeadKey) -> (usize, usize) {
        let (same, open) = self.bucket_slices(key);
        (same.len(), open.len())
    }

    pub(super) fn bucket_slices(&self, key: HeadKey) -> (&[usize], &[usize]) {
        (self.rows(key), self.rows(HeadKey::Open))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use candidates::{Cursor, Next, Wanted};

    fn next(index: &HeadIndex, key: HeadKey, pending: &mut Cursor) -> Option<usize> {
        let (same, open) = index.bucket_slices(key);
        match candidates::step(*pending, same, open) {
            Next::Invalid | Next::Finished => None,
            Next::Row { index, cursor } => {
                *pending = cursor;
                Some(index)
            }
        }
    }

    #[test]
    fn retained_cursor_ignores_later_compatible_bucket_appends() {
        let mut index = HeadIndex::default();
        let a = HeadKey::Symbol(7);
        let b = HeadKey::Symbol(9);
        for (row, key) in [HeadKey::Open, a, b, HeadKey::Application, HeadKey::Open, a]
            .into_iter()
            .enumerate()
        {
            assert!(index.insert(key, row).is_ok());
        }

        let (same, open) = index.bucket_lengths(a);
        let frozen = candidates::admit(true, 0, 0, 6, Wanted::Matching { same, open })
            .unwrap()
            .frozen;
        let mut captured = frozen.cursor;
        assert_eq!(frozen.count, 4);
        assert_eq!(next(&index, a, &mut captured), Some(0));
        assert!(index.insert(HeadKey::Open, 6).is_ok());
        assert!(index.insert(a, 7).is_ok());

        assert_eq!(next(&index, a, &mut captured), Some(1));
        assert_eq!(next(&index, a, &mut captured), Some(4));
        assert_eq!(next(&index, a, &mut captured), Some(5));
        assert!(candidates::is_empty(captured));
        assert_eq!(next(&index, a, &mut captured), None);
        assert!(matches!(index.insert(a, 7), Err(IndexError::Invalid)));

        let (same, open) = index.bucket_lengths(a);
        let frozen = candidates::admit(true, 0, 0, 8, Wanted::Matching { same, open })
            .unwrap()
            .frozen;
        let mut later = frozen.cursor;
        assert_eq!(frozen.count, 6);
        assert_eq!(
            (0..frozen.count)
                .map(|_| next(&index, a, &mut later).unwrap())
                .collect::<Vec<_>>(),
            [0, 1, 4, 5, 6, 7]
        );
        assert!(candidates::is_empty(later));
    }
}
