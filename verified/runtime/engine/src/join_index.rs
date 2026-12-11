use std::collections::HashMap;

use rwlog_agenda::candidates::{self, Cursor, Frozen, Next, Wanted};
use rwlog_agenda::JoinStep;
use rwlog_answers::Answer;
use rwlog_graph::Arena;
use rwlog_term::Node;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum HeadKey {
    Open,
    Symbol(usize),
    Application,
}

impl HeadKey {
    pub(super) fn of(row: &Answer, slot: usize, arena: &Arena) -> Self {
        let Ok(index) = row.columns.binary_search_by_key(&slot, |&(slot, _)| slot) else {
            return Self::Open;
        };
        let term = row.columns[index].1;
        match arena.nodes().get(term) {
            Some(Node::Sym(symbol)) => Self::Symbol(*symbol),
            Some(Node::App(..)) => Self::Application,
            _ => Self::Open,
        }
    }
}

/// Each side records rows in their delivery order. Cursors retain the end of
/// each bucket at creation, so later arrivals have their own pair obligations.
#[derive(Default)]
pub(super) struct HeadIndex {
    buckets: HashMap<HeadKey, Vec<usize>>,
}

pub(super) struct Candidates {
    key: Option<HeadKey>,
    cursor: Cursor,
}

impl Candidates {
    fn from_frozen(key: Option<HeadKey>, frozen: Frozen) -> (Self, usize) {
        (
            Self {
                key,
                cursor: frozen.cursor,
            },
            frozen.count,
        )
    }

    pub(super) fn is_empty(&self) -> bool {
        candidates::is_empty(self.cursor)
    }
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
        self.buckets.get(&key).map_or(&[], Vec::as_slice)
    }

    pub(super) fn admit(
        &self,
        key: Option<HeadKey>,
        arrived_left: bool,
        row: usize,
        left_seen: usize,
        right_seen: usize,
    ) -> Option<(Candidates, usize, JoinStep)> {
        let rigid = key.filter(|key| *key != HeadKey::Open);
        let wanted = match rigid {
            Some(key) => Wanted::Matching {
                same: self.rows(key).len(),
                open: self.rows(HeadKey::Open).len(),
            },
            None => Wanted::All,
        };
        let admitted = candidates::admit(arrived_left, row, left_seen, right_seen, wanted)?;
        let (cursor, count) = Candidates::from_frozen(rigid, admitted.frozen);
        Some((cursor, count, admitted.update))
    }

    pub(super) fn next(&self, pending: &mut Candidates) -> Option<usize> {
        let (same, open) = match pending.key {
            Some(key) => (self.rows(key), self.rows(HeadKey::Open)),
            None => (&[][..], &[][..]),
        };
        match candidates::step(pending.cursor, same, open) {
            Next::Invalid | Next::Finished => None,
            Next::Row { index, cursor } => {
                pending.cursor = cursor;
                Some(index)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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

        let (mut captured, count, _) = index.admit(Some(a), true, 0, 0, 6).unwrap();
        assert_eq!(count, 4);
        assert_eq!(index.next(&mut captured), Some(0));
        assert!(index.insert(HeadKey::Open, 6).is_ok());
        assert!(index.insert(a, 7).is_ok());

        assert_eq!(index.next(&mut captured), Some(1));
        assert_eq!(index.next(&mut captured), Some(4));
        assert_eq!(index.next(&mut captured), Some(5));
        assert!(captured.is_empty());
        assert_eq!(index.next(&mut captured), None);
        assert!(matches!(index.insert(a, 7), Err(IndexError::Invalid)));

        let (mut later, count, _) = index.admit(Some(a), true, 0, 0, 8).unwrap();
        assert_eq!(count, 6);
        assert_eq!(
            (0..count)
                .map(|_| index.next(&mut later).unwrap())
                .collect::<Vec<_>>(),
            [0, 1, 4, 5, 6, 7]
        );
        assert!(later.is_empty());
    }
}
