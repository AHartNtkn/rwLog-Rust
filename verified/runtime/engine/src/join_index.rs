use std::collections::HashMap;
use std::ops::Range;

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

pub(super) enum Candidates {
    All(Range<usize>),
    Matching {
        key: HeadKey,
        same: Range<usize>,
        open: Range<usize>,
    },
}

impl Candidates {
    pub(super) fn is_empty(&self) -> bool {
        match self {
            Self::All(rows) => rows.is_empty(),
            Self::Matching { same, open, .. } => same.is_empty() && open.is_empty(),
        }
    }
}

impl HeadIndex {
    pub(super) fn insert(
        &mut self,
        key: HeadKey,
        row: usize,
    ) -> Result<(), std::collections::TryReserveError> {
        self.buckets.try_reserve(1)?;
        let bucket = self.buckets.entry(key).or_default();
        bucket.try_reserve(1)?;
        debug_assert!(bucket.last().is_none_or(|last| *last < row));
        bucket.push(row);
        Ok(())
    }

    fn rows(&self, key: HeadKey) -> &[usize] {
        self.buckets.get(&key).map_or(&[], Vec::as_slice)
    }

    pub(super) fn candidates(&self, key: HeadKey, length: usize) -> Candidates {
        match key {
            HeadKey::Open => Candidates::All(0..length),
            key => Candidates::Matching {
                key,
                same: 0..self.rows(key).len(),
                open: 0..self.rows(HeadKey::Open).len(),
            },
        }
    }

    pub(super) fn next(&self, candidates: &mut Candidates) -> Option<usize> {
        match candidates {
            Candidates::All(rows) => rows.next(),
            Candidates::Matching { key, same, open } => match (
                (same.start < same.end).then(|| self.rows(*key)[same.start]),
                (open.start < open.end).then(|| self.rows(HeadKey::Open)[open.start]),
            ) {
                (Some(a), Some(b)) if a < b => {
                    same.next();
                    Some(a)
                }
                (_, Some(b)) => {
                    open.next();
                    Some(b)
                }
                (Some(a), None) => {
                    same.next();
                    Some(a)
                }
                (None, None) => None,
            },
        }
    }
}
