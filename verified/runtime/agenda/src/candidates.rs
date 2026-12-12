//! Bounded candidate cursors over the captured prefixes of reader buckets.

use crate::{delivery::Arrival, join_prefix, JoinStep};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Interval {
    pub next: usize,
    pub end: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Cursor {
    All(Interval),
    Matching { same: Interval, open: Interval },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Frozen {
    pub cursor: Cursor,
    pub count: usize,
}

pub fn freeze_all(limit: usize) -> Frozen {
    Frozen {
        cursor: Cursor::All(Interval {
            next: 0,
            end: limit,
        }),
        count: limit,
    }
}

pub fn freeze_matching(same: usize, open: usize, limit: usize) -> Option<Frozen> {
    let Some(count) = same.checked_add(open) else {
        return None;
    };
    if count > limit {
        return None;
    }
    Some(Frozen {
        cursor: Cursor::Matching {
            same: Interval { next: 0, end: same },
            open: Interval { next: 0, end: open },
        },
        count,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Wanted {
    All,
    Matching { same: usize, open: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Admission {
    pub update: JoinStep,
    pub frozen: Frozen,
}

/// Admit one side's next delivery and freeze its prior opposite candidates.
pub fn admit(
    arrived_left: bool,
    row: usize,
    left_seen: usize,
    right_seen: usize,
    wanted: Wanted,
) -> Option<Admission> {
    let Some(update) = join_prefix(arrived_left, row, left_seen, right_seen) else {
        return None;
    };
    let limit = update.opposite_limit;
    let frozen = match wanted {
        Wanted::All => freeze_all(limit),
        Wanted::Matching { same, open } => {
            let Some(frozen) = freeze_matching(same, open, limit) else {
                return None;
            };
            frozen
        }
    };
    Some(Admission { update, frozen })
}

#[derive(Clone, Copy)]
pub struct JoinArrival {
    pub target: usize,
    pub source: usize,
    pub opposite: usize,
    pub row: usize,
    pub left: bool,
}

pub struct JoinWork<Key> {
    pub arrival: JoinArrival,
    pub opposite_limit: usize,
    pub key: Option<Key>,
    pub frozen: Frozen,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RowId {
    pub node: usize,
    pub index: usize,
}

pub struct Joined {
    pub target: usize,
    pub left: RowId,
    pub right: RowId,
}

pub trait ArrivalSink<Key, Error> {
    fn seen(&self, target: usize) -> (usize, usize);
    fn bucket_lengths(&self, target: usize, left: bool, key: Key) -> (usize, usize);
    fn index_row(&mut self, arrival: JoinArrival, key: Key) -> Result<(), Error>;
    fn pairs(&self) -> usize;
    fn record_admission(&mut self, target: usize, update: JoinStep, outstanding: usize);
    fn enqueue_pairs(&mut self, work: JoinWork<Key>) -> Result<(), Error>;
}

pub trait PairSink<Key, Row, Error> {
    fn opposite_buckets(&self, arrival: JoinArrival, key: Key) -> (&[usize], &[usize]);
    fn read_row(&self, row: RowId) -> Option<Row>;
    fn record_pairs(&mut self, outstanding: usize);
    fn submit_match(&mut self, target: usize, left: Row, right: Row) -> Result<(), Error>;
}

/// Capture the opposite prefix at delivery and queue precisely that cursor.
pub fn admit_delivery<Key: Copy + PartialEq, Error, Host: ArrivalSink<Key, Error>>(
    host: &mut Host,
    arrival: JoinArrival,
    key: Option<Key>,
    open: Key,
    invalid: Error,
    capacity: Error,
) -> Result<Arrival, Error> {
    let rigid = match key {
        Some(key) if key != open => Some(key),
        _ => None,
    };
    let (left_seen, right_seen) = host.seen(arrival.target);
    let wanted = match rigid {
        Some(key) => {
            let (same, open) = host.bucket_lengths(arrival.target, arrival.left, key);
            Wanted::Matching { same, open }
        }
        None => Wanted::All,
    };
    let admission =
        admit(arrival.left, arrival.row, left_seen, right_seen, wanted).ok_or(invalid)?;
    let indexed = match key {
        Some(key) => host.index_row(arrival, key),
        None => Ok(()),
    };
    indexed?;
    let scheduled = admission.frozen.count;
    let total = host.pairs().checked_add(scheduled).ok_or(capacity)?;
    host.record_admission(arrival.target, admission.update, total);
    let limit = admission.update.opposite_limit;
    if scheduled != 0 {
        host.enqueue_pairs(JoinWork {
            arrival,
            opposite_limit: limit,
            key: rigid,
            frozen: admission.frozen,
        })?;
    }
    Ok(Arrival {
        opposite_limit: limit,
        scheduled_pairs: scheduled,
    })
}

/// Submit the next frozen pair, retaining the same cursor for any successors.
pub fn service_pair<Key: Copy, Row, Error: Copy, Host>(
    host: &mut Host,
    mut work: JoinWork<Key>,
    invalid: Error,
) -> Result<Joined, Error>
where
    Host: ArrivalSink<Key, Error> + PairSink<Key, Row, Error>,
{
    let arrival = work.arrival;
    let (same, open) = match work.key {
        Some(key) => host.opposite_buckets(arrival, key),
        None => (&[][..], &[][..]),
    };
    let Next::Row { index, cursor } = step(work.frozen.cursor, same, open) else {
        return Err(invalid);
    };
    if index >= work.opposite_limit {
        return Err(invalid);
    }
    let incoming = RowId {
        node: arrival.source,
        index: arrival.row,
    };
    let previous = RowId {
        node: arrival.opposite,
        index,
    };
    let (left, right) = if arrival.left {
        (incoming, previous)
    } else {
        (previous, incoming)
    };
    let lhs = host.read_row(left).ok_or(invalid)?;
    let rhs = host.read_row(right).ok_or(invalid)?;
    let count = work.frozen.count.checked_sub(1).ok_or(invalid)?;
    if is_empty(cursor) != (count == 0) {
        return Err(invalid);
    }
    let outstanding = host.pairs().checked_sub(1).ok_or(invalid)?;
    host.record_pairs(outstanding);
    host.submit_match(arrival.target, lhs, rhs)?;
    if count != 0 {
        work.frozen = Frozen { cursor, count };
        host.enqueue_pairs(work)?;
    }
    Ok(Joined {
        target: arrival.target,
        left,
        right,
    })
}

pub fn is_empty(cursor: Cursor) -> bool {
    match cursor {
        Cursor::All(rows) => rows.next == rows.end,
        Cursor::Matching { same, open } => same.next == same.end && open.next == open.end,
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Next {
    Invalid,
    Finished,
    Row { index: usize, cursor: Cursor },
}

fn head(rows: &[usize], range: Interval) -> Option<usize> {
    if range.next < range.end {
        Some(rows[range.next])
    } else {
        None
    }
}

/// Take the smallest remaining index without consulting any appended
/// suffix. Each bucket stores strictly increasing, mutually distinct indices.
pub fn step(cursor: Cursor, same_rows: &[usize], open_rows: &[usize]) -> Next {
    match cursor {
        Cursor::All(rows) => {
            if rows.next > rows.end {
                return Next::Invalid;
            }
            if rows.next == rows.end {
                return Next::Finished;
            }
            Next::Row {
                index: rows.next,
                cursor: Cursor::All(Interval {
                    next: rows.next + 1,
                    end: rows.end,
                }),
            }
        }
        Cursor::Matching { mut same, mut open } => {
            if same.next > same.end
                || same.end > same_rows.len()
                || open.next > open.end
                || open.end > open_rows.len()
            {
                return Next::Invalid;
            }
            let a = head(same_rows, same);
            let b = head(open_rows, open);
            let index = match (a, b) {
                (Some(a), Some(b)) if a == b => return Next::Invalid,
                (Some(a), Some(b)) if a < b => {
                    same.next += 1;
                    a
                }
                (_, Some(b)) => {
                    open.next += 1;
                    b
                }
                (Some(a), None) => {
                    same.next += 1;
                    a
                }
                (None, None) => return Next::Finished,
            };
            Next::Row {
                index,
                cursor: Cursor::Matching { same, open },
            }
        }
    }
}

/// The map is responsible for selecting the right bucket. The vector write
/// checks strict delivery order at that bucket's retained end.
pub fn append_index(bucket: &mut Vec<usize>, row: usize) -> bool {
    let length = bucket.len();
    if length == usize::MAX {
        return false;
    }
    if length > 0 && bucket[length - 1] >= row {
        return false;
    }
    bucket.push(row);
    true
}
