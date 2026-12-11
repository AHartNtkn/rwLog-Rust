//! Bounded replay of exact facts from separately addressed producer streams.

pub type FactId = usize;
pub type ProducerId = usize;
pub type ReaderId = usize;

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Entry {
    pub id: FactId,
    pub payload: u32,
}

#[derive(Clone, Copy)]
pub enum Restriction {
    Any,
    Equals(u32),
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum StreamError {
    InvalidProducer,
    InvalidReader,
    InvalidCursor,
    InvalidFactId,
    CapacityLimit,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Work {
    pub stream_lookups: usize,
    pub reader_lookups: usize,
    pub cursor_lookups: usize,
    pub retained_probes: usize,
    pub live_probes: usize,
    pub id_checks: usize,
    pub returned: usize,
}

pub struct Batch {
    pub entries: Vec<Entry>,
    pub next_cursor: usize,
    pub work: Work,
}

pub enum Prefix {
    /// The reader reached the producer's current frontier.
    CompletePrefix(Batch),
    /// The probe budget ended before the producer's current frontier.
    More(Batch),
}

struct Stream {
    retained: Vec<FactId>,
    live: Vec<Entry>,
}

struct Reader {
    restriction: Restriction,
    cursors: Vec<usize>,
    seen: Vec<bool>,
}

pub struct Store {
    catalog: Vec<u32>,
    streams: Vec<Stream>,
    readers: Vec<Reader>,
    stream_capacity: usize,
    reader_capacity: usize,
}

// All stored elements use fewer than sixteen machine words. Keep every
// vector below isize::MAX bytes even at the largest configured capacity.
const WORD_BYTES: usize = usize::BITS as usize / 8;
pub(crate) const MAX_SLOTS: usize = isize::MAX as usize / (16 * WORD_BYTES);

impl Store {
    /// Establish an immutable ID-to-payload catalog. A catalog slot is the
    /// fact identity. Stream capacity counts all retained and live positions.
    pub fn new(
        catalog: Vec<u32>,
        producers: usize,
        stream_capacity: usize,
        reader_capacity: usize,
    ) -> Result<Self, StreamError> {
        if catalog.len() > MAX_SLOTS
            || producers > MAX_SLOTS
            || stream_capacity > MAX_SLOTS
            || reader_capacity > MAX_SLOTS
        {
            return Err(StreamError::CapacityLimit);
        }
        let mut streams = Vec::new();
        while streams.len() < producers {
            streams.push(Stream {
                retained: Vec::new(),
                live: Vec::new(),
            });
        }
        Ok(Self {
            catalog,
            streams,
            readers: Vec::new(),
            stream_capacity,
            reader_capacity,
        })
    }

    /// A late reader starts at zero on every producer. The restriction and
    /// seen IDs belong to this subscriber's consumption obligation.
    pub fn subscribe(&mut self, restriction: Restriction) -> Result<ReaderId, StreamError> {
        let id = self.readers.len();
        if id >= self.reader_capacity {
            return Err(StreamError::CapacityLimit);
        }
        let mut cursors = Vec::new();
        while cursors.len() < self.streams.len() {
            cursors.push(0);
        }
        let mut seen = Vec::new();
        while seen.len() < self.catalog.len() {
            seen.push(false);
        }
        self.readers.push(Reader {
            restriction,
            cursors,
            seen,
        });
        Ok(id)
    }

    /// Keep each producer's support, including repeated publication of an ID.
    pub fn publish(&mut self, producer: ProducerId, id: FactId) -> Result<(), StreamError> {
        if producer >= self.streams.len() {
            return Err(StreamError::InvalidProducer);
        }
        if id >= self.catalog.len() {
            return Err(StreamError::InvalidFactId);
        }
        let stream = &mut self.streams[producer];
        if stream.retained.len() + stream.live.len() >= self.stream_capacity {
            return Err(StreamError::CapacityLimit);
        }
        stream.live.push(Entry {
            id,
            payload: self.catalog[id],
        });
        Ok(())
    }

    /// Replace up to `count` live entries with their stable IDs. Absolute
    /// cursor positions are unchanged, even for readers still at zero.
    pub fn reclaim(&mut self, producer: ProducerId, count: usize) -> Result<(), StreamError> {
        if producer >= self.streams.len() {
            return Err(StreamError::InvalidProducer);
        }
        let stream = &mut self.streams[producer];
        reclaim_prefix(stream, count);
        Ok(())
    }

    /// The absolute frontier includes retained and live positions.
    pub(crate) fn snapshot_len(&self, producer: ProducerId) -> Option<usize> {
        if producer >= self.streams.len() {
            return None;
        }
        let stream = &self.streams[producer];
        Some(stream.retained.len() + stream.live.len())
    }

    /// Reconstruct one exact publication without changing reader state.
    pub(crate) fn snapshot_entry(&self, producer: ProducerId, pos: usize) -> Option<Entry> {
        if producer >= self.streams.len() {
            return None;
        }
        let stream = &self.streams[producer];
        let retained = stream.retained.len();
        if pos < retained {
            let id = stream.retained[pos];
            return Some(Entry {
                id,
                payload: self.catalog[id],
            });
        }
        let offset = pos - retained;
        if offset < stream.live.len() {
            Some(stream.live[offset])
        } else {
            None
        }
    }

    /// Probe only this producer at the subscriber's recorded cursor. A
    /// stale or out-of-range checkpoint leaves the subscriber untouched.
    pub fn read(
        &mut self,
        reader: ReaderId,
        producer: ProducerId,
        cursor: usize,
        budget: usize,
    ) -> Result<Prefix, StreamError> {
        if producer >= self.streams.len() {
            return Err(StreamError::InvalidProducer);
        }
        if reader >= self.readers.len() {
            return Err(StreamError::InvalidReader);
        }
        read_prefix(
            &self.catalog,
            &self.streams[producer],
            &mut self.readers[reader],
            producer,
            cursor,
            budget,
        )
    }
}

fn reclaim_prefix(stream: &mut Stream, count: usize) {
    let moved = if count < stream.live.len() {
        count
    } else {
        stream.live.len()
    };
    if moved == 0 {
        return;
    }
    let mut index = 0;
    while index < moved {
        stream.retained.push(stream.live[index].id);
        index += 1;
    }
    let mut live = Vec::new();
    while index < stream.live.len() {
        live.push(stream.live[index]);
        index += 1;
    }
    stream.live = live;
}

fn accepts(restriction: Restriction, payload: u32) -> bool {
    match restriction {
        Restriction::Any => true,
        Restriction::Equals(wanted) => payload == wanted,
    }
}

fn read_prefix(
    catalog: &[u32],
    stream: &Stream,
    reader: &mut Reader,
    producer: ProducerId,
    cursor: usize,
    budget: usize,
) -> Result<Prefix, StreamError> {
    let retained = stream.retained.len();
    let frontier = retained + stream.live.len();
    if cursor > frontier || cursor != reader.cursors[producer] {
        return Err(StreamError::InvalidCursor);
    }
    let available = frontier - cursor;
    let count = if budget < available {
        budget
    } else {
        available
    };
    let end = cursor + count;
    let mut next = cursor;
    let mut entries = Vec::new();
    let mut retained_probes = 0;
    let mut live_probes = 0;
    let mut id_checks = 0;
    while next < end {
        let entry = if next < retained {
            let id = stream.retained[next];
            retained_probes += 1;
            Entry {
                id,
                payload: catalog[id],
            }
        } else {
            live_probes += 1;
            stream.live[next - retained]
        };
        if accepts(reader.restriction, entry.payload) {
            id_checks += 1;
            if !reader.seen[entry.id] {
                reader.seen[entry.id] = true;
                entries.push(entry);
            }
        }
        next += 1;
    }
    reader.cursors[producer] = end;
    let work = Work {
        stream_lookups: 1,
        reader_lookups: 1,
        cursor_lookups: 1,
        retained_probes,
        live_probes,
        id_checks,
        returned: entries.len(),
    };
    let batch = Batch {
        entries,
        next_cursor: end,
        work,
    };
    if end == frontier {
        Ok(Prefix::CompletePrefix(batch))
    } else {
        Ok(Prefix::More(batch))
    }
}

#[cfg(test)]
mod tests {
    use super::{Entry, Prefix, Restriction, Store, StreamError, Work, MAX_SLOTS};

    #[test]
    fn resumes_and_replays_reclaimed_entries_with_separate_reader_positions() {
        let mut store = Store::new(vec![10, 20, 30], 2, 8, 3).unwrap();
        for id in [0, 1, 0] {
            store.publish(0, id).unwrap();
        }
        for id in [1, 2] {
            store.publish(1, id).unwrap();
        }
        let paused = store.subscribe(Restriction::Any).unwrap();
        let restricted = store.subscribe(Restriction::Equals(20)).unwrap();
        let Prefix::More(first) = store.read(paused, 0, 0, 1).unwrap() else {
            panic!("two entries should remain");
        };
        assert_eq!(first.entries, [Entry { id: 0, payload: 10 }]);
        assert_eq!(first.next_cursor, 1);
        let Prefix::CompletePrefix(selective) = store.read(restricted, 1, 0, 2).unwrap() else {
            panic!("the restricted reader should reach its frontier");
        };
        assert_eq!(selective.entries, [Entry { id: 1, payload: 20 }]);
        assert_eq!(selective.work.id_checks, 1);

        store.reclaim(0, usize::MAX).unwrap();
        assert!(store.streams[0].live.is_empty());
        assert_eq!(store.streams[0].retained, [0, 1, 0]);
        store.publish(0, 2).unwrap();
        let Prefix::CompletePrefix(resumed) = store.read(paused, 0, first.next_cursor, 3).unwrap()
        else {
            panic!("both retained and live entries should be consumed");
        };
        assert_eq!(
            resumed.entries,
            [Entry { id: 1, payload: 20 }, Entry { id: 2, payload: 30 }]
        );
        assert_eq!(resumed.next_cursor, 4);
        assert_eq!(resumed.work.retained_probes, 2);
        assert_eq!(resumed.work.live_probes, 1);
        assert_eq!(resumed.work.id_checks, 3);
        assert_eq!(resumed.work.returned, 2);

        let Prefix::CompletePrefix(other) = store.read(paused, 1, 0, usize::MAX).unwrap() else {
            panic!("the other producer should reach its frontier");
        };
        assert!(other.entries.is_empty());
        assert_eq!(other.work.live_probes, 2);
        assert_eq!(other.work.id_checks, 2);

        let late = store.subscribe(Restriction::Any).unwrap();
        let Prefix::CompletePrefix(history) = store.read(late, 0, 0, usize::MAX).unwrap() else {
            panic!("late readers should reconstruct the entire prefix");
        };
        assert_eq!(
            history.entries,
            [
                Entry { id: 0, payload: 10 },
                Entry { id: 1, payload: 20 },
                Entry { id: 2, payload: 30 },
            ]
        );
        assert_eq!(history.work.retained_probes, 3);
        assert_eq!(history.work.live_probes, 1);
    }

    #[test]
    fn unrelated_prefix_does_not_change_replay_work() {
        for irrelevant in [0, 1, 4096] {
            let mut store = Store::new(vec![1, 0], 2, 4096, 1).unwrap();
            for _ in 0..irrelevant {
                store.publish(1, 1).unwrap();
            }
            store.reclaim(1, irrelevant / 2).unwrap();
            store.publish(0, 0).unwrap();
            let reader = store.subscribe(Restriction::Equals(1)).unwrap();
            let Prefix::CompletePrefix(batch) = store.read(reader, 0, 0, usize::MAX).unwrap()
            else {
                panic!("one selected entry should complete the prefix");
            };
            assert_eq!(batch.entries, [Entry { id: 0, payload: 1 }]);
            assert_eq!(
                batch.work,
                Work {
                    stream_lookups: 1,
                    reader_lookups: 1,
                    cursor_lookups: 1,
                    retained_probes: 0,
                    live_probes: 1,
                    id_checks: 1,
                    returned: 1,
                }
            );
        }
    }

    #[test]
    fn identical_payloads_with_distinct_ids_remain_distinct() {
        let mut store = Store::new(vec![5, 5], 2, 2, 1).unwrap();
        store.publish(0, 0).unwrap();
        store.publish(0, 1).unwrap();
        store.publish(1, 0).unwrap();
        let reader = store.subscribe(Restriction::Equals(5)).unwrap();
        let Prefix::CompletePrefix(first) = store.read(reader, 0, 0, 2).unwrap() else {
            panic!("both distinct facts should be delivered");
        };
        assert_eq!(
            first.entries,
            [Entry { id: 0, payload: 5 }, Entry { id: 1, payload: 5 }]
        );
        let Prefix::CompletePrefix(duplicate) = store.read(reader, 1, 0, 1).unwrap() else {
            panic!("the duplicate should complete this prefix");
        };
        assert!(duplicate.entries.is_empty());
    }

    #[test]
    fn distinguishes_invalid_requests_capacity_and_current_prefix_completion() {
        assert!(matches!(
            Store::new(vec![], MAX_SLOTS + 1, 0, 0),
            Err(StreamError::CapacityLimit)
        ));
        let mut store = Store::new(vec![17], 1, 1, 1).unwrap();
        assert_eq!(store.publish(1, 0), Err(StreamError::InvalidProducer));
        assert_eq!(store.publish(0, 1), Err(StreamError::InvalidFactId));
        let reader = store.subscribe(Restriction::Any).unwrap();
        assert_eq!(
            store.subscribe(Restriction::Any),
            Err(StreamError::CapacityLimit)
        );
        assert!(matches!(
            store.read(reader, 1, 0, 1),
            Err(StreamError::InvalidProducer)
        ));
        assert!(matches!(
            store.read(reader + 1, 0, 0, 1),
            Err(StreamError::InvalidReader)
        ));
        assert!(matches!(
            store.read(reader, 0, 0, 0),
            Ok(Prefix::CompletePrefix(_))
        ));

        store.publish(0, 0).unwrap();
        assert_eq!(store.publish(0, 0), Err(StreamError::CapacityLimit));
        assert!(matches!(
            store.read(reader, 0, 1, 1),
            Err(StreamError::InvalidCursor)
        ));
        assert!(matches!(
            store.read(reader, 0, usize::MAX, 1),
            Err(StreamError::InvalidCursor)
        ));
        assert!(matches!(store.read(reader, 0, 0, 0), Ok(Prefix::More(_))));
        let Prefix::CompletePrefix(batch) = store.read(reader, 0, 0, 1).unwrap() else {
            panic!("failed reads must not advance the cursor");
        };
        assert_eq!(batch.entries, [Entry { id: 0, payload: 17 }]);
        assert!(matches!(
            store.read(reader, 0, 0, 1),
            Err(StreamError::InvalidCursor)
        ));
    }
}
