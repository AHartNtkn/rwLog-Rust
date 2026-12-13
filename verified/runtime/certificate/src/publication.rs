//! Append-only public slots, with one segment for each nonempty publication.

/// Stable handle into the public gate's family store.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FamilyId(pub usize);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Slot {
    Reference(usize),
    Family(FamilyId),
}

#[derive(Clone, Copy)]
struct Segment {
    first: u128,
    end: u128,
    origin: Slot,
}

pub struct Ledger {
    segments: Vec<Segment>,
    length: u128,
}

impl Ledger {
    pub fn new() -> Self {
        Self {
            segments: Vec::new(),
            length: 0,
        }
    }

    pub fn len(&self) -> u128 {
        self.length
    }

    pub fn read(&self, index: u128) -> Option<Slot> {
        if index >= self.length {
            return None;
        }
        let mut first = 0;
        let mut end = self.segments.len();
        while first < end {
            let middle = first + (end - first) / 2;
            let segment = self.segments[middle];
            if index < segment.first {
                end = middle;
            } else if index >= segment.end {
                first = middle + 1;
            } else {
                return Some(match segment.origin {
                    Slot::Reference(row) => {
                        let offset = (index - segment.first) as usize;
                        Slot::Reference(row + offset)
                    }
                    Slot::Family(id) => Slot::Family(id),
                });
            }
        }
        None
    }

    fn append(&mut self, origin: Slot, size: u128) -> Option<()> {
        let Some(end) = self.length.checked_add(size) else {
            return None;
        };
        self.segments.push(Segment {
            first: self.length,
            end,
            origin,
        });
        self.length = end;
        Some(())
    }

    /// Record the half-open range of reference row identifiers in order.
    pub fn record_reference(&mut self, first: usize, end: usize) -> Option<()> {
        if end < first {
            return None;
        }
        if end == first {
            return Some(());
        }
        self.append(Slot::Reference(first), (end - first) as u128)
    }

    /// Record one compact family without expanding it into its ground pairs.
    pub fn record_family(&mut self, id: FamilyId) -> Option<()> {
        self.append(Slot::Family(id), 1)
    }
}
