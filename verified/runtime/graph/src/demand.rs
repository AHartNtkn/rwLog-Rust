//! Compact normalized conjunctions of exact ground slot equalities.

use rwlog_term::TermId;
use std::hash::{Hash, Hasher};

type Binding = (usize, TermId);

/// A small demand interface. Kept in increasing slot order, with no repeated
/// coordinates. The arena supplies canonical ground term handles.
#[derive(Clone, Copy, Debug, Default, Eq)]
pub struct GroundKey {
    first: Option<Binding>,
    second: Option<Binding>,
}

fn same_binding(left: Option<Binding>, right: Option<Binding>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some((left_slot, left_term)), Some((right_slot, right_term))) => {
            left_slot == right_slot && left_term == right_term
        }
        _ => false,
    }
}

impl PartialEq for GroundKey {
    fn eq(&self, other: &Self) -> bool {
        same_binding(self.first, other.first) && same_binding(self.second, other.second)
    }
}

impl Hash for GroundKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.first.hash(state);
        self.second.hash(state);
    }
}

impl GroundKey {
    pub(crate) const EMPTY: Self = Self {
        first: None,
        second: None,
    };

    pub fn is_empty(self) -> bool {
        self.first.is_none()
    }

    pub fn cells(self) -> (Option<Binding>, Option<Binding>) {
        (self.first, self.second)
    }

    pub fn bindings(self) -> impl Iterator<Item = Binding> {
        let (first, second) = self.cells();
        [first, second].into_iter().flatten()
    }

    fn get(self, slot: usize) -> Option<TermId> {
        if let Some((index, term)) = self.first {
            if slot == index {
                return Some(term);
            }
        }
        if let Some((index, term)) = self.second {
            if slot == index {
                return Some(term);
            }
        }
        None
    }

    pub(crate) fn one(slot: usize, term: TermId) -> Self {
        Self {
            first: Some((slot, term)),
            second: None,
        }
    }

    fn compact(first: Option<Binding>, second: Option<Binding>) -> Self {
        match first {
            Some(_) => Self { first, second },
            None => Self {
                first: second,
                second: None,
            },
        }
    }

    fn add(self, fact: Option<Binding>) -> Option<Self> {
        let Some((slot, term)) = fact else {
            return Some(self);
        };
        if let Some(current) = self.get(slot) {
            return if current == term { Some(self) } else { None };
        }
        match (self.first, self.second) {
            (None, _) => Some(Self::one(slot, term)),
            (Some((previous, _)), None) if slot < previous => Some(Self {
                first: fact,
                second: self.first,
            }),
            (_, None) => Some(Self {
                first: self.first,
                second: fact,
            }),
            _ => Some(self),
        }
    }

    fn shared_at(self, cell: Option<Binding>) -> Option<Binding> {
        let Some((slot, term)) = cell else {
            return None;
        };
        match self.get(slot) {
            Some(existing) if existing == term => cell,
            _ => None,
        }
    }

    fn shifted(cell: Option<Binding>, count: usize) -> Option<Option<Binding>> {
        let Some((slot, term)) = cell else {
            return Some(None);
        };
        let Some(outer) = slot.checked_add(count) else {
            return None;
        };
        Some(Some((outer, term)))
    }

    fn unshifted(cell: Option<Binding>, count: usize) -> Option<Binding> {
        let Some((slot, term)) = cell else {
            return None;
        };
        let Some(outer) = slot.checked_sub(count) else {
            return None;
        };
        Some((outer, term))
    }

    fn at_port(self, slot: usize, port: usize) -> Option<Binding> {
        let Some(term) = self.get(slot) else {
            return None;
        };
        Some((port, term))
    }
}

/// Preserve every binding already in the key. Proved additional
/// restrictions may fill empty cells; a provable clash makes it empty.
pub fn narrow(key: GroundKey, facts: GroundKey) -> Option<GroundKey> {
    let Some(first) = key.add(facts.first) else {
        return None;
    };
    first.add(facts.second)
}

pub(crate) fn common(key: GroundKey, other: GroundKey) -> GroundKey {
    GroundKey::compact(other.shared_at(key.first), other.shared_at(key.second))
}

/// Pull retained external coordinates into an existential child.
pub fn into_hidden_body(key: GroundKey, count: usize) -> Option<GroundKey> {
    let Some(first) = GroundKey::shifted(key.first, count) else {
        return None;
    };
    let Some(second) = GroundKey::shifted(key.second, count) else {
        return None;
    };
    Some(GroundKey { first, second })
}

/// Export compulsory facts from the retained part of a hidden child.
pub(crate) fn out_of_hidden_body(key: GroundKey, count: usize) -> GroundKey {
    GroundKey::compact(
        GroundKey::unshifted(key.first, count),
        GroundKey::unshifted(key.second, count),
    )
}

/// Map caller restrictions to the two formal result ports.
pub fn into_call(key: GroundKey, left: usize, right: usize) -> GroundKey {
    GroundKey::compact(key.at_port(left, 0), key.at_port(right, 1))
}

pub(crate) fn out_of_call(key: GroundKey, left: usize, right: usize) -> Option<GroundKey> {
    let first = key.at_port(0, left);
    let incoming = GroundKey {
        first,
        second: None,
    };
    incoming.add(key.at_port(1, right))
}
/// Upper bound on a node's free slots. Unknown keeps every optional fact;
/// small closed interfaces can safely ignore facts belonging to another side.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Slots {
    Known { slots: [usize; 3], count: usize },
    Unknown,
}

impl Slots {
    pub(crate) const EMPTY: Self = Self::Known {
        slots: [0; 3],
        count: 0,
    };

    pub(crate) fn one(slot: usize) -> Self {
        Self::Known {
            slots: [slot, 0, 0],
            count: 1,
        }
    }

    pub(crate) fn is_ground(self) -> bool {
        matches!(self, Self::Known { count: 0, .. })
    }

    pub(crate) fn union(self, other: Self) -> Self {
        let Self::Known {
            mut slots,
            mut count,
        } = self
        else {
            return Self::Unknown;
        };
        let Self::Known {
            slots: added,
            count: used,
        } = other
        else {
            return Self::Unknown;
        };
        let mut index = 0;
        while index < used {
            let slot = added[index];
            if !contains_slot(&slots, count, slot) {
                if count == slots.len() {
                    return Self::Unknown;
                }
                slots[count] = slot;
                count += 1;
            }
            index += 1;
        }
        Self::Known { slots, count }
    }

    pub(crate) fn out_of_hidden_body(self, hidden: usize) -> Self {
        let Self::Known { slots, count } = self else {
            return Self::Unknown;
        };
        let mut kept = [0; 3];
        let mut retained = 0;
        for &slot in &slots[..count] {
            if let Some(exposed) = slot.checked_sub(hidden) {
                kept[retained] = exposed;
                retained += 1;
            }
        }
        Self::Known {
            slots: kept,
            count: retained,
        }
    }

    pub(crate) fn filter_facts(self, key: GroundKey) -> GroundKey {
        GroundKey::compact(keep_fact(self, key.first), keep_fact(self, key.second))
    }
}

fn contains_slot(slots: &[usize; 3], count: usize, slot: usize) -> bool {
    let mut index = 0;
    while index < count {
        if slots[index] == slot {
            return true;
        }
        index += 1;
    }
    false
}

fn keep_fact(slots: Slots, cell: Option<Binding>) -> Option<Binding> {
    match cell {
        Some((slot, _)) => match slots {
            Slots::Known { slots, count } => {
                if count > 3 || contains_slot(&slots, count, slot) {
                    cell
                } else {
                    None
                }
            }
            Slots::Unknown => cell,
        },
        None => None,
    }
}
