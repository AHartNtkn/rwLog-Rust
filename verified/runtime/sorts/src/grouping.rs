//! Indexed grouping of unary guards that share one hidden variable.

use std::collections::HashMap;

pub struct Group {
    pub slot: usize,
    pub columns: Vec<usize>,
}

pub enum GroupingError {
    Invalid,
    Capacity,
}

pub trait GroupIndex {
    fn find(&self, slot: usize) -> Option<usize>;
    fn reserve_index(&mut self) -> bool;
    fn reserve_group(groups: &mut Vec<Group>) -> bool;
    fn reserve_column(columns: &mut Vec<usize>) -> bool;
    fn insert(&mut self, slot: usize, group: usize);
}

impl GroupIndex for HashMap<usize, usize> {
    fn find(&self, slot: usize) -> Option<usize> {
        self.get(&slot).copied()
    }

    fn reserve_index(&mut self) -> bool {
        self.try_reserve(1).is_ok()
    }

    fn reserve_group(groups: &mut Vec<Group>) -> bool {
        groups.try_reserve(1).is_ok()
    }

    fn reserve_column(columns: &mut Vec<usize>) -> bool {
        columns.try_reserve(1).is_ok()
    }

    fn insert(&mut self, slot: usize, group: usize) {
        self.insert(slot, group);
    }
}

/// Record an occurrence once. On capacity failure the recorded groups
/// and the slot directory still denote the same guard occurrences.
pub fn record<I: GroupIndex>(
    groups: &mut Vec<Group>,
    by_slot: &mut I,
    slot: usize,
    column: usize,
) -> Result<(), GroupingError> {
    if let Some(group) = by_slot.find(slot) {
        if group >= groups.len() {
            return Err(GroupingError::Invalid);
        }
        let stored = &mut groups[group];
        if stored.slot != slot {
            return Err(GroupingError::Invalid);
        }
        if stored.columns.len() == usize::MAX || !I::reserve_column(&mut stored.columns) {
            return Err(GroupingError::Capacity);
        }
        stored.columns.push(column);
        return Ok(());
    }

    let group = groups.len();
    if group == usize::MAX || !I::reserve_group(groups) || !by_slot.reserve_index() {
        return Err(GroupingError::Capacity);
    }
    let mut columns = Vec::new();
    if !I::reserve_column(&mut columns) {
        return Err(GroupingError::Capacity);
    }
    columns.push(column);
    groups.push(Group { slot, columns });
    by_slot.insert(slot, group);
    Ok(())
}
