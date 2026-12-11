//! Account for work that can add rows before a table is allowed to close.

use crate::completion::{note_row_work, ComponentProbe};
use crate::queue::{schedule, Fifo, Ticketed};

#[derive(Clone, Copy)]
pub struct Producer {
    pub table: usize,
    pub closed: bool,
    pub outstanding: usize,
    pub mark: u64,
}

pub struct Admission {
    pub first_unused: u64,
    pub updated: Option<(usize, usize)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProducerError {
    Invalid,
    Capacity,
}

/// Reserve a producer's work and its queue ticket together. A live completion
/// walk observes that work before the caller can use its result.
pub fn admit<Work, Queue: Fifo<Ticketed<Work>>>(
    storage: &mut Queue,
    probe: &mut Option<ComponentProbe>,
    first_unused: u64,
    work: Work,
    target: Option<Producer>,
) -> Result<Admission, ProducerError> {
    let updated = match target {
        Some(owner) => {
            if owner.closed {
                return Err(ProducerError::Invalid);
            }
            let Some(added) = owner.outstanding.checked_add(1) else {
                return Err(ProducerError::Capacity);
            };
            Some((owner.table, added))
        }
        None => None,
    };
    let Some(first_unused) = schedule(storage, first_unused, work) else {
        return Err(ProducerError::Capacity);
    };
    if let (Some(owner), Some(active)) = (target, probe) {
        note_row_work(active, owner.mark);
    }
    Ok(Admission {
        first_unused,
        updated,
    })
}

/// A handler keeps the running item charged while it queues successors.
pub fn retire(outstanding: &mut usize) -> Result<(), ProducerError> {
    let Some(remaining) = outstanding.checked_sub(1) else {
        return Err(ProducerError::Invalid);
    };
    *outstanding = remaining;
    Ok(())
}
