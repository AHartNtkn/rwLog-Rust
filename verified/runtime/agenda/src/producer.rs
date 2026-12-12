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

pub trait Service<Work, Effect, Error> {
    fn producer(work: &Work) -> Option<usize>;
    fn dispatch(&mut self, work: Work) -> Result<Effect, Error>;
    fn outstanding(&self, producer: usize) -> Option<usize>;
    fn set_outstanding(&mut self, producer: usize, remaining: usize);
    fn check_close(&mut self, producer: usize) -> Result<(), Error>;
}

/// A dispatched producer keeps its charge until its handler has installed
/// all successors. The closure check sees the retired charge.
pub fn service<Host: Service<Work, Effect, Error>, Work, Effect, Error>(
    host: &mut Host,
    work: Work,
    invalid: Error,
) -> Result<Effect, Error> {
    let owner = Host::producer(&work);
    let effect = host.dispatch(work)?;
    if let Some(owner) = owner {
        let Some(mut remaining) = host.outstanding(owner) else {
            return Err(invalid);
        };
        if let Err(_) = retire(&mut remaining) {
            return Err(invalid);
        }
        host.set_outstanding(owner, remaining);
        host.check_close(owner)?;
    }
    Ok(effect)
}
