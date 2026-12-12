//! Account for work that can add rows before a table is allowed to close.

use crate::candidates::JoinWork;
use crate::completion::{note_row_work, ComponentProbe};
use crate::delivery::DeliveryWork;
use crate::queue::{schedule, Fifo, Ticketed};
use crate::registry::ActivateWork;

/// Tickets share one scheduler and carry the state needed for the next dispatch.
pub enum Work<Job, Publish, Reduce, Key> {
    Activate {
        node: usize,
    },
    ResumeActivation {
        node: usize,
        instruction: usize,
    },
    Kernel {
        node: usize,
        id: u64,
        state: Job,
        enforce_key: bool,
    },
    Publish {
        node: usize,
        state: Publish,
    },
    Reduce {
        node: usize,
        state: Reduce,
    },
    Join(JoinWork<Key>),
    Wake {
        source: usize,
        next: usize,
        limit: usize,
    },
    Consume {
        source: usize,
        reader: usize,
    },
    CloseReaders {
        source: usize,
        next: usize,
        limit: usize,
    },
    Closure,
    CheckClose {
        node: usize,
    },
    BuildCompletion,
    CopyCompletion {
        node: usize,
    },
}

impl<Job, Publish, Reduce, Key> Work<Job, Publish, Reduce, Key> {
    pub fn owner(&self) -> Option<usize> {
        match self {
            Self::Activate { node }
            | Self::ResumeActivation { node, .. }
            | Self::Kernel { node, .. }
            | Self::Publish { node, .. }
            | Self::Reduce { node, .. }
            | Self::CopyCompletion { node } => Some(*node),
            Self::Join(join) => Some(join.arrival.target),
            Self::Wake { .. }
            | Self::Consume { .. }
            | Self::CloseReaders { .. }
            | Self::Closure
            | Self::CheckClose { .. }
            | Self::BuildCompletion => None,
        }
    }
}

impl<Job, Publish, Reduce, Key> ActivateWork for Work<Job, Publish, Reduce, Key> {
    fn activate(node: usize) -> Self {
        Self::Activate { node }
    }
}

impl<Job, Publish, Reduce, Key> DeliveryWork for Work<Job, Publish, Reduce, Key> {
    fn consume(source: usize, reader: usize) -> Self {
        Self::Consume { source, reader }
    }

    fn wake(source: usize, next: usize, limit: usize) -> Self {
        Self::Wake {
            source,
            next,
            limit,
        }
    }

    fn close_readers(source: usize, next: usize, limit: usize) -> Self {
        Self::CloseReaders {
            source,
            next,
            limit,
        }
    }
}

pub struct Producer {
    pub closed: bool,
    pub outstanding: usize,
    pub mark: u64,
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
    first_unused: &mut u64,
    work: Work,
    target: Option<&mut Producer>,
) -> Result<(), ProducerError> {
    let updated = match &target {
        Some(owner) => {
            if owner.closed {
                return Err(ProducerError::Invalid);
            }
            let Some(added) = owner.outstanding.checked_add(1) else {
                return Err(ProducerError::Capacity);
            };
            Some(added)
        }
        None => None,
    };
    let Some(next) = schedule(storage, *first_unused, work) else {
        return Err(ProducerError::Capacity);
    };
    *first_unused = next;
    if let (Some(owner), Some(added)) = (target, updated) {
        owner.outstanding = added;
        if let Some(active) = probe {
            note_row_work(active, owner.mark);
        }
    }
    Ok(())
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
    fn dispatch(&mut self, work: Work) -> Result<Effect, Error>;
    fn producer_mut(&mut self, producer: usize) -> Option<&mut Producer>;
    fn check_close(&mut self, producer: usize) -> Result<(), Error>;
}

/// A dispatched producer keeps its charge until its handler has installed
/// all successors. The closure check sees the retired charge.
pub fn service<Job, Publish, Reduce, Key, Host, Effect, Error>(
    host: &mut Host,
    work: Work<Job, Publish, Reduce, Key>,
    invalid: Error,
) -> Result<Effect, Error>
where
    Host: Service<Work<Job, Publish, Reduce, Key>, Effect, Error>,
{
    let owner = work.owner();
    let effect = host.dispatch(work)?;
    if let Some(owner) = owner {
        let Some(cell) = host.producer_mut(owner) else {
            return Err(invalid);
        };
        if let Err(_) = retire(&mut cell.outstanding) {
            return Err(invalid);
        }
        host.check_close(owner)?;
    }
    Ok(effect)
}
