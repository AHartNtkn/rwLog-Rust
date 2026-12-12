//! Account for work that can add rows before a table is allowed to close.

use crate::candidates::JoinWork;
use crate::completion::{check_table, note_row_work, ComponentProbe, TableClosure};
use crate::delivery::DeliveryWork;
use crate::publication::{PublishPhase, RowPublication};
use crate::queue::{schedule, Fifo, Ticketed};
use crate::reduction::ReductionJob;
use crate::registry::{self, ActivateWork, DemandMap, TableEntry};
use crate::Outstanding;

/// Tickets share one scheduler and carry the state needed for the next dispatch.
pub enum Work<Job, Publish, Reduce, Key> {
    Activate {
        node: usize,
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
}

impl<Job, Publish, Reduce, Key> Work<Job, Publish, Reduce, Key> {
    pub fn owner(&self) -> Option<usize> {
        match self {
            Self::Activate { node }
            | Self::Kernel { node, .. }
            | Self::Publish { node, .. }
            | Self::Reduce { node, .. } => Some(*node),
            Self::Join(join) => Some(join.arrival.target),
            Self::Wake { .. }
            | Self::Consume { .. }
            | Self::CloseReaders { .. }
            | Self::Closure => None,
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

/// Install the root and queue its initial activation.
pub fn start_query<Key, Table, Index, Job, Publish, Reduce, JoinKey, Queue>(
    key: Key,
    tables: &mut Vec<Table>,
    ids: &mut Index,
    outstanding: &mut Outstanding,
    pending: &mut Queue,
    ticket: &mut u64,
) -> (Option<usize>, Result<(), ProducerError>)
where
    Key: Copy,
    Table: TableEntry<Key>,
    Index: DemandMap<Key>,
    Queue: Fifo<Ticketed<Work<Job, Publish, Reduce, JoinKey>>>,
{
    let Some(root) = registry::demand_active(
        key,
        tables,
        ids,
        &mut outstanding.activations,
        pending,
        ticket,
    ) else {
        return (None, Err(ProducerError::Capacity));
    };
    (Some(root), Ok(()))
}

fn start_owned<Work, Queue: Fifo<Ticketed<Work>>>(
    work: Work,
    owner: Option<&mut Producer>,
    outstanding: &mut usize,
    storage: &mut Queue,
    probe: &mut Option<ComponentProbe>,
    ticket: &mut u64,
) -> Result<(), ProducerError> {
    let Some(count) = outstanding.checked_add(1) else {
        return Err(ProducerError::Capacity);
    };
    let Some(owner) = owner else {
        return Err(ProducerError::Invalid);
    };
    admit(storage, probe, ticket, work, Some(owner))?;
    *outstanding = count;
    Ok(())
}

/// Admit one answer job at its initial state and charge its kernel work.
pub fn start_kernel<Job, Publish, Reduce, Key, Queue>(
    node: usize,
    job: Job,
    enforce_key: bool,
    owner: Option<&mut Producer>,
    outstanding: &mut Outstanding,
    storage: &mut Queue,
    probe: &mut Option<ComponentProbe>,
    ticket: &mut u64,
) -> Result<(), ProducerError>
where
    Queue: Fifo<Ticketed<Work<Job, Publish, Reduce, Key>>>,
{
    let work = Work::Kernel {
        node,
        id: *ticket,
        state: job,
        enforce_key,
    };
    start_owned(
        work,
        owner,
        &mut outstanding.kernels,
        storage,
        probe,
        ticket,
    )
}

/// Start publication at the first key cell. Charge the publication only
/// after its first ticket has entered the shared agenda.
pub fn start_publication<Job, Row, Reduce, Key, Queue>(
    node: usize,
    row: Row,
    owner: Option<&mut Producer>,
    outstanding: &mut Outstanding,
    storage: &mut Queue,
    probe: &mut Option<ComponentProbe>,
    ticket: &mut u64,
) -> Result<(), ProducerError>
where
    Queue: Fifo<Ticketed<Work<Job, RowPublication<Row>, Reduce, Key>>>,
{
    let state = RowPublication {
        id: *ticket,
        row,
        path: 0,
        phase: PublishPhase::Width,
    };
    start_owned(
        Work::Publish { node, state },
        owner,
        &mut outstanding.publications,
        storage,
        probe,
        ticket,
    )
}

/// Admit the first constraint-reduction ticket for a row.
pub fn start_reduction<Job, Publish, State, Key, Queue>(
    node: usize,
    state: State,
    owner: Option<&mut Producer>,
    outstanding: &mut Outstanding,
    storage: &mut Queue,
    probe: &mut Option<ComponentProbe>,
    ticket: &mut u64,
) -> Result<(), ProducerError>
where
    Queue: Fifo<Ticketed<Work<Job, Publish, ReductionJob<State>, Key>>>,
{
    start_owned(
        Work::Reduce {
            node,
            state: ReductionJob { id: *ticket, state },
        },
        owner,
        &mut outstanding.reductions,
        storage,
        probe,
        ticket,
    )
}

/// A handler keeps the running item charged while it queues successors.
pub fn retire(outstanding: &mut usize) -> Result<(), ProducerError> {
    let Some(remaining) = outstanding.checked_sub(1) else {
        return Err(ProducerError::Invalid);
    };
    *outstanding = remaining;
    Ok(())
}

pub trait Service<Job, Publish, Reduce, Key, Effect, Error> {
    fn activate(&mut self, node: usize) -> Result<Effect, Error>;
    fn kernel(
        &mut self,
        node: usize,
        id: u64,
        state: Job,
        enforce_key: bool,
    ) -> Result<Effect, Error>;
    fn publish(&mut self, node: usize, state: Publish) -> Result<Effect, Error>;
    fn reduce(&mut self, node: usize, state: Reduce) -> Result<Effect, Error>;
    fn join(&mut self, work: JoinWork<Key>) -> Result<Effect, Error>;
    fn wake(&mut self, source: usize, next: usize, limit: usize) -> Result<Effect, Error>;
    fn consume(&mut self, source: usize, reader: usize) -> Result<Effect, Error>;
    fn close_readers(&mut self, source: usize, next: usize, limit: usize) -> Result<Effect, Error>;
    fn service_closure(&mut self) -> Result<Effect, Error>;
    fn producer_mut(&mut self, producer: usize) -> Option<&mut Producer>;
}

fn dispatch<Job, Publish, Reduce, Key, Host, Effect, Error>(
    host: &mut Host,
    work: Work<Job, Publish, Reduce, Key>,
) -> Result<Effect, Error>
where
    Host: Service<Job, Publish, Reduce, Key, Effect, Error>,
{
    match work {
        Work::Activate { node } => host.activate(node),
        Work::Kernel {
            node,
            id,
            state,
            enforce_key,
        } => host.kernel(node, id, state, enforce_key),
        Work::Publish { node, state } => host.publish(node, state),
        Work::Reduce { node, state } => host.reduce(node, state),
        Work::Join(work) => host.join(work),
        Work::Wake {
            source,
            next,
            limit,
        } => host.wake(source, next, limit),
        Work::Consume { source, reader } => host.consume(source, reader),
        Work::CloseReaders {
            source,
            next,
            limit,
        } => host.close_readers(source, next, limit),
        Work::Closure => host.service_closure(),
    }
}

/// A dispatched producer keeps its charge until its handler has installed
/// all successors. The closure check sees the retired charge.
pub fn service<Job, Publish, Reduce, Key, Host, Effect, Error>(
    host: &mut Host,
    work: Work<Job, Publish, Reduce, Key>,
    invalid: Error,
) -> Result<Effect, Error>
where
    Host: Service<Job, Publish, Reduce, Key, Effect, Error> + TableClosure<Error>,
{
    let owner = work.owner();
    let effect = dispatch(host, work)?;
    if let Some(owner) = owner {
        let Some(cell) = host.producer_mut(owner) else {
            return Err(invalid);
        };
        if let Err(_) = retire(&mut cell.outstanding) {
            return Err(invalid);
        }
        check_table(host, owner)?;
    }
    Ok(effect)
}
