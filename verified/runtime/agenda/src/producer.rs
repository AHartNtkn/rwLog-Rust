//! Account for work that can add rows before a table is allowed to close.

use crate::candidates::JoinWork;
use crate::completion::{check_table, note_row_work, ComponentProbe, TableClosure};
use crate::delivery::{Consumer, DeliveryError, DeliveryWork};
use crate::publication::{PublishPhase, RowPublication};
use crate::queue::{schedule, Fifo, Ticketed};
use crate::reduction::ReductionJob;
use crate::registry::{self, ActivateWork, DemandMap, Registration, TableEntry, TableReaders};
use crate::Outstanding;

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

/// Replace the local probe inputs after admitting its continuation.
/// A failed admission preserves the original inputs.
pub fn resume_activation<Inputs, Job, Publish, Reduce, Key, Queue>(
    node: usize,
    instruction: usize,
    inputs: &mut Inputs,
    independent: Inputs,
    owner: &mut Producer,
    storage: &mut Queue,
    probe: &mut Option<ComponentProbe>,
    first_unused: &mut u64,
) -> Result<(), ProducerError>
where
    Queue: Fifo<Ticketed<Work<Job, Publish, Reduce, Key>>>,
{
    admit(
        storage,
        probe,
        first_unused,
        Work::ResumeActivation { node, instruction },
        Some(owner),
    )?;
    *inputs = independent;
    Ok(())
}

/// Install the root and its activation, then append the optional layer build.
/// A failed build leaves the installed root and its activation intact.
pub fn start_query<Key, Table, Index, Job, Publish, Reduce, JoinKey, Queue>(
    key: Key,
    build: bool,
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
    if build {
        let Some(next) = schedule(pending, *ticket, Work::BuildCompletion) else {
            return (Some(root), Err(ProducerError::Capacity));
        };
        *ticket = next;
    }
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

/// A subscription to a closed source must still check its new consumer.
pub fn notify_closed_source<Job, Publish, Reduce, Key, Queue>(
    source_closed: bool,
    target: usize,
    storage: &mut Queue,
    probe: &mut Option<ComponentProbe>,
    first_unused: &mut u64,
) -> Result<(), ProducerError>
where
    Queue: Fifo<Ticketed<Work<Job, Publish, Reduce, Key>>>,
{
    if source_closed {
        admit(
            storage,
            probe,
            first_unused,
            Work::CheckClose { node: target },
            None,
        )
    } else {
        Ok(())
    }
}

/// Register a probe and notify it immediately if its keyed source is closed.
pub fn subscribe_probe<Job, Publish, Reduce, Key, Demand, Table, Index, Queue>(
    demand: Demand,
    target: usize,
    tables: &mut Vec<Table>,
    ids: &mut Index,
    outstanding: &mut Outstanding,
    pending: &mut Queue,
    probe: &mut Option<ComponentProbe>,
    ticket: &mut u64,
) -> Result<Registration, DeliveryError>
where
    Demand: Copy,
    Table: TableEntry<Demand> + TableReaders,
    Index: DemandMap<Demand>,
    Queue: Fifo<Ticketed<Work<Job, Publish, Reduce, Key>>>,
{
    let registration = registry::subscribe(
        demand,
        Consumer::Probe { target },
        tables,
        ids,
        outstanding,
        pending,
        ticket,
    )?;
    let closed = tables[registration.source].closed();
    match notify_closed_source(closed, target, pending, probe, ticket) {
        Ok(()) => Ok(registration),
        Err(ProducerError::Invalid) => Err(DeliveryError::Invalid),
        Err(ProducerError::Capacity) => Err(DeliveryError::Capacity),
    }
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
    fn activate(&mut self, node: usize, instruction: Option<usize>) -> Result<Effect, Error>;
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
    fn build_completion(&mut self) -> Result<Effect, Error>;
    fn copy_completion(&mut self, node: usize) -> Result<Effect, Error>;
    fn producer_mut(&mut self, producer: usize) -> Option<&mut Producer>;
}

fn dispatch<Job, Publish, Reduce, Key, Host, Effect, Error>(
    host: &mut Host,
    work: Work<Job, Publish, Reduce, Key>,
    notified_close: Effect,
) -> Result<Effect, Error>
where
    Host: Service<Job, Publish, Reduce, Key, Effect, Error> + TableClosure<Error>,
{
    match work {
        Work::Activate { node } => host.activate(node, None),
        Work::ResumeActivation { node, instruction } => host.activate(node, Some(instruction)),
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
        Work::CheckClose { node } => {
            check_table(host, node)?;
            Ok(notified_close)
        }
        Work::BuildCompletion => host.build_completion(),
        Work::CopyCompletion { node } => host.copy_completion(node),
    }
}

/// A dispatched producer keeps its charge until its handler has installed
/// all successors. The closure check sees the retired charge.
pub fn service<Job, Publish, Reduce, Key, Host, Effect, Error>(
    host: &mut Host,
    work: Work<Job, Publish, Reduce, Key>,
    invalid: Error,
    notified_close: Effect,
) -> Result<Effect, Error>
where
    Host: Service<Job, Publish, Reduce, Key, Effect, Error> + TableClosure<Error>,
{
    let owner = work.owner();
    let effect = dispatch(host, work, notified_close)?;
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
