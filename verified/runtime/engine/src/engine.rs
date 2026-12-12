//! The single agenda and shared demand tables for compiled rwLog plans.

use crate::join_index::{head_key, HeadIndex, IndexError};
use crate::row_constraints::RowReduction;
use crate::validation::{GroundStates, PreparedSorts};
use rwlog_agenda::advance::{query_status, QueryState};
use rwlog_agenda::candidates::{
    admit_delivery, service_pair, ArrivalSink, JoinArrival, JoinWork, PairSink, RowId,
};
use rwlog_agenda::completion::{
    begin_component, can_close, component_dependencies, quiet_inputs, registered_progress,
    resolve_probe, service_component, ComponentError, ComponentGraph, ComponentProbe, Input,
    InputProgress, LocalProbe, ProbeResult, ReaderFrontier, ReaderFrontiers, RootPhase,
};
use rwlog_agenda::component_request::WaitingRoots;
use rwlog_agenda::delivery::{
    close_notice, consume_active, consume_payload, seal_active, service_wake, Arrival, Consumer,
    Delivered, DeliveryError, Publication as Published, Reader, RegisteredRead, RelaySink,
};
use rwlog_agenda::producer::{self, Producer, ProducerError};
use rwlog_agenda::publication::{PublishPhase, RowIndex, RowPublication};
use rwlog_agenda::queue::{offer, Fifo, Offer, Ticketed};
use rwlog_agenda::reduction::{ReductionJob, ReductionStep};
pub use rwlog_agenda::registry::Registration;
use rwlog_agenda::registry::{self, DemandMap, TableEntry, TableReaders, TableRows};
use rwlog_agenda::{consume_cursor, JoinStep, Outstanding};
use rwlog_answers::{Answer, AnswerFamily, AnswerJob, JobStep};
use rwlog_graph::activation::{Activation, ActivationError, Demand, Prepared, Route, Subscription};
use rwlog_graph::{Arena, CompletionLayers, CompletionProbe, GroundKey, LayerProgress, Plan};
use rwlog_term::{JoinHead, TermId};
use std::collections::{HashMap, VecDeque};
use std::ops::Range;
use std::sync::Arc;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EngineError {
    InvalidPlan,
    InvalidTask,
    AnswerKernel,
    ConstraintKernel,
    Capacity,
    UnscheduledWork,
}

impl From<DeliveryError> for EngineError {
    fn from(error: DeliveryError) -> Self {
        match error {
            DeliveryError::Invalid => Self::InvalidTask,
            DeliveryError::Capacity => Self::Capacity,
        }
    }
}

impl From<ComponentError> for EngineError {
    fn from(error: ComponentError) -> Self {
        match error {
            ComponentError::Invalid => Self::InvalidTask,
            ComponentError::Capacity => Self::Capacity,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EngineStatus {
    Pending,
    Complete,
    Failed(EngineError),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Advance {
    pub status: EngineStatus,
    /// Number of agenda entries executed, including an answer-kernel unit,
    /// a constraint-reduction unit or a publication index step.
    pub spent: usize,
    /// The root row numbers first published by this advance.
    pub emitted: Range<usize>,
}

#[derive(Clone, Copy)]
enum Inputs {
    Independent,
    Probe { input: Input, without_calls: usize },
    Forward([Option<Input>; 2]),
    Join([Input; 2]),
}

impl Inputs {
    fn readers(self) -> [Option<Input>; 2] {
        match self {
            Self::Independent => [None, None],
            Self::Probe { input, .. } => [Some(input), None],
            Self::Forward(inputs) => inputs,
            Self::Join([left, right]) => [Some(left), Some(right)],
        }
    }
}

struct CompletionSearch {
    layers: CompletionLayers,
    phase: RootPhase,
}

/// Exact parameters of a popped agenda entry. A publication entry retains
/// the same immutable candidate as the actual dispatch.
#[cfg(test)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum TaskTag {
    Activate {
        node: usize,
    },
    ResumeActivation {
        node: usize,
        instruction: usize,
    },
    Publish {
        node: usize,
        publication: u64,
        row: Arc<Answer>,
        phase: PublishPhase,
    },
    Kernel {
        node: usize,
        job: u64,
    },
    Reduce {
        node: usize,
        job: u64,
    },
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
    Join {
        target: usize,
        arrived: RowId,
        arrived_left: bool,
        candidates: usize,
        opposite_limit: usize,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum StepEffect {
    Activated {
        node: usize,
        registrations: [Option<Registration>; 2],
    },
    Published(RowId),
    Duplicate,
    Indexed {
        next_phase: PublishPhase,
    },
    KernelPending,
    KernelReady {
        candidate: bool,
    },
    ReductionPending,
    ReductionReady {
        candidate: bool,
    },
    Woke {
        armed: bool,
    },
    NotifiedClose,
    CheckedClosure,
    CheckedCompletion,
    Consumed {
        row: RowId,
        reader: usize,
        next: usize,
        opposite_limit: Option<usize>,
        scheduled_pairs: usize,
    },
    Joined {
        target: usize,
        left: RowId,
        right: RowId,
    },
    Failed(EngineError),
}

/// A witness from the same dispatch used by `advance`. Tickets are assigned
/// in FIFO order and the spawned range contains precisely this task's pushes.
#[cfg(test)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct StepRecord {
    pub ticket: u64,
    pub task: TaskTag,
    pub effect: StepEffect,
    pub spawned: Range<u64>,
    pub outstanding_before: Outstanding,
    pub outstanding_after: Outstanding,
}

struct Table {
    demand: Demand,
    inputs: Inputs,
    producer: Producer,
    closure_requested: bool,
    rows: AnswerFamily,
    index: RowIndex,
    readers: Vec<Reader<Consumer>>,
    left_seen: usize,
    right_seen: usize,
    left_index: HeadIndex,
    right_index: HeadIndex,
}

impl TableReaders for Table {
    fn retained(&self) -> usize {
        self.rows.len()
    }

    fn closed(&self) -> bool {
        self.producer.closed
    }

    fn readers_mut(&mut self) -> &mut Vec<Reader<Consumer>> {
        &mut self.readers
    }
}

impl TableRows<Arc<Answer>> for Table {
    fn rows(&self) -> &[Arc<Answer>] {
        &self.rows
    }
}

impl TableEntry<Demand> for Table {
    fn reserve_one(tables: &mut Vec<Self>) -> bool {
        tables.try_reserve(1).is_ok()
    }

    fn empty(demand: Demand) -> Self {
        Self {
            demand,
            inputs: Inputs::Independent,
            // The demand registry schedules this table's first activation.
            producer: Producer {
                closed: false,
                outstanding: 1,
                mark: 0,
            },
            closure_requested: false,
            rows: Vec::new(),
            index: RowIndex::default(),
            readers: Vec::new(),
            left_seen: 0,
            right_seen: 0,
            left_index: HeadIndex::default(),
            right_index: HeadIndex::default(),
        }
    }
}

type Publication = RowPublication<Arc<Answer>>;

type Reduction = ReductionJob<RowReduction>;

pub(crate) type Work = producer::Work<AnswerJob, Publication, Reduction, JoinHead>;

#[cfg(test)]
fn task_tag(work: &Work) -> TaskTag {
    match *work {
        Work::Activate { node } => TaskTag::Activate { node },
        Work::ResumeActivation { node, instruction } => {
            TaskTag::ResumeActivation { node, instruction }
        }
        Work::Kernel { node, id, .. } => TaskTag::Kernel { node, job: id },
        Work::Publish { node, ref state } => TaskTag::Publish {
            node,
            publication: state.id,
            row: Arc::clone(&state.row),
            phase: state.phase,
        },
        Work::Reduce { node, ref state } => TaskTag::Reduce {
            node,
            job: state.id,
        },
        Work::Join(ref join) => TaskTag::Join {
            target: join.arrival.target,
            arrived: RowId {
                node: join.arrival.source,
                index: join.arrival.row,
            },
            arrived_left: join.arrival.left,
            candidates: join.frozen.count,
            opposite_limit: join.opposite_limit,
        },
        Work::Wake {
            source,
            next,
            limit,
        } => TaskTag::Wake {
            source,
            next,
            limit,
        },
        Work::Consume { source, reader } => TaskTag::Consume { source, reader },
        Work::CloseReaders {
            source,
            next,
            limit,
        } => TaskTag::CloseReaders {
            source,
            next,
            limit,
        },
        Work::Closure => TaskTag::Closure,
        Work::CheckClose { node } => TaskTag::CheckClose { node },
        Work::BuildCompletion => TaskTag::BuildCompletion,
        Work::CopyCompletion { node } => TaskTag::CopyCompletion { node },
    }
}

pub(crate) trait EngineQueue<T>: Default + Fifo<T> {
    fn is_empty(&self) -> bool;
}

impl<T> EngineQueue<T> for VecDeque<T> {
    fn is_empty(&self) -> bool {
        VecDeque::is_empty(self)
    }
}

/// Storage choices for the demand directory and the two FIFO queues.
pub(crate) trait EngineStorage {
    type Directory: Default + DemandMap<Demand>;
    type Agenda: EngineQueue<Ticketed<Work>>;
    type Waiting: EngineQueue<usize> + WaitingRoots;
}

pub(crate) struct StdStorage;

impl EngineStorage for StdStorage {
    type Directory = HashMap<Demand, usize>;
    type Agenda = VecDeque<Ticketed<Work>>;
    type Waiting = VecDeque<usize>;
}

/// One arena and one table per demanded instruction and normalized restriction.
/// The engine does not clone the program, its arena, or accumulated tables.
pub(crate) struct Engine<S: EngineStorage = StdStorage> {
    plan: Plan,
    sorts: PreparedSorts,
    ground_states: GroundStates,
    root: Option<usize>,
    table_ids: S::Directory,
    tables: Vec<Table>,
    pending: S::Agenda,
    closure_probe: Option<ComponentProbe>,
    closure_waiting: S::Waiting,
    // Held through service so a retry joins the same waiting list.
    closure_scheduled: bool,
    completion: Option<CompletionSearch>,
    first_ticket: u64,
    next_ticket: u64,
    outstanding: Outstanding,
    failure: Option<EngineError>,
}

fn builds_completion(phase: RootPhase) -> bool {
    matches!(phase, RootPhase::Build)
}

fn missing_owner(outstanding: usize) -> EngineError {
    if outstanding == usize::MAX {
        EngineError::Capacity
    } else {
        EngineError::InvalidTask
    }
}

fn producer_error(error: ProducerError) -> EngineError {
    match error {
        ProducerError::Invalid => EngineError::InvalidTask,
        ProducerError::Capacity => EngineError::Capacity,
    }
}

impl<S: EngineStorage> ReaderFrontiers<EngineError> for Engine<S> {
    fn reader_frontier(&self, input: Input) -> Result<ReaderFrontier, EngineError> {
        let table = self
            .tables
            .get(input.source)
            .ok_or(EngineError::InvalidTask)?;
        let reader = table
            .readers
            .get(input.reader)
            .ok_or(EngineError::InvalidTask)?;
        Ok(ReaderFrontier {
            closed: table.producer.closed,
            row_work: table.producer.outstanding,
            cursor: reader.next,
            rows: table.rows.len(),
        })
    }
}

impl<S: EngineStorage> ComponentGraph for Engine<S> {
    fn quiet_dependencies(
        &self,
        node: usize,
    ) -> Result<Option<(Option<usize>, Option<usize>)>, ComponentError> {
        let table = self.tables.get(node).ok_or(ComponentError::Invalid)?;
        let [left, right] = table.inputs.readers();
        component_dependencies(
            self,
            table.producer.closed,
            table.producer.outstanding,
            matches!(table.inputs, Inputs::Probe { .. }),
            left,
            right,
        )
        .map_err(|_| ComponentError::Invalid)
    }

    fn stamp(&mut self, node: usize, stamp: u64) -> Result<bool, ComponentError> {
        let Some(table) = self.tables.get_mut(node) else {
            return Err(ComponentError::Invalid);
        };
        if table.producer.mark == stamp {
            Ok(false)
        } else {
            table.producer.mark = stamp;
            Ok(true)
        }
    }

    fn reserve(work: &mut Vec<usize>) -> bool {
        work.try_reserve(1).is_ok()
    }

    fn pop(work: &mut Vec<usize>) -> Option<usize> {
        work.pop()
    }
}

impl<S: EngineStorage> Engine<S> {
    fn unit(&mut self, target: usize, key: GroundKey) -> Result<(), EngineError> {
        let restriction = Answer::ground_restriction(key).map_err(|_| EngineError::Capacity)?;
        self.start_reduction(target, restriction)
    }

    fn equation(&mut self, target: usize, left: TermId, right: TermId) -> Result<(), EngineError> {
        self.start_restricted_kernel(target, AnswerJob::start_equation(left, right))
    }

    fn domain(&mut self, target: usize, term: TermId) -> Result<(), EngineError> {
        self.start_restricted_kernel(target, AnswerJob::start_domain(term))
    }

    fn subscribe_route(
        &mut self,
        target: usize,
        edge: Subscription,
    ) -> Result<Registration, EngineError> {
        let consumer = match edge.route {
            Route::Forward => Consumer::Forward { target },
            Route::Transport(left, right) => Consumer::Transport {
                target,
                left,
                right,
            },
            Route::Hide(count) => Consumer::Hide { target, count },
        };
        self.subscribe(edge.demand.instruction, edge.demand.key, consumer)
    }

    fn join_input(
        &mut self,
        target: usize,
        demand: Demand,
        left: bool,
    ) -> Result<Registration, EngineError> {
        let consumer = if left {
            Consumer::JoinLeft { target }
        } else {
            Consumer::JoinRight { target }
        };
        self.subscribe(demand.instruction, demand.key, consumer)
    }

    fn prepare_activation(
        &self,
        node: usize,
        resolved: Option<usize>,
    ) -> Result<(Demand, Prepared), EngineError> {
        let demand = self
            .tables
            .get(node)
            .ok_or(EngineError::InvalidTask)?
            .demand;
        let prepared =
            self.plan
                .prepare_activation(demand, resolved)
                .map_err(|error| match error {
                    ActivationError::InvalidPlan => EngineError::InvalidPlan,
                    ActivationError::Capacity => EngineError::Capacity,
                })?;
        Ok((demand, prepared))
    }
}

impl<S: EngineStorage> RegisteredRead<Arc<Answer>, EngineError> for Engine<S> {
    fn take_payload(
        &mut self,
        source: usize,
        reader: usize,
    ) -> Result<Delivered<Consumer, Arc<Answer>>, EngineError> {
        let Some(table) = self.tables.get_mut(source) else {
            return Err(EngineError::InvalidTask);
        };
        Ok(consume_payload(
            &mut table.readers,
            &table.rows,
            reader,
            self.outstanding.deliveries,
        )?)
    }

    fn record_deliveries(&mut self, remaining: usize) {
        self.outstanding.deliveries = remaining;
    }
}

impl<S: EngineStorage> Engine<S> {
    fn restrict_row(&mut self, node: usize, row: Answer) -> Result<(), EngineError> {
        let key = self.tables[node].demand.key;
        let restriction = Answer::ground_restriction(key).map_err(|_| EngineError::Capacity)?;
        self.start_kernel(
            node,
            AnswerJob::start_join(Arc::new(row), Arc::new(restriction)),
        )
    }
}

impl<S: EngineStorage> ArrivalSink<JoinHead, EngineError> for Engine<S> {
    fn seen(&self, target: usize) -> (usize, usize) {
        let table = &self.tables[target];
        (table.left_seen, table.right_seen)
    }

    fn bucket_lengths(&self, target: usize, left: bool, key: JoinHead) -> (usize, usize) {
        let table = &self.tables[target];
        let other = if left {
            &table.right_index
        } else {
            &table.left_index
        };
        other.bucket_lengths(key)
    }

    fn index_row(&mut self, arrival: JoinArrival, key: JoinHead) -> Result<(), EngineError> {
        let table = &mut self.tables[arrival.target];
        let own = if arrival.left {
            &mut table.left_index
        } else {
            &mut table.right_index
        };
        own.insert(key, arrival.row).map_err(|error| match error {
            IndexError::Invalid => EngineError::InvalidTask,
            IndexError::Capacity => EngineError::Capacity,
        })
    }

    fn pairs(&self) -> usize {
        self.outstanding.pairs
    }

    fn record_admission(&mut self, target: usize, update: JoinStep, outstanding: usize) {
        self.outstanding.pairs = outstanding;
        self.tables[target].left_seen = update.left_seen;
        self.tables[target].right_seen = update.right_seen;
    }

    fn enqueue_pairs(&mut self, work: JoinWork<JoinHead>) -> Result<(), EngineError> {
        self.push(Work::Join(work))
    }
}

impl<S: EngineStorage> PairSink<JoinHead, Arc<Answer>, EngineError> for Engine<S> {
    fn opposite_buckets(&self, arrival: JoinArrival, key: JoinHead) -> (&[usize], &[usize]) {
        let table = &self.tables[arrival.target];
        let other = if arrival.left {
            &table.right_index
        } else {
            &table.left_index
        };
        other.bucket_slices(key)
    }

    fn read_row(&self, row: RowId) -> Option<Arc<Answer>> {
        self.answer(row).cloned()
    }

    fn record_pairs(&mut self, outstanding: usize) {
        self.outstanding.pairs = outstanding;
    }

    fn submit_match(
        &mut self,
        target: usize,
        left: Arc<Answer>,
        right: Arc<Answer>,
    ) -> Result<(), EngineError> {
        self.start_kernel(target, AnswerJob::start_join(left, right))
    }
}

impl<S: EngineStorage> RelaySink<Arc<Answer>, EngineError> for Engine<S> {
    fn closed(&self, target: usize) -> Result<bool, EngineError> {
        let table = self.tables.get(target).ok_or(EngineError::InvalidTask)?;
        Ok(table.producer.closed || self.completion_took_over(target))
    }

    fn forward(&mut self, target: usize, row: Arc<Answer>) -> Result<(), EngineError> {
        self.start_publication(target, row)
    }

    fn transport(
        &mut self,
        target: usize,
        left: usize,
        right: usize,
        row: Arc<Answer>,
    ) -> Result<(), EngineError> {
        self.start_restricted_kernel(target, AnswerJob::start_transport(row, left, right))
    }

    fn hide(&mut self, target: usize, count: usize, row: Arc<Answer>) -> Result<(), EngineError> {
        self.start_kernel(target, AnswerJob::start_hide_prefix(row, count))
    }

    fn join(
        &mut self,
        target: usize,
        source: usize,
        index: usize,
        left: bool,
        row: Arc<Answer>,
    ) -> Result<Arrival, EngineError> {
        self.arrive(
            target,
            RowId {
                node: source,
                index,
            },
            left,
            &row,
        )
    }

    fn resume_reader(&mut self, source: usize, reader: usize) -> Result<(), EngineError> {
        self.push(Work::Consume { source, reader })
    }

    fn check_target(&mut self, target: usize) -> Result<(), EngineError> {
        self.try_close(target)
    }
}

impl<S: EngineStorage> Engine<S> {
    fn sealed(&self, table: usize) -> Result<bool, EngineError> {
        Ok(self
            .tables
            .get(table)
            .ok_or(EngineError::InvalidTask)?
            .producer
            .closed)
    }

    fn local_probe(&self, table: usize) -> Result<Option<LocalProbe>, EngineError> {
        let table = &self.tables[table];
        let Inputs::Probe {
            input,
            without_calls,
        } = table.inputs
        else {
            return Ok(None);
        };
        let (closed, retained) = registry::source_progress(&self.tables, input.source)?;
        Ok(Some(LocalProbe {
            closed,
            empty: retained == 0,
            original: table.demand.instruction,
            retained: without_calls,
        }))
    }

    fn resume_activation(&mut self, table: usize, instruction: usize) -> Result<(), EngineError> {
        let Some(owner) = self.tables.get_mut(table) else {
            return Err(EngineError::InvalidTask);
        };
        producer::resume_activation(
            table,
            instruction,
            &mut owner.inputs,
            Inputs::Independent,
            &mut owner.producer,
            &mut self.pending,
            &mut self.closure_probe,
            &mut self.next_ticket,
        )
        .map_err(producer_error)
    }

    fn inputs(&self, table: usize) -> Result<(bool, InputProgress, InputProgress), EngineError> {
        let table = &self.tables[table];
        let [left, right] = table.inputs.readers();
        let join = matches!(table.inputs, Inputs::Join(_));
        registered_progress(self, join, left, right)
    }

    fn request_component(&mut self, table: usize) -> Result<(), EngineError> {
        let source = &self.tables[table];
        let [left, right] = source.inputs.readers();
        let quiet = !source.closure_requested && quiet_inputs(self, left, right)?.is_some();
        rwlog_agenda::component_request::request(
            table,
            quiet,
            &mut self.tables[table].closure_requested,
            &mut self.closure_scheduled,
            &mut self.closure_waiting,
            &mut self.pending,
            &mut self.next_ticket,
        )
        .map_err(producer_error)
    }
    fn source_progress(&self, source: usize) -> Result<(bool, usize), EngineError> {
        registry::source_progress(&self.tables, source).map_err(EngineError::from)
    }

    fn extend_layer(&mut self) -> Result<Option<(usize, usize)>, EngineError> {
        let Some(search) = self.completion.as_mut() else {
            return Err(EngineError::InvalidTask);
        };
        let progress = self
            .plan
            .extend_completion(&mut search.layers)
            .ok_or(EngineError::Capacity)?;
        Ok(match progress {
            LayerProgress::Working => None,
            LayerProgress::Ready(probe) => Some((probe.with_call, probe.without_calls)),
        })
    }

    fn watch(&mut self, root: usize, instruction: usize) -> Result<usize, EngineError> {
        let key = self.tables[root].demand.key;
        Ok(self.subscribe_probe(instruction, key, root)?.source)
    }

    fn schedule_build(&mut self) -> Result<(), EngineError> {
        self.push(Work::BuildCompletion)
    }

    fn schedule_copy(&mut self, root: usize) -> Result<(), EngineError> {
        self.push(Work::CopyCompletion { node: root })
    }

    fn publish_from(
        &mut self,
        root: usize,
        source: usize,
        index: usize,
    ) -> Result<(), EngineError> {
        let row = self
            .answer(RowId {
                node: source,
                index,
            })
            .ok_or(EngineError::InvalidTask)?
            .clone();
        self.start_publication(root, row)
    }
    pub(crate) fn new(plan: Plan, sorts: PreparedSorts) -> Self {
        let root = plan.root_instruction();
        let completion = match plan.completion_layers() {
            Some(layers) => Some(CompletionSearch {
                layers,
                phase: RootPhase::Build,
            }),
            None => None,
        };
        let mut engine = Self {
            plan,
            sorts,
            ground_states: GroundStates::default(),
            root: None,
            table_ids: S::Directory::default(),
            tables: Vec::new(),
            pending: S::Agenda::default(),
            closure_probe: None,
            closure_waiting: S::Waiting::default(),
            closure_scheduled: false,
            completion,
            first_ticket: 0,
            next_ticket: 0,
            outstanding: Outstanding::default(),
            failure: None,
        };
        if let Err(error) = engine.check_node(root) {
            engine.failure = Some(error);
            return engine;
        }
        let (table, started) = producer::start_query(
            Demand {
                instruction: root,
                key: GroundKey::default(),
            },
            engine.completion.is_some(),
            &mut engine.tables,
            &mut engine.table_ids,
            &mut engine.outstanding,
            &mut engine.pending,
            &mut engine.next_ticket,
        );
        engine.root = table;
        engine.failure = match started {
            Ok(()) => None,
            Err(error) => Some(producer_error(error)),
        };
        engine
    }

    pub fn arena(&self) -> &Arena {
        self.plan.arena()
    }

    pub fn answers(&self) -> &[Arc<Answer>] {
        match self.root {
            Some(root) => self.rows(root),
            None => &[],
        }
    }

    pub fn rows(&self, node: usize) -> &[Arc<Answer>] {
        match self.tables.get(node) {
            Some(table) => &table.rows,
            None => &[],
        }
    }

    pub fn answer(&self, id: RowId) -> Option<&Arc<Answer>> {
        registry::retained_row(&self.tables, id.node, id.index)
    }

    #[cfg(test)]
    fn demanded_tables(&self) -> usize {
        self.tables.len()
    }

    #[cfg(test)]
    fn outstanding(&self) -> Outstanding {
        self.outstanding
    }

    pub fn status(&self) -> EngineStatus {
        match query_status(
            QueryState {
                queued: !self.pending.is_empty(),
                outstanding: self.outstanding,
                first_ticket: self.first_ticket,
                next_ticket: self.next_ticket,
                root_closed: self.root_closed(),
            },
            self.failure,
            EngineError::InvalidTask,
            EngineError::UnscheduledWork,
        ) {
            Ok(false) => EngineStatus::Pending,
            Ok(true) => EngineStatus::Complete,
            Err(error) => EngineStatus::Failed(error),
        }
    }

    /// Run at most `work` agenda entries, saving the exact current cursors.
    pub fn advance(&mut self, work: usize) -> Advance {
        let first = self.root_rows();
        let mut spent = 0;
        while spent < work {
            if self.pump().is_none() {
                break;
            }
            spent += 1;
        }
        Advance {
            status: self.status(),
            spent,
            emitted: first..self.root_rows(),
        }
    }

    fn root_rows(&self) -> usize {
        match self.root {
            Some(root) => match self.tables.get(root) {
                Some(table) => table.rows.len(),
                None => 0,
            },
            None => 0,
        }
    }

    fn pump(&mut self) -> Option<StepEffect> {
        if self.failure.is_some() || self.root_closed() {
            return None;
        }
        let result = match offer(&mut self.pending, &mut self.first_ticket, self.next_ticket) {
            Offer::Idle => return None,
            Offer::Invalid => Err(EngineError::InvalidTask),
            Offer::Ready(work) => self.service(work),
        };
        Some(match result {
            Ok(effect) => effect,
            Err(error) => {
                self.failure = Some(error);
                StepEffect::Failed(error)
            }
        })
    }

    fn service(&mut self, work: Work) -> Result<StepEffect, EngineError> {
        let owner = work.owner();
        let effect = self.dispatch(work)?;
        if let Some(node) = owner {
            let Some(table) = self.tables.get_mut(node) else {
                return Err(EngineError::InvalidTask);
            };
            producer::retire(&mut table.producer.outstanding)
                .map_err(|_| EngineError::InvalidTask)?;
            self.try_close(node)?;
        }
        Ok(effect)
    }

    fn dispatch(&mut self, work: Work) -> Result<StepEffect, EngineError> {
        match work {
            Work::Activate { node } => self.activate(node, None),
            Work::ResumeActivation { node, instruction } => self.activate(node, Some(instruction)),
            Work::Kernel {
                node,
                id,
                state,
                enforce_key,
            } => self.kernel(node, id, state, enforce_key),
            Work::Publish { node, state } => self.publish(node, state),
            Work::Reduce { node, state } => self.reduce(node, state),
            Work::Join(work) => self.join(work),
            Work::Wake {
                source,
                next,
                limit,
            } => self.wake(source, next, limit),
            Work::Consume { source, reader } => self.consume(source, reader),
            Work::CloseReaders {
                source,
                next,
                limit,
            } => self.close_readers(source, next, limit),
            Work::Closure => self.service_closure(),
            Work::CheckClose { node } => {
                self.try_close(node)?;
                Ok(StepEffect::NotifiedClose)
            }
            Work::BuildCompletion => self.build_completion(),
            Work::CopyCompletion { node } => self.copy_completion(node),
        }
    }

    fn root_closed(&self) -> bool {
        registry::query_progress(&self.tables, self.root)
            .expect("root table is in the registry")
            .0
    }

    fn completion_took_over(&self, node: usize) -> bool {
        self.root == Some(node)
            && self
                .completion
                .as_ref()
                .is_some_and(|search| search.phase.owns_publication())
    }

    fn push(&mut self, work: Work) -> Result<(), EngineError> {
        let owner = match work.owner() {
            Some(node) => {
                let Some(table) = self.tables.get_mut(node) else {
                    return Err(EngineError::InvalidTask);
                };
                Some(&mut table.producer)
            }
            None => None,
        };
        producer::admit(
            &mut self.pending,
            &mut self.closure_probe,
            &mut self.next_ticket,
            work,
            owner,
        )
        .map_err(producer_error)
    }

    fn seal_table(&mut self, node: usize) -> Result<(), EngineError> {
        let table = &mut self.tables[node];
        seal_active(
            &mut table.producer.closed,
            table.producer.outstanding,
            table.readers.len(),
            node,
            &mut self.pending,
            &mut self.next_ticket,
        )?;
        Ok(())
    }

    fn try_close(&mut self, node: usize) -> Result<(), EngineError> {
        if self.sealed(node)? || (self.root == Some(node) && self.observe_completion(node)?) {
            return Ok(());
        }
        let pending = self.tables[node].producer.outstanding;
        if pending != 0 {
            return Ok(());
        }
        if let Some(probe) = self.local_probe(node)? {
            if let Some(instruction) =
                resolve_probe(probe.closed, probe.empty, probe.original, probe.retained)
            {
                self.resume_activation(node, instruction)?;
            }
        } else {
            let (join, left, right) = self.inputs(node)?;
            if can_close(pending, join, left, right) {
                self.seal_table(node)?;
            } else {
                self.request_component(node)?;
            }
        }
        Ok(())
    }

    fn observe_completion(&mut self, node: usize) -> Result<bool, EngineError> {
        let Some(search) = &self.completion else {
            return Ok(false);
        };
        let phase = match search.phase {
            RootPhase::Test { source, retained } => {
                let (closed, rows) = self.source_progress(source)?;
                if !closed {
                    search.phase
                } else if rows == 0 {
                    RootPhase::Read {
                        source: self.watch(node, retained)?,
                    }
                } else {
                    self.schedule_build()?;
                    RootPhase::Build
                }
            }
            RootPhase::Read { source } => {
                let (closed, limit) = self.source_progress(source)?;
                if !closed {
                    search.phase
                } else {
                    self.schedule_copy(node)?;
                    RootPhase::Copy {
                        source,
                        next: 0,
                        limit,
                    }
                }
            }
            RootPhase::Drain => {
                if self.tables[node].producer.outstanding == 0 {
                    self.seal_table(node)?;
                }
                RootPhase::Drain
            }
            RootPhase::Build | RootPhase::Copy { .. } => search.phase,
        };
        self.set_completion_phase(phase)?;
        Ok(phase.owns_publication())
    }

    fn set_completion_phase(&mut self, phase: RootPhase) -> Result<(), EngineError> {
        let Some(search) = self.completion.as_mut() else {
            return Err(EngineError::InvalidTask);
        };
        search.phase = phase;
        Ok(())
    }

    fn check_node(&self, node: usize) -> Result<(), EngineError> {
        if node < self.plan.instruction_count() {
            Ok(())
        } else {
            Err(EngineError::InvalidPlan)
        }
    }

    #[cfg(test)]
    fn demand(&mut self, instruction: usize, key: GroundKey) -> Result<usize, EngineError> {
        self.check_node(instruction)?;
        registry::demand_active(
            Demand { instruction, key },
            &mut self.tables,
            &mut self.table_ids,
            &mut self.outstanding.activations,
            &mut self.pending,
            &mut self.next_ticket,
        )
        .ok_or(EngineError::Capacity)
    }

    fn subscribe(
        &mut self,
        instruction: usize,
        key: GroundKey,
        consumer: Consumer,
    ) -> Result<Registration, EngineError> {
        self.check_node(instruction)?;
        registry::subscribe(
            Demand { instruction, key },
            consumer,
            &mut self.tables,
            &mut self.table_ids,
            &mut self.outstanding,
            &mut self.pending,
            &mut self.next_ticket,
        )
        .map_err(EngineError::from)
    }

    fn subscribe_probe(
        &mut self,
        instruction: usize,
        key: GroundKey,
        target: usize,
    ) -> Result<Registration, EngineError> {
        self.check_node(instruction)?;
        producer::subscribe_probe(
            Demand { instruction, key },
            target,
            &mut self.tables,
            &mut self.table_ids,
            &mut self.outstanding,
            &mut self.pending,
            &mut self.closure_probe,
            &mut self.next_ticket,
        )
        .map_err(EngineError::from)
    }

    fn start_kernel(&mut self, node: usize, state: AnswerJob) -> Result<(), EngineError> {
        self.schedule_kernel(node, state, false)
    }

    fn start_restricted_kernel(
        &mut self,
        node: usize,
        state: AnswerJob,
    ) -> Result<(), EngineError> {
        let enforce_key = !self.tables[node].demand.key.is_empty();
        self.schedule_kernel(node, state, enforce_key)
    }

    fn schedule_kernel(
        &mut self,
        node: usize,
        state: AnswerJob,
        enforce_key: bool,
    ) -> Result<(), EngineError> {
        let Some(table) = self.tables.get_mut(node) else {
            return Err(missing_owner(self.outstanding.kernels));
        };
        producer::start_kernel(
            node,
            state,
            enforce_key,
            Some(&mut table.producer),
            &mut self.outstanding,
            &mut self.pending,
            &mut self.closure_probe,
            &mut self.next_ticket,
        )
        .map_err(producer_error)
    }

    fn start_publication(&mut self, node: usize, row: Arc<Answer>) -> Result<(), EngineError> {
        let Some(table) = self.tables.get_mut(node) else {
            return Err(missing_owner(self.outstanding.publications));
        };
        producer::start_publication(
            node,
            row,
            Some(&mut table.producer),
            &mut self.outstanding,
            &mut self.pending,
            &mut self.closure_probe,
            &mut self.next_ticket,
        )
        .map_err(producer_error)
    }

    fn start_reduction(&mut self, node: usize, row: Answer) -> Result<(), EngineError> {
        if row.constraints.is_empty() {
            return self.start_publication(node, Arc::new(row));
        }
        let Some(table) = self.tables.get_mut(node) else {
            return Err(missing_owner(self.outstanding.reductions));
        };
        producer::start_reduction(
            node,
            RowReduction::new(row),
            Some(&mut table.producer),
            &mut self.outstanding,
            &mut self.pending,
            &mut self.closure_probe,
            &mut self.next_ticket,
        )
        .map_err(producer_error)
    }

    fn register_probe(
        &mut self,
        node: usize,
        key: GroundKey,
        probe: CompletionProbe,
    ) -> Result<Registration, EngineError> {
        let registration = self.subscribe_probe(probe.with_call, key, node)?;
        self.tables[node].inputs = Inputs::Probe {
            input: registration.into(),
            without_calls: probe.without_calls,
        };
        Ok(registration)
    }

    fn arrive(
        &mut self,
        target: usize,
        arrived: RowId,
        arrived_left: bool,
        row: &Answer,
    ) -> Result<Arrival, EngineError> {
        let table = self.tables.get(target).ok_or(EngineError::InvalidTask)?;
        let Inputs::Join([left, right]) = table.inputs else {
            return Err(EngineError::InvalidTask);
        };
        let (own, opposite) = if arrived_left {
            (left, right)
        } else {
            (right, left)
        };
        if arrived.node != own.source {
            return Err(EngineError::InvalidTask);
        }
        let key = self
            .plan
            .join_slot(table.demand.instruction)
            .map(|slot| head_key(row, slot, self.plan.arena()));
        admit_delivery(
            self,
            JoinArrival {
                target,
                source: arrived.node,
                opposite: opposite.source,
                row: arrived.index,
                left: arrived_left,
            },
            key,
            JoinHead::Open,
            EngineError::InvalidTask,
            EngineError::Capacity,
        )
    }
}

impl<S: EngineStorage> Engine<S> {
    fn advance_publication_key(
        &mut self,
        target: usize,
        path: usize,
        phase: PublishPhase,
        row: &Arc<Answer>,
    ) -> Result<Option<(usize, PublishPhase)>, EngineError> {
        let Some(table) = self.tables.get_mut(target) else {
            return Err(EngineError::InvalidTask);
        };
        table
            .index
            .advance_key(path, row.width, &row.columns, &row.constraints, phase)
            .map_err(EngineError::from)
    }

    fn commit_publication_leaf(
        &mut self,
        target: usize,
        path: usize,
        row: Arc<Answer>,
    ) -> Result<Published, EngineError> {
        let Some(table) = self.tables.get_mut(target) else {
            return Err(EngineError::InvalidTask);
        };
        table
            .index
            .publish(
                table.producer.closed,
                path,
                &mut table.rows,
                table.readers.len(),
                row,
                &mut self.outstanding,
                target,
                &mut self.pending,
                &mut self.next_ticket,
            )
            .map_err(EngineError::from)
    }

    fn activate(
        &mut self,
        node: usize,
        resolved: Option<usize>,
    ) -> Result<StepEffect, EngineError> {
        let (demand, prepared) = self.prepare_activation(node, resolved)?;
        let event = match prepared {
            Prepared::Install(event) => event,
            Prepared::Probe(probe) => {
                let source = self.register_probe(node, demand.key, probe)?;
                return Ok(StepEffect::Activated {
                    node,
                    registrations: [Some(source), None],
                });
            }
        };
        let registrations = match event {
            Activation::Empty => [None, None],
            Activation::Unit => {
                self.unit(node, demand.key)?;
                [None, None]
            }
            Activation::Equation(left, right) => {
                self.equation(node, left, right)?;
                [None, None]
            }
            Activation::Domain(term) => {
                self.domain(node, term)?;
                [None, None]
            }
            Activation::Subscribe(first, second) => {
                let first = self.subscribe_route(node, first)?;
                let second = match second {
                    Some(edge) => Some(self.subscribe_route(node, edge)?),
                    None => None,
                };
                self.tables[node].inputs =
                    Inputs::Forward([Some(first.into()), second.map(Input::from)]);
                [Some(first), second]
            }
            Activation::Join(left, right) => {
                let left = self.join_input(node, left, true)?;
                let right = self.join_input(node, right, false)?;
                self.tables[node].inputs = Inputs::Join([left.into(), right.into()]);
                [Some(left), Some(right)]
            }
        };
        producer::retire(&mut self.outstanding.activations).map_err(producer_error)?;
        Ok(StepEffect::Activated {
            node,
            registrations,
        })
    }

    fn kernel(
        &mut self,
        node: usize,
        id: u64,
        state: AnswerJob,
        enforce_key: bool,
    ) -> Result<StepEffect, EngineError> {
        let step = state
            .step(self.plan.arena_mut())
            .map_err(|_| EngineError::AnswerKernel)?;
        match step {
            JobStep::Pending(state) => {
                self.push(Work::Kernel {
                    node,
                    id,
                    state,
                    enforce_key,
                })?;
                Ok(StepEffect::KernelPending)
            }
            JobStep::Ready(output) => {
                producer::retire(&mut self.outstanding.kernels).map_err(producer_error)?;
                if let Some(row) = output {
                    if !enforce_key || row.satisfies_ground_key(self.tables[node].demand.key) {
                        self.start_reduction(node, row)?;
                    } else {
                        self.restrict_row(node, row)?;
                    }
                    Ok(StepEffect::KernelReady { candidate: true })
                } else {
                    Ok(StepEffect::KernelReady { candidate: false })
                }
            }
        }
    }

    fn publish(&mut self, node: usize, mut state: Publication) -> Result<StepEffect, EngineError> {
        match self.advance_publication_key(node, state.path, state.phase, &state.row)? {
            Some((path, next_phase)) => {
                state.path = path;
                state.phase = next_phase;
                self.push(Work::Publish { node, state })?;
                Ok(StepEffect::Indexed { next_phase })
            }
            None => match self.commit_publication_leaf(node, state.path, state.row)? {
                Published::Duplicate => Ok(StepEffect::Duplicate),
                Published::Appended { row, .. } => {
                    Ok(StepEffect::Published(RowId { node, index: row }))
                }
            },
        }
    }

    fn reduce(&mut self, node: usize, reduction: Reduction) -> Result<StepEffect, EngineError> {
        let step = reduction
            .state
            .step(&self.sorts, self.plan.arena(), &mut self.ground_states)
            .map_err(|_| EngineError::ConstraintKernel)?;
        match step {
            ReductionStep::Pending(state) => {
                self.push(Work::Reduce {
                    node,
                    state: ReductionJob {
                        id: reduction.id,
                        state,
                    },
                })?;
                Ok(StepEffect::ReductionPending)
            }
            ReductionStep::Ready(output) => {
                producer::retire(&mut self.outstanding.reductions).map_err(producer_error)?;
                let candidate = output.is_some();
                if let Some(row) = output {
                    self.start_publication(node, Arc::new(row))?;
                }
                Ok(StepEffect::ReductionReady { candidate })
            }
        }
    }

    fn join(&mut self, work: JoinWork<JoinHead>) -> Result<StepEffect, EngineError> {
        let arrival = work.arrival;
        let table = self
            .tables
            .get(arrival.target)
            .ok_or(EngineError::InvalidTask)?;
        let Inputs::Join([left, right]) = table.inputs else {
            return Err(EngineError::InvalidTask);
        };
        let (left, right) = (left.source, right.source);
        let (expected, other) = if arrival.left {
            (left, right)
        } else {
            (right, left)
        };
        if arrival.source != expected || arrival.opposite != other {
            return Err(EngineError::InvalidTask);
        }
        let joined = service_pair(self, work, EngineError::InvalidTask)?;
        Ok(StepEffect::Joined {
            target: joined.target,
            left: joined.left,
            right: joined.right,
        })
    }

    fn wake(
        &mut self,
        source: usize,
        next: usize,
        limit: usize,
    ) -> Result<StepEffect, EngineError> {
        let Some(table) = self.tables.get_mut(source) else {
            return Err(EngineError::InvalidTask);
        };
        let outcome = service_wake(
            &mut table.readers,
            table.rows.len(),
            source,
            next,
            limit,
            &mut self.pending,
            &mut self.next_ticket,
        )?;
        Ok(StepEffect::Woke {
            armed: outcome.armed,
        })
    }

    fn consume(&mut self, source: usize, reader_id: usize) -> Result<StepEffect, EngineError> {
        let (position, arrival) = consume_active(self, source, reader_id)?;
        Ok(StepEffect::Consumed {
            row: RowId {
                node: source,
                index: position.row,
            },
            reader: reader_id,
            next: position.next,
            opposite_limit: arrival.as_ref().map(|joined| joined.opposite_limit),
            scheduled_pairs: arrival.map_or(0, |joined| joined.scheduled_pairs),
        })
    }

    /// Each notice rechecks one registered consumer at the closed frontier.
    fn close_readers(
        &mut self,
        source: usize,
        next: usize,
        limit: usize,
    ) -> Result<StepEffect, EngineError> {
        let table = self.tables.get(source).ok_or(EngineError::InvalidTask)?;
        let (target, resume) = close_notice(&table.readers, table.producer.closed, next, limit)
            .ok_or(EngineError::InvalidTask)?;
        self.try_close(target)?;
        if let Some(next) = resume {
            self.push(Work::CloseReaders {
                source,
                next,
                limit,
            })?;
        }
        Ok(StepEffect::NotifiedClose)
    }

    fn service_closure(&mut self) -> Result<StepEffect, EngineError> {
        let mut probe = match self.closure_probe.take() {
            Some(probe) => probe,
            None => {
                let root = self
                    .closure_waiting
                    .take_front()
                    .ok_or(EngineError::InvalidTask)?;
                if self.sealed(root)? || self.tables[root].producer.outstanding != 0 {
                    self.tables[root].closure_requested = false;
                    self.finish_component()?;
                    return Ok(StepEffect::CheckedClosure);
                }
                begin_component(self, root, self.first_ticket)?
            }
        };
        match service_component(self, &mut probe)? {
            ProbeResult::Pending => self.closure_probe = Some(probe),
            ProbeResult::Retry(root) => {
                self.tables[root].closure_requested = false;
                self.try_close(root)?;
            }
            ProbeResult::Busy(root) => self.tables[root].closure_requested = false,
            ProbeResult::Sealed(root) => {
                self.tables[root].closure_requested = false;
                self.seal_table(root)?;
            }
        }
        self.finish_component()?;
        Ok(StepEffect::CheckedClosure)
    }

    fn finish_component(&mut self) -> Result<(), EngineError> {
        if self.closure_probe.is_some() || !self.closure_waiting.is_empty() {
            self.push(Work::Closure)?;
        } else {
            self.closure_scheduled = false;
        }
        Ok(())
    }

    fn build_completion(&mut self) -> Result<StepEffect, EngineError> {
        let phase = self
            .completion
            .as_ref()
            .ok_or(EngineError::InvalidTask)?
            .phase;
        let root = self.root.ok_or(EngineError::InvalidTask)?;
        if !builds_completion(phase) {
            return Err(EngineError::InvalidTask);
        }
        let next = match self.extend_layer()? {
            None => {
                self.schedule_build()?;
                RootPhase::Build
            }
            Some((upper, retained)) => RootPhase::Test {
                source: self.watch(root, upper)?,
                retained,
            },
        };
        self.set_completion_phase(next)?;
        Ok(StepEffect::CheckedCompletion)
    }

    fn copy_completion(&mut self, root: usize) -> Result<StepEffect, EngineError> {
        if self.root != Some(root) {
            return Err(EngineError::InvalidTask);
        }
        let search = self.completion.as_ref().ok_or(EngineError::InvalidTask)?;
        let RootPhase::Copy {
            source,
            next,
            limit,
        } = search.phase
        else {
            return Err(EngineError::InvalidTask);
        };
        let root_demand = self
            .tables
            .get(root)
            .ok_or(EngineError::InvalidTask)?
            .demand;
        let source_demand = self
            .tables
            .get(source)
            .ok_or(EngineError::InvalidTask)?
            .demand;
        if !search.layers.accepts_copy(root_demand, source_demand) {
            return Err(EngineError::InvalidTask);
        }
        let mut next_phase = RootPhase::Drain;
        if let Some(cursor) = consume_cursor(next, limit) {
            self.publish_from(root, source, cursor.row)?;
            if cursor.more {
                self.schedule_copy(root)?;
                next_phase = RootPhase::Copy {
                    source,
                    next: cursor.next,
                    limit,
                };
            }
        }
        self.set_completion_phase(next_phase)?;
        Ok(StepEffect::CheckedCompletion)
    }
}

#[cfg(test)]
impl Engine {
    /// Observe the exact transition of the same pump that `advance` uses.
    pub(crate) fn step(&mut self) -> Option<StepRecord> {
        let head = self.pending.front()?;
        let ticket = head.ticket;
        let task = task_tag(&head.work);
        let before = self.outstanding;
        let first_spawned = self.next_ticket;
        let effect = self.pump()?;
        Some(StepRecord {
            ticket,
            task,
            effect,
            spawned: first_spawned..self.next_ticket,
            outstanding_before: before,
            outstanding_after: self.outstanding,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::validation::{prepare_sorts, ValidationBudget};
    use rwlog_graph::Instruction;
    use rwlog_graph::{Expr, SourceProgram};
    use rwlog_term::{JoinHead, Node, TermId};

    fn engine(nodes: Vec<Instruction>, root: usize, arena: Arena) -> Engine {
        let mut plan = Plan::compile(SourceProgram::default(), Expr::Zero);
        plan.nodes = nodes;
        plan.root = root;
        plan.arena = arena;
        let sorts = prepare_sorts(&plan, ValidationBudget::default()).unwrap();
        Engine::new(plan, sorts)
    }

    fn drain(engine: &mut Engine) -> Vec<StepRecord> {
        let mut steps = Vec::new();
        while let Some(step) = engine.step() {
            assert!(steps.len() < 10_000, "scheduled work should settle");
            steps.push(step);
        }
        assert_eq!(engine.status(), EngineStatus::Complete);
        assert!(engine.outstanding().is_empty());
        assert!(steps
            .iter()
            .enumerate()
            .all(|(index, step)| step.ticket == index as u64));
        steps
    }

    #[test]
    fn copy_requires_a_retained_instruction_from_the_compiled_layer() {
        let mut engine = engine(vec![Instruction::Unit], 0, Arena::new());
        let root = engine.root.unwrap();
        engine.completion = Some(CompletionSearch {
            layers: CompletionLayers::default(),
            phase: RootPhase::Copy {
                source: root,
                next: 0,
                limit: 0,
            },
        });
        let before = engine.next_ticket;

        assert!(matches!(
            engine.copy_completion(root),
            Err(EngineError::InvalidTask)
        ));
        assert_eq!(engine.next_ticket, before);
        assert!(matches!(
            engine.completion.unwrap().phase,
            RootPhase::Copy { source, next: 0, limit: 0 } if source == root
        ));
    }

    #[test]
    fn an_exhausted_ticket_counter_preserves_the_demand_registry() {
        let mut engine = engine(vec![Instruction::Unit, Instruction::Unit], 0, Arena::new());
        let key = GroundKey::default();
        let outstanding = engine.outstanding();
        engine.next_ticket = u64::MAX;

        assert_eq!(engine.demand(0, key), Ok(0));
        assert_eq!(engine.demand(1, key), Err(EngineError::Capacity));
        assert_eq!(engine.demanded_tables(), 1);
        assert_eq!(engine.outstanding(), outstanding);
        assert_eq!(engine.table_ids.len(), 1);
        assert_eq!(engine.pending.len(), 1);
    }

    fn retire_empty_activation(engine: &mut Engine, root: usize) {
        let offered = offer(
            &mut engine.pending,
            &mut engine.first_ticket,
            engine.next_ticket,
        );
        assert!(matches!(offered, Offer::Ready(Work::Activate { node }) if node == root));
        engine.activate(root, None).unwrap();
        producer::retire(&mut engine.tables[root].producer.outstanding).unwrap();
    }

    #[test]
    fn sealing_captures_the_reader_prefix_once() {
        let mut engine = engine(vec![Instruction::Empty], 0, Arena::new());
        let root = engine.root.unwrap();
        engine
            .subscribe(0, GroundKey::default(), Consumer::Probe { target: root })
            .unwrap();
        let before = engine.next_ticket;
        assert_eq!(engine.seal_table(root), Err(EngineError::InvalidTask));
        assert!(!engine.tables[root].producer.closed);
        assert_eq!(engine.pending.len(), 1);
        assert_eq!(engine.next_ticket, before);

        retire_empty_activation(&mut engine, root);
        let next = engine.next_ticket;
        let queued = engine.pending.len();
        assert_eq!(engine.seal_table(root), Ok(()));
        assert!(engine.tables[root].producer.closed);
        engine
            .subscribe(0, GroundKey::default(), Consumer::Forward { target: root })
            .unwrap();
        assert_eq!(engine.seal_table(root), Ok(()));
        assert_eq!(engine.pending.len(), queued + 1);
        assert_eq!(engine.next_ticket, next + 1);
        let notice = engine.pending.back().unwrap();
        assert_eq!(notice.ticket, next);
        assert_eq!(
            task_tag(&notice.work),
            TaskTag::CloseReaders {
                source: root,
                next: 0,
                limit: 1
            }
        );
    }

    #[test]
    fn a_late_nested_consumer_catches_up_to_retained_rows() {
        let mut nodes = vec![Instruction::Empty, Instruction::Unit];
        for body in 1..=7 {
            nodes.push(Instruction::Hide { count: 0, body });
        }
        nodes.push(Instruction::Both { left: 1, right: 8 });
        let mut engine = engine(nodes, 9, Arena::new());
        assert_eq!(engine.demanded_tables(), 1);
        let steps = drain(&mut engine);
        assert!(steps.iter().any(|step| matches!(
            step.effect,
            StepEffect::Activated {
                registrations: [Some(Registration { retained: 1, .. }), _],
                ..
            }
        )));
        assert_eq!(engine.answers().len(), 1);
    }

    #[test]
    fn competing_closure_requests_share_one_agenda_ticket() {
        let program = SourceProgram {
            defs: vec![
                ("left".into(), Expr::Call("left".into())),
                ("right".into(), Expr::Call("right".into())),
            ],
            ..SourceProgram::default()
        };
        let query = Expr::Or(
            Box::new(Expr::Call("left".into())),
            Box::new(Expr::Call("right".into())),
        );
        let mut engine = compiled_engine(program, query);
        let mut competing = false;
        for _ in 0..200 {
            if engine.step().is_none() {
                break;
            }
            competing |= engine.closure_waiting.len() > 1;
            let tickets = engine
                .pending
                .iter()
                .filter(|entry| matches!(entry.work, Work::Closure))
                .count();
            assert_eq!(tickets, usize::from(engine.closure_scheduled));
        }
        assert!(competing, "both recursive roots should request closure");
        assert_eq!(engine.status(), EngineStatus::Complete);
        assert!(engine.answers().is_empty());
    }

    #[test]
    fn a_shared_binary_producer_assigns_each_ordered_pair_once() {
        let mut arena = Arena::new();
        let a = arena.intern_symbol("a");
        let b = arena.intern_symbol("b");
        let a = arena.intern(Node::Sym(a));
        let b = arena.intern(Node::Sym(b));
        let x = arena.intern(Node::Var(0));
        let nodes = vec![
            Instruction::Empty,
            Instruction::Equation(x, a),
            Instruction::Equation(x, b),
            Instruction::Choice { left: 1, right: 2 },
            Instruction::Both { left: 3, right: 3 },
        ];
        let mut engine = engine(nodes, 4, arena);
        let root = engine.root.unwrap();
        let steps = drain(&mut engine);
        let mut pairs: Vec<_> = steps
            .iter()
            .filter_map(|step| match step.effect {
                StepEffect::Joined {
                    target,
                    left,
                    right,
                } if target == root => Some((left.index, right.index)),
                _ => None,
            })
            .collect();
        pairs.sort_unstable();
        assert_eq!(pairs, vec![(0, 0), (0, 1), (1, 0), (1, 1)]);
        assert_eq!(engine.answers().len(), 2);
    }

    #[test]
    fn indexed_self_join_assigns_compatible_pairs_to_one_side() {
        use rwlog_graph::{SourceTerm, Span};

        fn span(left: SourceTerm) -> Expr {
            Expr::Span(Span {
                l: left,
                r: SourceTerm::Sym("shared_output".into()),
                c: Vec::new(),
            })
        }
        let p = "producer";
        let body = Expr::Or(
            Box::new(span(SourceTerm::Sym("a".into()))),
            Box::new(Expr::Or(
                Box::new(span(SourceTerm::Sym("b".into()))),
                Box::new(span(SourceTerm::Var(0))),
            )),
        );
        let program = SourceProgram {
            defs: vec![(p.into(), body)],
            ..SourceProgram::default()
        };
        let query = Expr::And(
            Box::new(Expr::Call(p.into())),
            Box::new(Expr::Call(p.into())),
        );
        let mut plan = Plan::compile(program, query);
        let root = plan.root;
        assert_eq!(plan.join_slot(root), Some(0));
        let Instruction::Both { left, .. } = plan.nodes[root] else {
            panic!("query should compile to a binary join");
        };
        // The equivalent source calls may share their physical producer.
        plan.nodes[root] = Instruction::Both { left, right: left };
        let sorts = prepare_sorts(&plan, ValidationBudget::default()).unwrap();
        let mut engine = Engine::new(plan, sorts);
        let root = engine.root.unwrap();
        let steps = drain(&mut engine);
        let mut observed: Vec<_> = steps
            .iter()
            .filter_map(|step| match step.effect {
                StepEffect::Joined {
                    target,
                    left,
                    right,
                } if target == root => {
                    assert_eq!(left.node, right.node);
                    let l = engine.answer(left).unwrap();
                    let r = engine.answer(right).unwrap();
                    let l = head_key(l, 0, engine.arena());
                    let r = head_key(r, 0, engine.arena());
                    assert!(l == JoinHead::Open || r == JoinHead::Open || l == r);
                    Some((left.index, right.index))
                }
                _ => None,
            })
            .collect();
        assert_eq!(observed.len(), 7);
        observed.sort_unstable();
        observed.dedup();
        assert_eq!(observed.len(), 7);
        assert_eq!(engine.answers().len(), 3);
    }

    #[test]
    fn compiled_head_index_skips_rigid_conflicts_and_keeps_wildcards() {
        use rwlog_graph::{SourceTerm, Span};

        fn span(left: SourceTerm) -> Expr {
            Expr::Span(Span {
                l: left,
                r: SourceTerm::Sym("v".into()),
                c: Vec::new(),
            })
        }
        let a = span(SourceTerm::Sym("a".into()));
        let b = span(SourceTerm::Sym("b".into()));
        let any = span(SourceTerm::Var(0));
        let query = Expr::And(
            Box::new(Expr::Or(Box::new(a.clone()), Box::new(b))),
            Box::new(Expr::Or(Box::new(a), Box::new(any))),
        );
        let program = SourceProgram::default();
        let plan = Plan::compile(program, query);
        let sorts = prepare_sorts(&plan, ValidationBudget::default()).unwrap();
        let root = plan.root;
        assert_eq!(plan.join_slot(root), Some(0));
        let mut engine = Engine::new(plan, sorts);
        let root = engine.root.unwrap();
        let steps = drain(&mut engine);
        let selected = steps
            .iter()
            .filter(|step| {
                matches!(step.effect,
                    StepEffect::Joined { target, .. } if target == root
                )
            })
            .count();
        assert_eq!(selected, 3);
        assert_eq!(engine.answers().len(), 2);
    }

    fn ranked_span(left: &str, right: &str) -> Expr {
        Expr::Span(rwlog_graph::Span {
            l: rwlog_graph::SourceTerm::Sym(left.into()),
            r: rwlog_graph::SourceTerm::Sym(right.into()),
            c: Vec::new(),
        })
    }

    fn compiled_engine(program: SourceProgram, query: Expr) -> Engine {
        let plan = Plan::compile(program, query);
        let sorts = prepare_sorts(&plan, ValidationBudget::default()).unwrap();
        Engine::new(plan, sorts)
    }

    fn predicate_body(engine: &Engine) -> usize {
        engine
            .plan
            .nodes
            .iter()
            .find_map(|instruction| match instruction {
                Instruction::Call { target, .. } => Some(*target),
                _ => None,
            })
            .unwrap()
    }

    fn symbol_at(engine: &Engine, term: TermId) -> &str {
        let Node::Sym(symbol) = engine.arena().nodes()[term] else {
            panic!("expected a symbol at term {term}");
        };
        engine.arena().symbol(symbol).unwrap()
    }

    #[test]
    fn composition_passes_both_ground_boundaries_into_one_shared_call() {
        let body = Expr::Or(
            Box::new(ranked_span("a", "b")),
            Box::new(Expr::Or(
                Box::new(ranked_span("a", "wrong_out")),
                Box::new(ranked_span("wrong_in", "b")),
            )),
        );
        let program = SourceProgram {
            defs: vec![("p".into(), body)],
            ..SourceProgram::default()
        };
        let query = Expr::Seq(
            Box::new(Expr::Seq(
                Box::new(ranked_span("u", "a")),
                Box::new(Expr::Call("p".into())),
            )),
            Box::new(ranked_span("b", "v")),
        );
        let mut engine = compiled_engine(program, query);
        let body = predicate_body(&engine);
        drain(&mut engine);
        let variants: Vec<_> = engine
            .tables
            .iter()
            .filter(|table| table.demand.instruction == body)
            .collect();
        assert_eq!(variants.len(), 1);
        let bindings: Vec<_> = variants[0]
            .demand
            .key
            .bindings()
            .map(|(slot, term)| (slot, symbol_at(&engine, term)))
            .collect();
        assert_eq!(bindings, vec![(0, "a"), (1, "b")]);
        assert_eq!(variants[0].rows.len(), 1);
        assert_eq!(engine.answers().len(), 1);
        let row = &engine.answers()[0];
        assert_eq!(
            row.columns
                .iter()
                .map(|&(slot, term)| (slot, symbol_at(&engine, term)))
                .collect::<Vec<_>>(),
            [(0, "u"), (1, "v")],
        );
    }

    #[test]
    fn retaining_exact_ground_bindings_needs_no_second_match() {
        let source = || {
            Expr::Span(rwlog_graph::Span {
                l: rwlog_graph::SourceTerm::Sym("a".into()),
                r: rwlog_graph::SourceTerm::Var(0),
                c: Vec::new(),
            })
        };
        let mut engine = compiled_engine(
            SourceProgram::default(),
            Expr::And(Box::new(source()), Box::new(source())),
        );
        let trace = drain(&mut engine);
        let mut restricted_equations = 0;
        for (node, table) in engine.tables.iter().enumerate() {
            let Instruction::Equation(left, right) = engine.plan.nodes[table.demand.instruction]
            else {
                continue;
            };
            let Node::Var(slot) = engine.arena().nodes()[left] else {
                continue;
            };
            if table.demand.key.cells() != (Some((slot, right)), None) || table.rows.is_empty() {
                continue;
            }
            restricted_equations += 1;
            let completed = trace.iter().filter(|step| {
                matches!(&step.task, TaskTag::Kernel { node: target, .. } if *target == node)
                    && step.effect == StepEffect::KernelReady { candidate: true }
            });
            assert_eq!(
                completed.count(),
                1,
                "{:?} {:?} {:?}",
                engine.plan.nodes[table.demand.instruction],
                table.demand.key,
                table.rows
            );
        }
        assert_ne!(restricted_equations, 0);
        assert_eq!(engine.answers().len(), 1);
    }

    #[test]
    fn opposite_consumers_close_distinct_recursive_demand_keys() {
        let recursive = || Expr::Call("p".into());
        let program = SourceProgram {
            defs: vec![(
                "p".into(),
                Expr::Or(Box::new(recursive()), Box::new(ranked_span("a", "b"))),
            )],
            ..SourceProgram::default()
        };
        let query = Expr::Or(
            Box::new(Expr::And(
                Box::new(recursive()),
                Box::new(ranked_span("wrong", "b")),
            )),
            Box::new(Expr::And(
                Box::new(ranked_span("a", "b")),
                Box::new(recursive()),
            )),
        );
        let mut engine = compiled_engine(program, query);
        let body = predicate_body(&engine);
        assert_eq!(engine.advance(10_000).status, EngineStatus::Complete);
        let mut variants: Vec<_> = engine
            .tables
            .iter()
            .filter(|table| table.demand.instruction == body)
            .map(|table| {
                assert!(table.producer.closed);
                let first = table.demand.key.bindings().next().unwrap();
                assert_eq!(first.0, 0);
                (symbol_at(&engine, first.1), table.rows.len())
            })
            .collect();
        variants.sort_unstable();
        assert_eq!(variants, [("a", 1), ("wrong", 0)]);
        assert_eq!(engine.answers().len(), 1);
    }

    #[test]
    fn a_restricted_call_preserves_symbolic_coverage_of_its_other_endpoint() {
        use rwlog_graph::{SourceTerm, Span};

        let program = SourceProgram {
            defs: vec![(
                "p".into(),
                Expr::Span(Span {
                    l: SourceTerm::Sym("a".into()),
                    r: SourceTerm::App(
                        Box::new(SourceTerm::Sym("f".into())),
                        Box::new(SourceTerm::Var(0)),
                    ),
                    c: Vec::new(),
                }),
            )],
            ..SourceProgram::default()
        };
        let query = Expr::Seq(
            Box::new(ranked_span("u", "a")),
            Box::new(Expr::Call("p".into())),
        );
        let mut engine = compiled_engine(program, query);
        drain(&mut engine);
        assert_eq!(engine.answers().len(), 1);
        let row = &engine.answers()[0];
        assert_eq!(row.width, 1);
        assert!(row.constraints.is_empty());
        assert_eq!(row.columns.len(), 2);
        assert_eq!(symbol_at(&engine, row.columns[0].1), "u");
        let Node::App(function, argument) = engine.arena().nodes()[row.columns[1].1] else {
            panic!("the second endpoint should remain a symbolic application");
        };
        assert_eq!(symbol_at(&engine, function), "f");
        assert_eq!(engine.arena().nodes()[argument], Node::Var(0));
    }

    #[test]
    fn an_out_of_order_ticket_fails_before_dispatch() {
        let mut engine = engine(vec![Instruction::Unit], 0, Arena::new());
        engine.pending.front_mut().unwrap().ticket = 1;
        let advance = engine.advance(8);
        assert_eq!(
            advance.status,
            EngineStatus::Failed(EngineError::InvalidTask)
        );
        assert_eq!(advance.spent, 1);
        assert!(engine.answers().is_empty());
    }

    #[test]
    fn failed_row_work_admission_keeps_all_counters() {
        let mut engine = engine(vec![Instruction::Unit], 0, Arena::new());
        let root = engine.root.unwrap();
        let outstanding = engine.outstanding;
        let row_work = engine.tables[root].producer.outstanding;
        let pending = engine.pending.len();
        engine.next_ticket = u64::MAX;

        assert_eq!(
            engine.start_kernel(root, AnswerJob::start_equation(0, 0)),
            Err(EngineError::Capacity)
        );
        let mut row = Answer::ground_restriction(GroundKey::default()).unwrap();
        assert_eq!(
            engine.start_publication(root, Arc::new(row.clone())),
            Err(EngineError::Capacity)
        );
        row.constraints.push(0);
        assert_eq!(
            engine.start_reduction(root, row),
            Err(EngineError::Capacity)
        );

        assert_eq!(engine.outstanding, outstanding);
        assert_eq!(engine.tables[root].producer.outstanding, row_work);
        assert_eq!(engine.pending.len(), pending);
        assert_eq!(engine.next_ticket, u64::MAX);
    }

    #[test]
    fn sealing_requires_a_ticket_for_the_reader_notice() {
        let mut engine = engine(vec![Instruction::Empty], 0, Arena::new());
        let root = engine.root.unwrap();
        engine
            .subscribe(0, GroundKey::default(), Consumer::Forward { target: root })
            .unwrap();
        retire_empty_activation(&mut engine, root);
        let pending = engine.pending.len();
        engine.next_ticket = u64::MAX;

        assert_eq!(engine.seal_table(root), Err(EngineError::Capacity));
        assert!(!engine.tables[root].producer.closed);
        assert_eq!(engine.pending.len(), pending);
        assert_eq!(engine.next_ticket, u64::MAX);
    }

    #[test]
    fn quiescence_with_missing_obligations_fails_closed() {
        let mut engine = engine(vec![Instruction::Empty], 0, Arena::new());
        assert_eq!(engine.advance(1).status, EngineStatus::Complete);
        engine.outstanding.deliveries = 1;
        assert_eq!(
            engine.status(),
            EngineStatus::Failed(EngineError::UnscheduledWork)
        );
    }

    #[test]
    fn a_quiet_agenda_with_an_open_root_cannot_report_completion() {
        let mut engine = engine(vec![Instruction::Empty], 0, Arena::new());
        assert_eq!(engine.advance(1).status, EngineStatus::Complete);
        engine.tables[engine.root.unwrap()].producer.closed = false;
        assert_eq!(
            engine.advance(1).status,
            EngineStatus::Failed(EngineError::UnscheduledWork)
        );
    }
}
