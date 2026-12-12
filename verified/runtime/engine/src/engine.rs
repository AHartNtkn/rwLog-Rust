//! The single agenda and shared demand tables for compiled rwLog plans.

use crate::join_index::{head_key, HeadIndex, IndexError};
use crate::row_constraints::RowReduction;
use crate::validation::{GroundStates, PreparedSorts};
use rwlog_agenda::advance::{advance, query_status, QueryState, Service};
use rwlog_agenda::candidates::{
    admit_delivery, service_pair, ArrivalSink, JoinArrival, JoinWork, PairSink, RowId,
};
use rwlog_agenda::completion::{
    build_root, check_table, component_dependencies, copy_root, observe_root, quiet_inputs,
    registered_progress, service_component_ticket, ComponentAgenda, ComponentError, ComponentGraph,
    ComponentProbe, ComponentRequests, Input, InputProgress, LocalProbe, ReaderFrontier,
    ReaderFrontiers, RootCompletion, RootPhase, TableClosure,
};
use rwlog_agenda::delivery::{
    consume_active, consume_payload, seal_active, service_close_readers, service_wake, Arrival,
    CloseReadersHost, Consumer, Delivered, DeliveryError, Publication as Published, Reader,
    RegisteredRead, RelaySink,
};
use rwlog_agenda::producer::{self, Producer, ProducerError};
use rwlog_agenda::publication::{
    service_publication, PublicationHost, PublicationProgress, PublishPhase, RowIndex,
    RowPublication,
};
use rwlog_agenda::queue::{offer, pulse, Offer, Pump, Ticketed};
use rwlog_agenda::reduction::{
    service_reduction, ReductionHost, ReductionJob, ReductionServiceProgress, ReductionStep,
};
pub use rwlog_agenda::registry::Registration;
use rwlog_agenda::registry::{self, TableEntry, TableReaders, TableRows};
use rwlog_agenda::{JoinStep, Outstanding};
use rwlog_answers::{
    service_job, Answer, AnswerFamily, AnswerJob, JobStep, KernelHost, KernelStep,
};
use rwlog_graph::activation::{
    service_activation, ActivationError, ActivationHost, ActivationSink, Demand, Installed,
    Prepared, Route, Subscription,
};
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

type Work = producer::Work<AnswerJob, Publication, Reduction, JoinHead>;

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

/// One arena and one table per demanded instruction and normalized restriction.
/// The engine does not clone the program, its arena, or accumulated tables.
pub struct Engine {
    plan: Plan,
    sorts: PreparedSorts,
    ground_states: GroundStates,
    root: Option<usize>,
    table_ids: HashMap<Demand, usize>,
    tables: Vec<Table>,
    pending: VecDeque<Ticketed<Work>>,
    closure_probe: Option<ComponentProbe>,
    closure_waiting: VecDeque<usize>,
    // Held through service so a retry joins the same waiting list.
    closure_scheduled: bool,
    completion: Option<CompletionSearch>,
    first_ticket: u64,
    next_ticket: u64,
    outstanding: Outstanding,
    failure: Option<EngineError>,
}

impl Service for Engine {
    type Status = EngineStatus;

    fn rows(&self) -> usize {
        registry::query_progress(&self.tables, self.root).map_or(0, |(_, retained)| retained)
    }

    fn pump_one(&mut self) -> Option<()> {
        pulse(self, EngineError::InvalidTask)
    }

    fn status(&self) -> Self::Status {
        Engine::status(self)
    }
}

fn producer_error(error: ProducerError) -> EngineError {
    match error {
        ProducerError::Invalid => EngineError::InvalidTask,
        ProducerError::Capacity => EngineError::Capacity,
    }
}

impl Pump<Work, StepEffect, EngineError> for Engine {
    fn stopped(&self) -> bool {
        self.failure.is_some() || self.root_closed()
    }

    fn offer(&mut self) -> Offer<Work> {
        offer(&mut self.pending, &mut self.first_ticket, self.next_ticket)
    }

    fn run(&mut self, work: Work) -> Result<StepEffect, EngineError> {
        producer::service(
            self,
            work,
            EngineError::InvalidTask,
            StepEffect::NotifiedClose,
        )
    }

    fn fail(&mut self, error: EngineError) -> StepEffect {
        self.failure = Some(error);
        StepEffect::Failed(error)
    }
}

impl ReaderFrontiers<EngineError> for Engine {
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

impl ComponentGraph for Engine {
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
        let table = self.tables.get_mut(node).ok_or(ComponentError::Invalid)?;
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

impl ComponentRequests for Engine {
    fn retain_component(&mut self, probe: ComponentProbe) {
        self.closure_probe = Some(probe);
    }

    fn release_component(&mut self, root: usize) {
        self.tables[root].closure_requested = false;
    }
}

impl ComponentAgenda<EngineError> for Engine {
    fn take_active_component(&mut self) -> Option<ComponentProbe> {
        self.closure_probe.take()
    }

    fn take_waiting_component(&mut self) -> Option<usize> {
        self.closure_waiting.pop_front()
    }

    fn component_stamp(&self) -> u64 {
        self.first_ticket
    }

    fn has_component_work(&self) -> bool {
        self.closure_probe.is_some() || !self.closure_waiting.is_empty()
    }

    fn schedule_component_visit(&mut self) -> Result<(), EngineError> {
        self.push(Work::Closure)
    }

    fn clear_component_ticket(&mut self) {
        self.closure_scheduled = false;
    }
}

impl ActivationSink<Registration, EngineError> for Engine {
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

    fn subscribe(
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
}

impl ActivationHost<Registration, EngineError> for Engine {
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

    fn install_probe(
        &mut self,
        node: usize,
        key: GroundKey,
        probe: CompletionProbe,
    ) -> Result<Registration, EngineError> {
        self.register_probe(node, key, probe)
    }

    fn record_inputs(&mut self, node: usize, installed: &Installed<Registration>) {
        match *installed {
            Installed::Independent => {}
            Installed::Forward(first, second) => {
                self.tables[node].inputs =
                    Inputs::Forward([Some(first.into()), second.map(Input::from)]);
            }
            Installed::Join(left, right) => {
                self.tables[node].inputs = Inputs::Join([left.into(), right.into()]);
            }
        }
    }

    fn retire_activation(&mut self) -> Result<(), EngineError> {
        producer::retire(&mut self.outstanding.activations).map_err(producer_error)
    }
}

impl RegisteredRead<Arc<Answer>, EngineError> for Engine {
    fn take_payload(
        &mut self,
        source: usize,
        reader: usize,
    ) -> Result<Delivered<Consumer, Arc<Answer>>, EngineError> {
        let table = self
            .tables
            .get_mut(source)
            .ok_or(EngineError::InvalidTask)?;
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

impl KernelHost<AnswerJob, Answer, EngineError> for Engine {
    fn step_job(&mut self, job: AnswerJob) -> Result<JobStep, EngineError> {
        job.step(&mut self.plan.arena)
            .map_err(|_| EngineError::AnswerKernel)
    }

    fn resume_job(
        &mut self,
        node: usize,
        id: u64,
        state: AnswerJob,
        enforce_key: bool,
    ) -> Result<(), EngineError> {
        self.push(Work::Kernel {
            node,
            id,
            state,
            enforce_key,
        })
    }

    fn retire_kernel(&mut self) -> Result<(), EngineError> {
        producer::retire(&mut self.outstanding.kernels).map_err(producer_error)
    }

    fn satisfies_key(&self, node: usize, row: &Answer) -> bool {
        row.satisfies_ground_key(self.tables[node].demand.key)
    }

    fn restrict_row(&mut self, node: usize, row: Answer) -> Result<(), EngineError> {
        let key = self.tables[node].demand.key;
        let restriction = Answer::ground_restriction(key).map_err(|_| EngineError::Capacity)?;
        self.start_kernel(
            node,
            AnswerJob::start_join(Arc::new(row), Arc::new(restriction)),
        )
    }

    fn reduce_row(&mut self, node: usize, row: Answer) -> Result<(), EngineError> {
        self.start_reduction(node, row)
    }
}

impl ArrivalSink<JoinHead, EngineError> for Engine {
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

impl PairSink<JoinHead, Arc<Answer>, EngineError> for Engine {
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

impl RelaySink<Arc<Answer>, EngineError> for Engine {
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

impl CloseReadersHost<EngineError> for Engine {
    fn closed_readers(&self, source: usize) -> Result<(&[Reader<Consumer>], bool), EngineError> {
        let table = self.tables.get(source).ok_or(EngineError::InvalidTask)?;
        Ok((&table.readers, table.producer.closed))
    }

    fn resume_close_readers(
        &mut self,
        source: usize,
        next: usize,
        limit: usize,
    ) -> Result<(), EngineError> {
        self.push(Work::CloseReaders {
            source,
            next,
            limit,
        })
    }
}

impl TableClosure<EngineError> for Engine {
    fn sealed(&self, table: usize) -> Result<bool, EngineError> {
        Ok(self
            .tables
            .get(table)
            .ok_or(EngineError::InvalidTask)?
            .producer
            .closed)
    }

    fn observe_root(&mut self, table: usize) -> Result<bool, EngineError> {
        if self.root == Some(table) {
            self.observe_completion(table)
        } else {
            Ok(false)
        }
    }

    fn row_work(&self, table: usize) -> usize {
        self.rows_pending(table)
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
        let owner = self.tables.get_mut(table).ok_or(EngineError::InvalidTask)?;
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

    fn seal(&mut self, table: usize) -> Result<(), EngineError> {
        self.seal_table(table)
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
}

impl RootCompletion<EngineError> for Engine {
    fn source_progress(&self, source: usize) -> Result<(bool, usize), EngineError> {
        registry::source_progress(&self.tables, source).map_err(EngineError::from)
    }

    fn rows_pending(&self, root: usize) -> usize {
        self.tables[root].producer.outstanding
    }

    fn extend_layer(&mut self) -> Result<Option<(usize, usize)>, EngineError> {
        let search = self.completion.as_mut().ok_or(EngineError::InvalidTask)?;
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

    fn seal(&mut self, root: usize) -> Result<(), EngineError> {
        self.seal_table(root)
    }
}

impl Engine {
    pub(crate) fn new(plan: Plan, sorts: PreparedSorts) -> Self {
        let root = plan.root;
        let completion = plan.completion_layers().map(|layers| CompletionSearch {
            layers,
            phase: RootPhase::Build,
        });
        let mut engine = Self {
            plan,
            sorts,
            ground_states: GroundStates::default(),
            root: None,
            table_ids: HashMap::new(),
            tables: Vec::new(),
            pending: VecDeque::new(),
            closure_probe: None,
            closure_waiting: VecDeque::new(),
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
        engine.failure = started.err().map(producer_error);
        engine
    }

    pub fn arena(&self) -> &Arena {
        &self.plan.arena
    }

    pub fn answers(&self) -> &[Arc<Answer>] {
        self.root.map_or(&[], |root| self.rows(root))
    }

    pub fn rows(&self, node: usize) -> &[Arc<Answer>] {
        self.tables
            .get(node)
            .map_or(&[], |table| table.rows.as_slice())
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

    /// Observe the exact transition of the same pump that `advance` uses.
    #[cfg(test)]
    pub(crate) fn step(&mut self) -> Option<StepRecord> {
        let head = self.pending.front()?;
        let ticket = head.ticket;
        let task = task_tag(&head.work);
        let before = self.outstanding;
        let first_spawned = self.next_ticket;
        let effect = rwlog_agenda::queue::pump(self, EngineError::InvalidTask)?;
        Some(StepRecord {
            ticket,
            task,
            effect,
            spawned: first_spawned..self.next_ticket,
            outstanding_before: before,
            outstanding_after: self.outstanding,
        })
    }

    /// Run at most `work` agenda entries, saving the exact current cursors.
    pub fn advance(&mut self, work: usize) -> Advance {
        let report = advance(self, work);
        Advance {
            status: report.status,
            spent: report.spent,
            emitted: report.first..report.end,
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
                let table = self.tables.get_mut(node).ok_or(EngineError::InvalidTask)?;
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
        check_table(self, node)
    }

    fn observe_completion(&mut self, node: usize) -> Result<bool, EngineError> {
        let Some(search) = &self.completion else {
            return Ok(false);
        };
        let phase = observe_root(self, node, search.phase)?;
        self.set_completion_phase(phase)?;
        Ok(phase.owns_publication())
    }

    fn set_completion_phase(&mut self, phase: RootPhase) -> Result<(), EngineError> {
        self.completion
            .as_mut()
            .ok_or(EngineError::InvalidTask)?
            .phase = phase;
        Ok(())
    }

    fn check_node(&self, node: usize) -> Result<(), EngineError> {
        if node < self.plan.nodes.len() {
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
        let owner = self.tables.get_mut(node).map(|table| &mut table.producer);
        producer::start_kernel(
            node,
            state,
            enforce_key,
            owner,
            &mut self.outstanding,
            &mut self.pending,
            &mut self.closure_probe,
            &mut self.next_ticket,
        )
        .map_err(producer_error)
    }

    fn start_publication(&mut self, node: usize, row: Arc<Answer>) -> Result<(), EngineError> {
        let owner = self.tables.get_mut(node).map(|table| &mut table.producer);
        producer::start_publication(
            node,
            row,
            owner,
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
        let owner = self.tables.get_mut(node).map(|table| &mut table.producer);
        producer::start_reduction(
            node,
            RowReduction::new(row),
            owner,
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
            .map(|slot| head_key(row, slot, &self.plan.arena));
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

impl PublicationHost<Arc<Answer>, EngineError> for Engine {
    fn advance_publication_key(
        &mut self,
        target: usize,
        path: usize,
        phase: PublishPhase,
        row: &Arc<Answer>,
    ) -> Result<Option<(usize, PublishPhase)>, EngineError> {
        let table = self
            .tables
            .get_mut(target)
            .ok_or(EngineError::InvalidTask)?;
        table
            .index
            .advance_key(path, row.width, &row.columns, &row.constraints, phase)
            .map_err(EngineError::from)
    }

    fn resume_publication(&mut self, target: usize, state: Publication) -> Result<(), EngineError> {
        self.push(Work::Publish {
            node: target,
            state,
        })
    }

    fn commit_publication_leaf(
        &mut self,
        target: usize,
        path: usize,
        row: Arc<Answer>,
    ) -> Result<Published, EngineError> {
        let table = self
            .tables
            .get_mut(target)
            .ok_or(EngineError::InvalidTask)?;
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
}

impl ReductionHost<RowReduction, Answer, EngineError> for Engine {
    fn step_reduction(
        &mut self,
        state: RowReduction,
    ) -> Result<ReductionStep<RowReduction, Answer>, EngineError> {
        state
            .step(&self.sorts, &self.plan.arena, &mut self.ground_states)
            .map_err(|_| EngineError::ConstraintKernel)
    }

    fn resume_reduction(&mut self, node: usize, state: Reduction) -> Result<(), EngineError> {
        self.push(Work::Reduce { node, state })
    }

    fn retire_reduction(&mut self) -> Result<(), EngineError> {
        producer::retire(&mut self.outstanding.reductions).map_err(producer_error)
    }

    fn publish_reduced(&mut self, node: usize, row: Answer) -> Result<(), EngineError> {
        self.start_publication(node, Arc::new(row))
    }
}

impl producer::Service<AnswerJob, Publication, Reduction, JoinHead, StepEffect, EngineError>
    for Engine
{
    fn activate(
        &mut self,
        node: usize,
        resolved: Option<usize>,
    ) -> Result<StepEffect, EngineError> {
        let (first, second) = service_activation(self, node, resolved)?;
        Ok(StepEffect::Activated {
            node,
            registrations: [first, second],
        })
    }

    fn kernel(
        &mut self,
        node: usize,
        id: u64,
        state: AnswerJob,
        enforce_key: bool,
    ) -> Result<StepEffect, EngineError> {
        match service_job(self, node, id, state, enforce_key)? {
            KernelStep::Pending => Ok(StepEffect::KernelPending),
            KernelStep::Ready { candidate } => Ok(StepEffect::KernelReady { candidate }),
        }
    }

    fn publish(&mut self, node: usize, work: Publication) -> Result<StepEffect, EngineError> {
        Ok(match service_publication(self, node, work)? {
            PublicationProgress::Indexed { next_phase } => StepEffect::Indexed { next_phase },
            PublicationProgress::Duplicate => StepEffect::Duplicate,
            PublicationProgress::Published { row } => {
                StepEffect::Published(RowId { node, index: row })
            }
        })
    }

    fn reduce(&mut self, node: usize, reduction: Reduction) -> Result<StepEffect, EngineError> {
        Ok(match service_reduction(self, node, reduction)? {
            ReductionServiceProgress::Pending => StepEffect::ReductionPending,
            ReductionServiceProgress::Ready { candidate } => {
                StepEffect::ReductionReady { candidate }
            }
        })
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
        let table = self
            .tables
            .get_mut(source)
            .ok_or(EngineError::InvalidTask)?;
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
        service_close_readers(self, source, next, limit, EngineError::InvalidTask)?;
        Ok(StepEffect::NotifiedClose)
    }

    fn service_closure(&mut self) -> Result<StepEffect, EngineError> {
        service_component_ticket(self, EngineError::InvalidTask)?;
        Ok(StepEffect::CheckedClosure)
    }

    fn build_completion(&mut self) -> Result<StepEffect, EngineError> {
        let phase = self
            .completion
            .as_ref()
            .ok_or(EngineError::InvalidTask)?
            .phase;
        let root = self.root.ok_or(EngineError::InvalidTask)?;
        let next = build_root(self, root, phase, EngineError::InvalidTask)?;
        self.set_completion_phase(next)?;
        Ok(StepEffect::CheckedCompletion)
    }

    fn copy_completion(&mut self, root: usize) -> Result<StepEffect, EngineError> {
        if self.root != Some(root) {
            return Err(EngineError::InvalidTask);
        }
        let search = self.completion.as_ref().ok_or(EngineError::InvalidTask)?;
        let phase = search.phase;
        if let RootPhase::Copy { source, .. } = phase {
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
        }
        let next = copy_root(self, root, phase, EngineError::InvalidTask)?;
        self.set_completion_phase(next)?;
        Ok(StepEffect::CheckedCompletion)
    }

    fn producer_mut(&mut self, producer: usize) -> Option<&mut Producer> {
        self.tables
            .get_mut(producer)
            .map(|table| &mut table.producer)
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
            producer::Service::copy_completion(&mut engine, root),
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
        assert!(matches!(engine.offer(), Offer::Ready(Work::Activate { node }) if node == root));
        producer::Service::activate(engine, root, None).unwrap();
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
