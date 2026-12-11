//! The single agenda and shared demand tables for compiled rwLog plans.

use crate::join_index::{head_key, Candidates, HeadIndex, IndexError};
use crate::row_constraints::{ReductionStep, RowReduction};
use crate::validation::{GroundStates, PreparedSorts};
use rwlog_agenda::advance::{advance, Service};
use rwlog_agenda::completion::{
    begin_component, can_close, component_input_ready, input_progress, query_lifecycle,
    resolve_probe, service_component, ComponentError, ComponentGraph, ComponentProbe,
    InputProgress, ProbeAction, ProbeResult,
};
use rwlog_agenda::delivery::{
    consume_payload, register_active, relay, service_wake, Arrival, Consumer, DeliveryError,
    DeliveryWork, Publication as Published, Reader, RelaySink,
};
use rwlog_agenda::producer::{self, Producer, ProducerError};
use rwlog_agenda::publication::{next_cell, KeyStep, PublishPhase, RowIndex};
use rwlog_agenda::queue::{offer, pulse, Offer, Pump, Ticketed};
use rwlog_agenda::registry::{demand_active, ActivateWork, TableEntry};
use rwlog_agenda::{consume_cursor, resume_prefix, Lifecycle, Outstanding};
use rwlog_answers::{Answer, AnswerFamily, AnswerJob, JobStep};
use rwlog_graph::activation::{
    install, Activation, ActivationError, ActivationSink, Demand, Installed, Route, Subscription,
};
use rwlog_graph::{Arena, CompletionLayers, CompletionProbe, GroundKey, LayerProgress, Plan};
use rwlog_term::TermId;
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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RowId {
    pub node: usize,
    pub index: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Registration {
    pub source: usize,
    pub reader: usize,
    pub consumer: Consumer,
    pub retained: usize,
}

#[derive(Clone, Copy)]
struct Input {
    source: usize,
    reader: usize,
}

impl From<Registration> for Input {
    fn from(registration: Registration) -> Self {
        Self {
            source: registration.source,
            reader: registration.reader,
        }
    }
}

#[derive(Clone, Copy)]
enum Inputs {
    Independent,
    Probe {
        input: Input,
        position: usize,
        without_calls: usize,
    },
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

struct ReaderFrontier {
    closed: bool,
    row_work: usize,
    cursor: usize,
    rows: usize,
}

struct CompletionSearch {
    layers: CompletionLayers,
    phase: CompletionPhase,
}

#[derive(Clone, Copy)]
enum CompletionPhase {
    Build,
    Test {
        source: usize,
        without_calls: usize,
    },
    Read {
        source: usize,
    },
    Copy {
        source: usize,
        next: usize,
        limit: usize,
    },
    Drain,
}

/// Exact parameters of a popped agenda entry. A publication entry retains
/// the same immutable candidate as the actual dispatch.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum TaskTag {
    Activate {
        node: usize,
    },
    ResumeActivation {
        node: usize,
        instruction: usize,
    },
    #[cfg(test)]
    Publish {
        node: usize,
        publication: u64,
        row: Arc<Answer>,
        phase: PublishPhase,
    },
    #[cfg(test)]
    Kernel {
        node: usize,
        job: u64,
    },
    #[cfg(test)]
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
    #[cfg(test)]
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
    row_work: usize,
    closed: bool,
    closure_requested: bool,
    closure_mark: u64,
    rows: AnswerFamily,
    index: RowIndex,
    readers: Vec<Reader<Consumer>>,
    left_seen: usize,
    right_seen: usize,
    left_index: HeadIndex,
    right_index: HeadIndex,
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
            row_work: 1,
            closed: false,
            closure_requested: false,
            closure_mark: 0,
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

struct Publication {
    node: usize,
    #[cfg(test)]
    id: u64,
    row: Arc<Answer>,
    path: usize,
    phase: PublishPhase,
}

struct Reduction {
    node: usize,
    #[cfg(test)]
    id: u64,
    state: RowReduction,
}

struct JoinWork {
    target: usize,
    arrived: RowId,
    arrived_left: bool,
    opposite_limit: usize,
    candidates: Candidates,
    remaining: usize,
}

enum Work {
    Agenda(TaskTag),
    Publish(Publication),
    Kernel {
        node: usize,
        id: u64,
        state: AnswerJob,
        enforce_key: bool,
    },
    Reduce(Reduction),
    Join(JoinWork),
}

impl Work {
    fn producer(&self) -> Option<usize> {
        match self {
            Self::Agenda(
                TaskTag::Activate { node }
                | TaskTag::ResumeActivation { node, .. }
                | TaskTag::CopyCompletion { node },
            )
            | Self::Kernel { node, .. } => Some(*node),
            Self::Publish(publication) => Some(publication.node),
            Self::Reduce(reduction) => Some(reduction.node),
            Self::Join(join) => Some(join.target),
            Self::Agenda(_) => None,
        }
    }
}

impl ActivateWork for Work {
    fn activate(table: usize) -> Self {
        Self::Agenda(TaskTag::Activate { node: table })
    }
}

impl DeliveryWork for Work {
    fn consume(source: usize, reader: usize) -> Self {
        Self::Agenda(TaskTag::Consume { source, reader })
    }

    fn wake(source: usize, next: usize, limit: usize) -> Self {
        Self::Agenda(TaskTag::Wake {
            source,
            next,
            limit,
        })
    }
}

#[cfg(test)]
impl Work {
    fn tag(&self) -> TaskTag {
        match self {
            Self::Agenda(tag) => tag.clone(),
            Self::Publish(publication) => TaskTag::Publish {
                node: publication.node,
                publication: publication.id,
                row: Arc::clone(&publication.row),
                phase: publication.phase,
            },
            Self::Kernel { node, id, .. } => TaskTag::Kernel {
                node: *node,
                job: *id,
            },
            Self::Reduce(reduction) => TaskTag::Reduce {
                node: reduction.node,
                job: reduction.id,
            },
            Self::Join(work) => TaskTag::Join {
                target: work.target,
                arrived: work.arrived,
                arrived_left: work.arrived_left,
                candidates: work.remaining,
                opposite_limit: work.opposite_limit,
            },
        }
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
        self.answers().len()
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
        let producer = work.producer();
        let result = self.dispatch(work)?;
        if let Some(node) = producer {
            let table = self.tables.get_mut(node).ok_or(EngineError::InvalidTask)?;
            producer::retire(&mut table.row_work).map_err(producer_error)?;
            self.try_close(node)?;
        }
        Ok(result)
    }

    fn fail(&mut self, error: EngineError) -> StepEffect {
        self.failure = Some(error);
        StepEffect::Failed(error)
    }
}

impl ComponentGraph for Engine {
    fn quiet_dependencies(
        &self,
        node: usize,
    ) -> Result<Option<(Option<usize>, Option<usize>)>, ComponentError> {
        let table = self.tables.get(node).ok_or(ComponentError::Invalid)?;
        if table.closed {
            Ok(Some((None, None)))
        } else if table.row_work != 0 || matches!(table.inputs, Inputs::Probe { .. }) {
            Ok(None)
        } else {
            self.quiet_sources(table.inputs)
                .map(|sources| sources.map(|[first, second]| (first, second)))
                .map_err(|_| ComponentError::Invalid)
        }
    }

    fn stamp(&mut self, node: usize, stamp: u64) -> Result<bool, ComponentError> {
        let table = self.tables.get_mut(node).ok_or(ComponentError::Invalid)?;
        if table.closure_mark == stamp {
            Ok(false)
        } else {
            table.closure_mark = stamp;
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

impl RelaySink<Arc<Answer>, EngineError> for Engine {
    fn closed(&self, target: usize) -> Result<bool, EngineError> {
        let table = self.tables.get(target).ok_or(EngineError::InvalidTask)?;
        Ok(table.closed || self.completion_took_over(target))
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
        self.enqueue(TaskTag::Consume { source, reader })
    }

    fn check_target(&mut self, target: usize) -> Result<(), EngineError> {
        self.try_close(target)
    }
}

impl Engine {
    pub(crate) fn new(plan: Plan, sorts: PreparedSorts) -> Self {
        let root = plan.root;
        let completion = plan.completion_layers().map(|layers| CompletionSearch {
            layers,
            phase: CompletionPhase::Build,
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
        match engine.demand(root, GroundKey::default()) {
            Ok(table) => {
                engine.root = Some(table);
                if engine.completion.is_some() {
                    if let Err(error) = engine.enqueue(TaskTag::BuildCompletion) {
                        engine.failure = Some(error);
                    }
                }
            }
            Err(error) => engine.failure = Some(error),
        }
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
        self.rows(id.node).get(id.index)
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
        let queued = !self.pending.is_empty();
        match query_lifecycle(
            queued,
            self.outstanding,
            self.failure.is_some(),
            self.first_ticket,
            self.next_ticket,
            self.root_closed(),
        ) {
            Lifecycle::Failed => {
                EngineStatus::Failed(self.failure.unwrap_or(EngineError::InvalidTask))
            }
            Lifecycle::Pending => EngineStatus::Pending,
            Lifecycle::Complete => EngineStatus::Complete,
            Lifecycle::Unscheduled => EngineStatus::Failed(EngineError::UnscheduledWork),
        }
    }

    /// Observe the exact transition of the same pump that `advance` uses.
    #[cfg(test)]
    pub(crate) fn step(&mut self) -> Option<StepRecord> {
        let head = self.pending.front()?;
        let ticket = head.ticket;
        let task = head.work.tag();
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
        self.root.is_some_and(|root| self.tables[root].closed)
    }

    fn completion_took_over(&self, node: usize) -> bool {
        self.root == Some(node)
            && self.completion.as_ref().is_some_and(|search| {
                matches!(
                    search.phase,
                    CompletionPhase::Copy { .. } | CompletionPhase::Drain
                )
            })
    }

    fn push(&mut self, work: Work) -> Result<(), EngineError> {
        let owner = match work.producer() {
            Some(node) => {
                let table = self.tables.get(node).ok_or(EngineError::InvalidTask)?;
                Some(Producer {
                    table: node,
                    closed: table.closed,
                    outstanding: table.row_work,
                    mark: table.closure_mark,
                })
            }
            None => None,
        };
        let admission = producer::admit(
            &mut self.pending,
            &mut self.closure_probe,
            self.next_ticket,
            work,
            owner,
        )
        .map_err(producer_error)?;
        self.next_ticket = admission.first_unused;
        if let Some((table, count)) = admission.updated {
            self.tables[table].row_work = count;
        }
        Ok(())
    }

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
            closed: table.closed,
            row_work: table.row_work,
            cursor: reader.next,
            rows: table.rows.len(),
        })
    }

    fn read_progress(&self, input: Option<Input>) -> Result<InputProgress, EngineError> {
        let Some(input) = input else {
            return Ok(InputProgress::Drained);
        };
        let frontier = self.reader_frontier(input)?;
        Ok(input_progress(
            frontier.closed,
            frontier.cursor,
            frontier.rows,
        ))
    }

    fn quiet_sources(&self, inputs: Inputs) -> Result<Option<[Option<usize>; 2]>, EngineError> {
        let mut open = [None; 2];
        for (source, input) in open.iter_mut().zip(inputs.readers()) {
            if let Some(input) = input {
                let frontier = self.reader_frontier(input)?;
                if !component_input_ready(
                    frontier.closed,
                    frontier.row_work,
                    frontier.cursor,
                    frontier.rows,
                ) {
                    return Ok(None);
                }
                if !frontier.closed {
                    *source = Some(input.source);
                }
            }
        }
        Ok(Some(open))
    }

    fn seal_table(&mut self, node: usize) -> Result<(), EngineError> {
        let table = &mut self.tables[node];
        if table.closed {
            return Ok(());
        }
        let limit = table.readers.len();
        if limit != 0 {
            self.enqueue(TaskTag::CloseReaders {
                source: node,
                next: 0,
                limit,
            })?;
        }
        self.tables[node].closed = true;
        Ok(())
    }

    fn try_close(&mut self, node: usize) -> Result<(), EngineError> {
        let table = self.tables.get(node).ok_or(EngineError::InvalidTask)?;
        if table.closed {
            return Ok(());
        }
        if self.root == Some(node) && self.observe_completion(node)? {
            return Ok(());
        }
        let table = &self.tables[node];
        if table.row_work != 0 {
            return Ok(());
        }
        if let Inputs::Probe {
            input,
            position,
            without_calls,
        } = table.inputs
        {
            let Demand { instruction, key } = table.demand;
            let source = self
                .tables
                .get(input.source)
                .ok_or(EngineError::InvalidTask)?;
            let next = self.plan.completion_probe(instruction, position + 1);
            match resolve_probe(
                source.closed,
                source.rows.is_empty(),
                instruction,
                without_calls,
                next.is_some(),
            ) {
                ProbeAction::Wait => {}
                ProbeAction::Continue => {
                    self.register_probe(
                        node,
                        key,
                        position + 1,
                        next.ok_or(EngineError::InvalidPlan)?,
                    )?;
                }
                ProbeAction::Activate(instruction) => {
                    self.enqueue(TaskTag::ResumeActivation { node, instruction })?;
                    self.tables[node].inputs = Inputs::Independent;
                }
            }
            return Ok(());
        }
        let [left, right] = table.inputs.readers();
        let join = matches!(table.inputs, Inputs::Join(_));
        let left = self.read_progress(left)?;
        let right = self.read_progress(right)?;
        if can_close(table.row_work, join, left, right) {
            return self.seal_table(node);
        }
        if !table.closure_requested && self.quiet_sources(table.inputs)?.is_some() {
            self.closure_waiting
                .try_reserve(1)
                .map_err(|_| EngineError::Capacity)?;
            if !self.closure_scheduled {
                self.enqueue(TaskTag::Closure)?;
                self.closure_scheduled = true;
            }
            self.closure_waiting.push_back(node);
            self.tables[node].closure_requested = true;
        }
        Ok(())
    }

    /// An upper probe shares the ordinary table scheduler. Once its finite
    /// exact producer seals, the root retains that producer's complete prefix.
    fn observe_completion(&mut self, node: usize) -> Result<bool, EngineError> {
        let Some(search) = &self.completion else {
            return Ok(false);
        };
        let phase = match search.phase {
            CompletionPhase::Build => return Ok(false),
            CompletionPhase::Test {
                source,
                without_calls,
            } => {
                let upper = self.tables.get(source).ok_or(EngineError::InvalidTask)?;
                let Demand { instruction, key } = self.tables[node].demand;
                match resolve_probe(
                    upper.closed,
                    upper.rows.is_empty(),
                    instruction,
                    without_calls,
                    true,
                ) {
                    ProbeAction::Wait => return Ok(false),
                    ProbeAction::Continue => {
                        self.enqueue(TaskTag::BuildCompletion)?;
                        CompletionPhase::Build
                    }
                    ProbeAction::Activate(backing) => {
                        let exact =
                            self.subscribe(backing, key, Consumer::Probe { target: node })?;
                        self.notify_closed_source(exact.source, node)?;
                        CompletionPhase::Read {
                            source: exact.source,
                        }
                    }
                }
            }
            CompletionPhase::Read { source } => {
                let exact = self.tables.get(source).ok_or(EngineError::InvalidTask)?;
                if !exact.closed || matches!(self.tables[node].inputs, Inputs::Probe { .. }) {
                    return Ok(false);
                }
                let limit = exact.rows.len();
                self.enqueue(TaskTag::CopyCompletion { node })?;
                CompletionPhase::Copy {
                    source,
                    next: 0,
                    limit,
                }
            }
            CompletionPhase::Copy { .. } => return Ok(true),
            CompletionPhase::Drain => {
                if self.tables[node].row_work == 0 {
                    self.seal_table(node)?;
                }
                return Ok(true);
            }
        };
        let using_prefix = matches!(phase, CompletionPhase::Copy { .. });
        self.completion
            .as_mut()
            .ok_or(EngineError::InvalidTask)?
            .phase = phase;
        Ok(using_prefix)
    }

    fn build_completion(&mut self) -> Result<StepEffect, EngineError> {
        let search = self.completion.as_mut().ok_or(EngineError::InvalidTask)?;
        if !matches!(search.phase, CompletionPhase::Build) {
            return Err(EngineError::InvalidTask);
        }
        match self
            .plan
            .extend_completion(&mut search.layers)
            .ok_or(EngineError::Capacity)?
        {
            LayerProgress::Working => self.enqueue(TaskTag::BuildCompletion)?,
            LayerProgress::Ready(probe) => {
                let node = self.root.ok_or(EngineError::InvalidTask)?;
                let key = self.tables[node].demand.key;
                let upper =
                    self.subscribe(probe.with_call, key, Consumer::Probe { target: node })?;
                self.completion
                    .as_mut()
                    .ok_or(EngineError::InvalidTask)?
                    .phase = CompletionPhase::Test {
                    source: upper.source,
                    without_calls: probe.without_calls,
                };
                self.notify_closed_source(upper.source, node)?;
            }
        }
        Ok(StepEffect::CheckedCompletion)
    }

    fn copy_completion(&mut self, node: usize) -> Result<StepEffect, EngineError> {
        let search = self.completion.as_ref().ok_or(EngineError::InvalidTask)?;
        let CompletionPhase::Copy {
            source,
            next,
            limit,
        } = search.phase
        else {
            return Err(EngineError::InvalidTask);
        };
        let phase = if let Some(cursor) = consume_cursor(next, limit) {
            let row = self
                .answer(RowId {
                    node: source,
                    index: cursor.row,
                })
                .ok_or(EngineError::InvalidTask)?
                .clone();
            self.start_publication(node, row)?;
            if cursor.more {
                self.enqueue(TaskTag::CopyCompletion { node })?;
                CompletionPhase::Copy {
                    source,
                    next: cursor.next,
                    limit,
                }
            } else {
                CompletionPhase::Drain
            }
        } else {
            CompletionPhase::Drain
        };
        self.completion
            .as_mut()
            .ok_or(EngineError::InvalidTask)?
            .phase = phase;
        Ok(StepEffect::CheckedCompletion)
    }

    /// Waiting roots share one agenda ticket with the active walk.
    fn finish_closure_step(&mut self) -> Result<StepEffect, EngineError> {
        if self.closure_probe.is_some() || !self.closure_waiting.is_empty() {
            self.enqueue(TaskTag::Closure)?;
        } else {
            self.closure_scheduled = false;
        }
        Ok(StepEffect::CheckedClosure)
    }

    fn service_closure(&mut self) -> Result<StepEffect, EngineError> {
        let mut probe = match self.closure_probe.take() {
            Some(probe) => probe,
            None => {
                let node = self
                    .closure_waiting
                    .pop_front()
                    .ok_or(EngineError::InvalidTask)?;
                let table = self.tables.get_mut(node).ok_or(EngineError::InvalidTask)?;
                if table.closed || table.row_work != 0 {
                    table.closure_requested = false;
                    return self.finish_closure_step();
                }
                // The just-consumed ticket gives the walk a fresh stamp.
                begin_component(self, node, self.first_ticket)?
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
        self.finish_closure_step()
    }

    /// Each notice rechecks one registered consumer at the closed frontier.
    fn close_readers(
        &mut self,
        source: usize,
        next: usize,
        limit: usize,
    ) -> Result<StepEffect, EngineError> {
        let table = self.tables.get(source).ok_or(EngineError::InvalidTask)?;
        if !table.closed || next >= limit || limit > table.readers.len() {
            return Err(EngineError::InvalidTask);
        }
        let target = table.readers[next].route.target();
        self.try_close(target)?;
        if let Some(after) = resume_prefix(next, limit) {
            self.enqueue(TaskTag::CloseReaders {
                source,
                next: after,
                limit,
            })?;
        }
        Ok(StepEffect::NotifiedClose)
    }

    fn enqueue(&mut self, work: TaskTag) -> Result<(), EngineError> {
        self.push(Work::Agenda(work))
    }

    fn notify_closed_source(&mut self, source: usize, target: usize) -> Result<(), EngineError> {
        if self.tables[source].closed {
            self.enqueue(TaskTag::CheckClose { node: target })?;
        }
        Ok(())
    }

    fn check_node(&self, node: usize) -> Result<(), EngineError> {
        if node < self.plan.nodes.len() {
            Ok(())
        } else {
            Err(EngineError::InvalidPlan)
        }
    }

    fn demand(&mut self, instruction: usize, key: GroundKey) -> Result<usize, EngineError> {
        self.check_node(instruction)?;
        demand_active(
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
        let source = self.demand(instruction, key)?;
        let table = self
            .tables
            .get_mut(source)
            .ok_or(EngineError::InvalidTask)?;
        let retained = table.rows.len();
        let registered = register_active(
            &mut table.readers,
            retained,
            source,
            consumer,
            &mut self.outstanding.deliveries,
            &mut self.pending,
            &mut self.next_ticket,
        )?;
        Ok(Registration {
            source,
            reader: registered.reader,
            consumer,
            retained,
        })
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
        let outstanding = self
            .outstanding
            .kernels
            .checked_add(1)
            .ok_or(EngineError::Capacity)?;
        self.push(Work::Kernel {
            node,
            id: self.next_ticket,
            state,
            enforce_key,
        })?;
        self.outstanding.kernels = outstanding;
        Ok(())
    }

    fn start_publication(&mut self, node: usize, row: Arc<Answer>) -> Result<(), EngineError> {
        let outstanding = self
            .outstanding
            .publications
            .checked_add(1)
            .ok_or(EngineError::Capacity)?;
        self.push(Work::Publish(Publication {
            node,
            #[cfg(test)]
            id: self.next_ticket,
            row,
            path: 0,
            phase: PublishPhase::Width,
        }))?;
        self.outstanding.publications = outstanding;
        Ok(())
    }

    fn start_reduction(&mut self, node: usize, row: Answer) -> Result<(), EngineError> {
        if row.constraints.is_empty() {
            return self.start_publication(node, Arc::new(row));
        }
        let outstanding = self
            .outstanding
            .reductions
            .checked_add(1)
            .ok_or(EngineError::Capacity)?;
        self.push(Work::Reduce(Reduction {
            node,
            #[cfg(test)]
            id: self.next_ticket,
            state: RowReduction::new(row),
        }))?;
        self.outstanding.reductions = outstanding;
        Ok(())
    }

    fn kernel(
        &mut self,
        node: usize,
        id: u64,
        state: AnswerJob,
        enforce_key: bool,
    ) -> Result<StepEffect, EngineError> {
        match state
            .step(&mut self.plan.arena)
            .map_err(|_| EngineError::AnswerKernel)?
        {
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
                self.outstanding.kernels = self
                    .outstanding
                    .kernels
                    .checked_sub(1)
                    .ok_or(EngineError::InvalidTask)?;
                let candidate = output.is_some();
                if let Some(row) = output {
                    let key = self.tables[node].demand.key;
                    if enforce_key && !row.satisfies_ground_key(key) {
                        let restriction =
                            Answer::ground_restriction(key).map_err(|_| EngineError::Capacity)?;
                        self.start_kernel(
                            node,
                            AnswerJob::start_join(Arc::new(row), Arc::new(restriction)),
                        )?;
                    } else {
                        self.start_reduction(node, row)?;
                    }
                }
                Ok(StepEffect::KernelReady { candidate })
            }
        }
    }

    fn reduce(&mut self, reduction: Reduction) -> Result<StepEffect, EngineError> {
        let Reduction {
            node,
            #[cfg(test)]
            id,
            state,
        } = reduction;
        match state
            .step(&self.sorts, &self.plan.arena, &mut self.ground_states)
            .map_err(|_| EngineError::ConstraintKernel)?
        {
            ReductionStep::Pending(state) => {
                self.push(Work::Reduce(Reduction {
                    node,
                    #[cfg(test)]
                    id,
                    state,
                }))?;
                Ok(StepEffect::ReductionPending)
            }
            ReductionStep::Ready(row) => {
                self.outstanding.reductions = self
                    .outstanding
                    .reductions
                    .checked_sub(1)
                    .ok_or(EngineError::InvalidTask)?;
                let candidate = row.is_some();
                if let Some(answer) = row {
                    self.start_publication(node, Arc::new(answer))?;
                }
                Ok(StepEffect::ReductionReady { candidate })
            }
        }
    }

    fn register_probe(
        &mut self,
        node: usize,
        key: GroundKey,
        position: usize,
        probe: CompletionProbe,
    ) -> Result<Registration, EngineError> {
        let registration =
            self.subscribe(probe.with_call, key, Consumer::Probe { target: node })?;
        self.notify_closed_source(registration.source, node)?;
        self.tables[node].inputs = Inputs::Probe {
            input: registration.into(),
            position,
            without_calls: probe.without_calls,
        };
        Ok(registration)
    }

    fn activate(
        &mut self,
        node: usize,
        resolved: Option<usize>,
    ) -> Result<StepEffect, EngineError> {
        let Demand { instruction, key } = self
            .tables
            .get(node)
            .ok_or(EngineError::InvalidTask)?
            .demand;
        let activation = self
            .plan
            .activation(resolved.unwrap_or(instruction), key)
            .map_err(|error| match error {
                ActivationError::InvalidPlan => EngineError::InvalidPlan,
                ActivationError::Capacity => EngineError::Capacity,
            })?;
        if resolved.is_none() && matches!(activation, Activation::Join { .. }) {
            if let Some(probe) = self.plan.completion_probe(instruction, 0) {
                let registration = self.register_probe(node, key, 0, probe)?;
                return Ok(StepEffect::Activated {
                    node,
                    registrations: [Some(registration), None],
                });
            }
        }
        let registrations = match install(self, node, key, activation)? {
            Installed::Independent => [None, None],
            Installed::Forward(first, second) => {
                self.tables[node].inputs =
                    Inputs::Forward([Some(first.into()), second.map(Input::from)]);
                [Some(first), second]
            }
            Installed::Join(left, right) => {
                self.tables[node].inputs = Inputs::Join([left.into(), right.into()]);
                [Some(left), Some(right)]
            }
        };
        self.outstanding.activations = self
            .outstanding
            .activations
            .checked_sub(1)
            .ok_or(EngineError::InvalidTask)?;
        Ok(StepEffect::Activated {
            node,
            registrations,
        })
    }

    /// Walk one structural key cell or commit a completed key. Cells compare
    /// by value even when their hashes collide.
    fn publish(&mut self, mut work: Publication) -> Result<StepEffect, EngineError> {
        let table = self
            .tables
            .get_mut(work.node)
            .ok_or(EngineError::InvalidTask)?;
        let key = next_cell(
            work.row.width,
            &work.row.columns,
            &work.row.constraints,
            work.phase,
        );
        let (cell, next_phase) = match key {
            KeyStep::Cell(cell, phase) => (Some(cell), phase),
            KeyStep::Skip(phase) => (None, phase),
            KeyStep::Finish => {
                let publication = table.index.publish(
                    work.path,
                    &mut table.rows,
                    table.readers.len(),
                    work.row,
                    &mut self.outstanding,
                    work.node,
                    &mut self.pending,
                    &mut self.next_ticket,
                )?;
                let Published::Appended { row, .. } = publication else {
                    return Ok(StepEffect::Duplicate);
                };
                return Ok(StepEffect::Published(RowId {
                    node: work.node,
                    index: row,
                }));
            }
        };
        if let Some(cell) = cell {
            work.path = table.index.step(work.path, cell)?;
        }
        work.phase = next_phase;
        self.push(Work::Publish(work))?;
        Ok(StepEffect::Indexed { next_phase })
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

    fn arrive(
        &mut self,
        target: usize,
        arrived: RowId,
        arrived_left: bool,
        row: &Answer,
    ) -> Result<Arrival, EngineError> {
        let key = self
            .plan
            .join_slot(
                self.tables
                    .get(target)
                    .ok_or(EngineError::InvalidTask)?
                    .demand
                    .instruction,
            )
            .map(|slot| head_key(row, slot, &self.plan.arena));
        let table = self
            .tables
            .get_mut(target)
            .ok_or(EngineError::InvalidTask)?;
        let (own, other) = if arrived_left {
            (&mut table.left_index, &table.right_index)
        } else {
            (&mut table.right_index, &table.left_index)
        };
        let (candidates, scheduled, update) = other
            .admit(
                key,
                arrived_left,
                arrived.index,
                table.left_seen,
                table.right_seen,
            )
            .ok_or(EngineError::InvalidTask)?;
        let limit = update.opposite_limit;
        if let Some(key) = key {
            own.insert(key, arrived.index)
                .map_err(|error| match error {
                    IndexError::Invalid => EngineError::InvalidTask,
                    IndexError::Capacity => EngineError::Capacity,
                })?;
        }
        self.outstanding.pairs = self
            .outstanding
            .pairs
            .checked_add(scheduled)
            .ok_or(EngineError::Capacity)?;
        table.left_seen = update.left_seen;
        table.right_seen = update.right_seen;
        if scheduled > 0 {
            self.push(Work::Join(JoinWork {
                target,
                arrived,
                arrived_left,
                opposite_limit: limit,
                candidates,
                remaining: scheduled,
            }))?;
        }
        Ok(Arrival {
            opposite_limit: limit,
            scheduled_pairs: scheduled,
        })
    }

    fn consume(&mut self, source: usize, reader_id: usize) -> Result<StepEffect, EngineError> {
        let table = self
            .tables
            .get_mut(source)
            .ok_or(EngineError::InvalidTask)?;
        let delivered = consume_payload(
            &mut table.readers,
            &table.rows,
            reader_id,
            self.outstanding.deliveries,
        )?;
        let position = delivered.consumed.position;
        self.outstanding.deliveries = delivered.consumed.debt;
        let arrival = relay(self, source, reader_id, delivered)?;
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

    fn join(&mut self, mut work: JoinWork) -> Result<StepEffect, EngineError> {
        let table = self
            .tables
            .get(work.target)
            .ok_or(EngineError::InvalidTask)?;
        let Inputs::Join([left, right]) = table.inputs else {
            return Err(EngineError::InvalidTask);
        };
        let (left, right) = (left.source, right.source);
        let (expected, other, index) = if work.arrived_left {
            (left, right, &table.right_index)
        } else {
            (right, left, &table.left_index)
        };
        if work.arrived.node != expected {
            return Err(EngineError::InvalidTask);
        }
        let next = index
            .next(&mut work.candidates)
            .ok_or(EngineError::InvalidTask)?;
        if next >= work.opposite_limit {
            return Err(EngineError::InvalidTask);
        }
        let previous = RowId {
            node: other,
            index: next,
        };
        let (left, right) = if work.arrived_left {
            (work.arrived, previous)
        } else {
            (previous, work.arrived)
        };
        let lhs = Arc::clone(self.answer(left).ok_or(EngineError::InvalidTask)?);
        let rhs = Arc::clone(self.answer(right).ok_or(EngineError::InvalidTask)?);
        work.remaining = work
            .remaining
            .checked_sub(1)
            .ok_or(EngineError::InvalidTask)?;
        if work.candidates.is_empty() != (work.remaining == 0) {
            return Err(EngineError::InvalidTask);
        }
        self.outstanding.pairs = self
            .outstanding
            .pairs
            .checked_sub(1)
            .ok_or(EngineError::InvalidTask)?;
        let target = work.target;
        self.start_kernel(target, AnswerJob::start_join(lhs, rhs))?;
        if work.remaining > 0 {
            self.push(Work::Join(work))?;
        }
        Ok(StepEffect::Joined {
            target,
            left,
            right,
        })
    }

    fn dispatch(&mut self, work: Work) -> Result<StepEffect, EngineError> {
        match work {
            Work::Agenda(task) => match task {
                TaskTag::Activate { node } => self.activate(node, None),
                TaskTag::ResumeActivation { node, instruction } => {
                    self.activate(node, Some(instruction))
                }
                TaskTag::Wake {
                    source,
                    next,
                    limit,
                } => self.wake(source, next, limit),
                TaskTag::Consume { source, reader } => self.consume(source, reader),
                TaskTag::CloseReaders {
                    source,
                    next,
                    limit,
                } => self.close_readers(source, next, limit),
                TaskTag::Closure => self.service_closure(),
                TaskTag::CheckClose { node } => {
                    self.try_close(node)?;
                    Ok(StepEffect::NotifiedClose)
                }
                TaskTag::BuildCompletion => self.build_completion(),
                TaskTag::CopyCompletion { node } => self.copy_completion(node),
                #[cfg(test)]
                TaskTag::Publish { .. }
                | TaskTag::Kernel { .. }
                | TaskTag::Reduce { .. }
                | TaskTag::Join { .. } => Err(EngineError::InvalidTask),
            },
            Work::Publish(publication) => self.publish(publication),
            Work::Kernel {
                node,
                id,
                state,
                enforce_key,
            } => self.kernel(node, id, state, enforce_key),
            Work::Reduce(reduction) => self.reduce(reduction),
            Work::Join(work) => self.join(work),
        }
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
                .filter(|entry| matches!(entry.work, Work::Agenda(TaskTag::Closure)))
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
        drain(&mut engine);
        let mut variants: Vec<_> = engine
            .tables
            .iter()
            .filter(|table| table.demand.instruction == body)
            .map(|table| {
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
        let row_work = engine.tables[root].row_work;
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
        assert_eq!(engine.tables[root].row_work, row_work);
        assert_eq!(engine.pending.len(), pending);
        assert_eq!(engine.next_ticket, u64::MAX);
    }

    #[test]
    fn sealing_requires_a_ticket_for_the_reader_notice() {
        let mut engine = engine(vec![Instruction::Unit], 0, Arena::new());
        let root = engine.root.unwrap();
        engine
            .subscribe(0, GroundKey::default(), Consumer::Forward { target: root })
            .unwrap();
        let pending = engine.pending.len();
        engine.next_ticket = u64::MAX;

        assert_eq!(engine.seal_table(root), Err(EngineError::Capacity));
        assert!(!engine.tables[root].closed);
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
        engine.tables[engine.root.unwrap()].closed = false;
        assert_eq!(
            engine.advance(1).status,
            EngineStatus::Failed(EngineError::UnscheduledWork)
        );
    }
}
