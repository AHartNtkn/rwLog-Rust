//! The single agenda and shared demand tables for compiled rwLog plans.

use crate::join_index::{Candidates, HeadIndex, HeadKey, IndexError};
use crate::row_constraints::{ReductionStep, RowReduction};
use crate::validation::PreparedSorts;
use rwlog_agenda::advance::{advance, Service};
use rwlog_agenda::delivery::{
    commit_publication, consume_reader, register, wake_reader, DeliveryError,
    Publication as Published, Reader,
};
use rwlog_agenda::queue::{dispatch as dispatch_front, schedule, Dispatched, Ticketed};
use rwlog_agenda::{classify, Lifecycle, Outstanding};
use rwlog_answers::{Answer, AnswerFamily, AnswerJob, JobStep};
use rwlog_graph::demand::{into_call, into_hidden_body};
use rwlog_graph::{Arena, GroundKey, Instruction, Plan};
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
pub enum Consumer {
    Forward {
        target: usize,
    },
    Transport {
        target: usize,
        left: usize,
        right: usize,
    },
    Hide {
        target: usize,
        count: usize,
    },
    JoinLeft {
        target: usize,
    },
    JoinRight {
        target: usize,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Registration {
    pub source: usize,
    pub reader: usize,
    pub consumer: Consumer,
    pub retained: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum PublishPhase {
    Width,
    Column(usize),
    Constraint(usize),
    Finish,
}

/// Exact parameters of a popped agenda entry. A publication entry retains
/// the same immutable candidate as the actual dispatch.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum TaskTag {
    Activate {
        node: usize,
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

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum KeyCell {
    Width(usize),
    Column(usize, TermId),
    Constraint(TermId),
}

#[derive(Default)]
struct IndexNode {
    next: HashMap<KeyCell, usize>,
    row: Option<usize>,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct Demand {
    instruction: usize,
    key: GroundKey,
}

struct Table {
    demand: Demand,
    inputs: Option<[usize; 2]>,
    rows: AnswerFamily,
    index: Vec<IndexNode>,
    readers: Vec<Reader<Consumer>>,
    left_seen: usize,
    right_seen: usize,
    left_index: HeadIndex,
    right_index: HeadIndex,
}

impl Table {
    fn new(demand: Demand) -> Self {
        Self {
            demand,
            inputs: None,
            rows: Vec::new(),
            index: vec![IndexNode::default()],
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
    root: Option<usize>,
    table_ids: HashMap<Demand, usize>,
    tables: Vec<Table>,
    pending: VecDeque<Ticketed<Work>>,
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
        self.pump().map(|_| ())
    }

    fn status(&self) -> Self::Status {
        Engine::status(self)
    }
}

impl Engine {
    pub(crate) fn new(plan: Plan, sorts: PreparedSorts) -> Self {
        let root = plan.root;
        let mut engine = Self {
            plan,
            sorts,
            root: None,
            table_ids: HashMap::new(),
            tables: Vec::new(),
            pending: VecDeque::new(),
            first_ticket: 0,
            next_ticket: 0,
            outstanding: Outstanding::default(),
            failure: None,
        };
        match engine.demand(root, GroundKey::default()) {
            Ok(table) => engine.root = Some(table),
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
        match classify(queued, self.outstanding, self.failure.is_some()) {
            Lifecycle::Failed => {
                EngineStatus::Failed(self.failure.unwrap_or(EngineError::InvalidTask))
            }
            Lifecycle::Pending if self.first_ticket < self.next_ticket => EngineStatus::Pending,
            Lifecycle::Complete if self.first_ticket == self.next_ticket => EngineStatus::Complete,
            _ => EngineStatus::Failed(EngineError::UnscheduledWork),
        }
    }

    fn pump(&mut self) -> Option<StepEffect> {
        if self.failure.is_some() {
            return None;
        }
        let result = match dispatch_front(&mut self.pending, self.first_ticket, self.next_ticket) {
            Dispatched::Idle => return None,
            Dispatched::Invalid => Err(EngineError::InvalidTask),
            Dispatched::Ready { next, work } => {
                self.first_ticket = next;
                self.dispatch(work)
            }
        };
        let effect = match result {
            Ok(effect) => effect,
            Err(error) => {
                self.failure = Some(error);
                StepEffect::Failed(error)
            }
        };
        Some(effect)
    }

    /// Observe the exact transition of the same pump that `advance` uses.
    #[cfg(test)]
    pub(crate) fn step(&mut self) -> Option<StepRecord> {
        let head = self.pending.front()?;
        let ticket = head.ticket;
        let task = head.work.tag();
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

    /// Run at most `work` agenda entries, saving the exact current cursors.
    pub fn advance(&mut self, work: usize) -> Advance {
        let report = advance(self, work);
        Advance {
            status: report.status,
            spent: report.spent,
            emitted: report.first..report.end,
        }
    }

    fn push(&mut self, work: Work) -> Result<(), EngineError> {
        self.next_ticket =
            schedule(&mut self.pending, self.next_ticket, work).ok_or(EngineError::Capacity)?;
        Ok(())
    }

    fn enqueue(&mut self, work: TaskTag) -> Result<(), EngineError> {
        self.push(Work::Agenda(work))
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
        let demand = Demand { instruction, key };
        if let Some(&table) = self.table_ids.get(&demand) {
            return Ok(table);
        }
        let activations = self
            .outstanding
            .activations
            .checked_add(1)
            .ok_or(EngineError::Capacity)?;
        self.tables
            .try_reserve(1)
            .map_err(|_| EngineError::Capacity)?;
        self.table_ids
            .try_reserve(1)
            .map_err(|_| EngineError::Capacity)?;
        let table = self.tables.len();
        self.table_ids.insert(demand, table);
        self.tables.push(Table::new(demand));
        self.outstanding.activations = activations;
        self.enqueue(TaskTag::Activate { node: table })?;
        Ok(table)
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
        let registered = register(
            &mut table.readers,
            retained,
            consumer,
            self.outstanding.deliveries,
        )?;
        self.outstanding.deliveries = registered.debt;
        if registered.queued {
            self.enqueue(TaskTag::Consume {
                source,
                reader: registered.reader,
            })?;
        }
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
        self.outstanding.kernels = self
            .outstanding
            .kernels
            .checked_add(1)
            .ok_or(EngineError::Capacity)?;
        self.push(Work::Kernel {
            node,
            id: self.next_ticket,
            state,
            enforce_key,
        })
    }

    fn start_publication(&mut self, node: usize, row: Arc<Answer>) -> Result<(), EngineError> {
        self.outstanding.publications = self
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
        }))
    }

    fn start_reduction(&mut self, node: usize, row: Answer) -> Result<(), EngineError> {
        if row.constraints.is_empty() {
            return self.start_publication(node, Arc::new(row));
        }
        self.outstanding.reductions = self
            .outstanding
            .reductions
            .checked_add(1)
            .ok_or(EngineError::Capacity)?;
        self.push(Work::Reduce(Reduction {
            node,
            #[cfg(test)]
            id: self.next_ticket,
            state: RowReduction::new(row),
        }))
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
                    if enforce_key {
                        let key = self.tables[node].demand.key;
                        self.start_kernel(
                            node,
                            AnswerJob::start_join(Arc::new(row), Arc::new(Self::key_answer(key))),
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
            .step(&self.sorts, &self.plan.arena)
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

    fn key_answer(key: GroundKey) -> Answer {
        Answer {
            width: 0,
            visible_width: 0,
            columns: key.bindings().collect(),
            constraints: Vec::new(),
        }
    }

    fn activate(&mut self, node: usize) -> Result<StepEffect, EngineError> {
        let mut registrations = [None; 2];
        let Demand { instruction, key } = self
            .tables
            .get(node)
            .ok_or(EngineError::InvalidTask)?
            .demand;
        if self.plan.can_activate(instruction, key) {
            registrations = self.activate_instruction(node, instruction, key)?;
        }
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

    fn activate_instruction(
        &mut self,
        node: usize,
        pc: usize,
        key: GroundKey,
    ) -> Result<[Option<Registration>; 2], EngineError> {
        let instruction = self
            .plan
            .nodes
            .get(pc)
            .copied()
            .ok_or(EngineError::InvalidPlan)?;
        let mut registrations = [None; 2];
        match instruction {
            Instruction::Empty => {}
            Instruction::Unit => self.start_reduction(node, Self::key_answer(key))?,
            Instruction::Equation(left, right) => {
                self.start_restricted_kernel(node, AnswerJob::start_equation(left, right))?
            }
            Instruction::Domain(term) => {
                self.start_restricted_kernel(node, AnswerJob::start_domain(term))?
            }
            Instruction::Call {
                target,
                left,
                right,
            } => {
                registrations[0] = Some(self.subscribe(
                    target,
                    into_call(key, left, right),
                    Consumer::Transport {
                        target: node,
                        left,
                        right,
                    },
                )?);
            }
            Instruction::Choice { left, right } => {
                if left >= pc || right >= pc {
                    return Err(EngineError::InvalidPlan);
                }
                registrations[0] =
                    Some(self.subscribe(left, key, Consumer::Forward { target: node })?);
                registrations[1] =
                    Some(self.subscribe(right, key, Consumer::Forward { target: node })?);
            }
            Instruction::Both { left, right } => {
                if left >= pc || right >= pc {
                    return Err(EngineError::InvalidPlan);
                }
                if let Some((left_key, right_key)) = self.plan.demands_for_pair(left, right, key) {
                    let lhs =
                        self.subscribe(left, left_key, Consumer::JoinLeft { target: node })?;
                    let rhs =
                        self.subscribe(right, right_key, Consumer::JoinRight { target: node })?;
                    self.tables[node].inputs = Some([lhs.source, rhs.source]);
                    registrations = [Some(lhs), Some(rhs)];
                }
            }
            Instruction::Hide { count, body } => {
                if body >= pc {
                    return Err(EngineError::InvalidPlan);
                }
                let body_key = into_hidden_body(key, count).ok_or(EngineError::Capacity)?;
                registrations[0] = Some(self.subscribe(
                    body,
                    body_key,
                    Consumer::Hide {
                        target: node,
                        count,
                    },
                )?);
            }
        }
        Ok(registrations)
    }

    /// Walk one structural key cell or commit a completed key. Cells compare
    /// by value even when their hashes collide.
    fn publish(&mut self, mut work: Publication) -> Result<StepEffect, EngineError> {
        let table = self
            .tables
            .get_mut(work.node)
            .ok_or(EngineError::InvalidTask)?;
        let (cell, next_phase) = match work.phase {
            PublishPhase::Width => (
                Some(KeyCell::Width(work.row.width)),
                PublishPhase::Column(0),
            ),
            PublishPhase::Column(index) => match work.row.columns.get(index).copied() {
                Some((column, term)) => (
                    Some(KeyCell::Column(column, term)),
                    PublishPhase::Column(index + 1),
                ),
                None => (None, PublishPhase::Constraint(0)),
            },
            PublishPhase::Constraint(index) => match work.row.constraints.get(index).copied() {
                Some(term) => (
                    Some(KeyCell::Constraint(term)),
                    PublishPhase::Constraint(index + 1),
                ),
                None => (None, PublishPhase::Finish),
            },
            PublishPhase::Finish => {
                let leaf = table
                    .index
                    .get_mut(work.path)
                    .ok_or(EngineError::InvalidTask)?;
                let committed = commit_publication(
                    &mut table.rows,
                    &mut leaf.row,
                    table.readers.len(),
                    work.row,
                    self.outstanding,
                )?;
                self.outstanding = committed.updated;
                let Published::Appended { row, readers } = committed.publication else {
                    return Ok(StepEffect::Duplicate);
                };
                if readers > 0 {
                    self.enqueue(TaskTag::Wake {
                        source: work.node,
                        next: 0,
                        limit: readers,
                    })?;
                }
                return Ok(StepEffect::Published(RowId {
                    node: work.node,
                    index: row,
                }));
            }
        };
        if let Some(cell) = cell {
            let parent = table.index.get(work.path).ok_or(EngineError::InvalidTask)?;
            work.path = if let Some(next) = parent.next.get(&cell) {
                *next
            } else {
                let next = table.index.len();
                table.index.push(IndexNode::default());
                table.index[work.path].next.insert(cell, next);
                next
            };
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
        let outcome = wake_reader(&mut table.readers, table.rows.len(), next, limit)?;
        if outcome.armed {
            self.enqueue(TaskTag::Consume {
                source,
                reader: next,
            })?;
        }
        if let Some(after) = outcome.successor {
            self.enqueue(TaskTag::Wake {
                source,
                next: after,
                limit,
            })?;
        }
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
    ) -> Result<(usize, usize), EngineError> {
        let key = self
            .plan
            .join_slot(
                self.tables
                    .get(target)
                    .ok_or(EngineError::InvalidTask)?
                    .demand
                    .instruction,
            )
            .map(|slot| HeadKey::of(row, slot, &self.plan.arena));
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
        Ok((limit, scheduled))
    }

    fn consume(&mut self, source: usize, reader_id: usize) -> Result<StepEffect, EngineError> {
        let table = self
            .tables
            .get_mut(source)
            .ok_or(EngineError::InvalidTask)?;
        let outcome = consume_reader(
            &mut table.readers,
            table.rows.len(),
            reader_id,
            self.outstanding.deliveries,
        )?;
        let position = outcome.position;
        let consumer = table.readers[reader_id].route;
        let row = Arc::clone(&table.rows[position.row]);
        self.outstanding.deliveries = outcome.debt;
        let id = RowId {
            node: source,
            index: position.row,
        };
        let arrival = match consumer {
            Consumer::Forward { target } => {
                self.start_publication(target, row)?;
                None
            }
            Consumer::Transport {
                target,
                left,
                right,
            } => {
                self.start_restricted_kernel(target, AnswerJob::start_transport(row, left, right))?;
                None
            }
            Consumer::Hide { target, count } => {
                self.start_kernel(target, AnswerJob::start_hide_prefix(row, count))?;
                None
            }
            Consumer::JoinLeft { target } => Some(self.arrive(target, id, true, &row)?),
            Consumer::JoinRight { target } => Some(self.arrive(target, id, false, &row)?),
        };
        if position.more {
            self.enqueue(TaskTag::Consume {
                source,
                reader: reader_id,
            })?;
        }
        Ok(StepEffect::Consumed {
            row: id,
            reader: reader_id,
            next: position.next,
            opposite_limit: arrival.map(|(limit, _)| limit),
            scheduled_pairs: arrival.map_or(0, |(_, scheduled)| scheduled),
        })
    }

    fn join(&mut self, mut work: JoinWork) -> Result<StepEffect, EngineError> {
        let table = self
            .tables
            .get(work.target)
            .ok_or(EngineError::InvalidTask)?;
        let [left, right] = table.inputs.ok_or(EngineError::InvalidTask)?;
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
                TaskTag::Activate { node } => self.activate(node),
                TaskTag::Wake {
                    source,
                    next,
                    limit,
                } => self.wake(source, next, limit),
                TaskTag::Consume { source, reader } => self.consume(source, reader),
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
    use rwlog_graph::{Expr, SourceProgram};
    use rwlog_term::Node;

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
                    let l = HeadKey::of(l, 0, engine.arena());
                    let r = HeadKey::of(r, 0, engine.arena());
                    assert!(l == HeadKey::Open || r == HeadKey::Open || l == r);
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
    fn quiescence_with_missing_obligations_fails_closed() {
        let mut engine = engine(vec![Instruction::Empty], 0, Arena::new());
        assert_eq!(engine.advance(1).status, EngineStatus::Complete);
        engine.outstanding.deliveries = 1;
        assert_eq!(
            engine.status(),
            EngineStatus::Failed(EngineError::UnscheduledWork)
        );
    }
}
