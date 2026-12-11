//! The single agenda and shared demand tables for compiled rwLog plans.

use crate::join_index::{Candidates, HeadIndex, HeadKey};
use crate::validation::{ConstraintJob, ConstraintStep, PreparedSorts};
use rwlog_agenda::{
    classify, consume_cursor, dispatch_ticket, join_prefix, resume_prefix, Lifecycle, Outstanding,
};
use rwlog_answers::{Answer, AnswerFamily, AnswerJob, JobStep};
use rwlog_graph::{Arena, Instruction, Plan};
use rwlog_term::TermId;
use std::collections::{hash_map::Entry, HashMap, VecDeque};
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

#[derive(Clone, Copy)]
struct Reader {
    consumer: Consumer,
    next: usize,
    queued: bool,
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

struct Table {
    rows: AnswerFamily,
    index: Vec<IndexNode>,
    readers: Vec<Reader>,
    left_seen: usize,
    right_seen: usize,
    left_index: HeadIndex,
    right_index: HeadIndex,
}

impl Default for Table {
    fn default() -> Self {
        Self {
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
    width: usize,
    columns: Vec<(usize, TermId)>,
    remaining: std::vec::IntoIter<TermId>,
    retained: Vec<TermId>,
    current: Option<(TermId, ConstraintJob)>,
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

struct Pending {
    ticket: u64,
    work: Work,
}

/// One arena and one parameterized table per demanded instruction index.
/// The engine does not clone the program, its arena, or accumulated tables.
pub struct Engine {
    plan: Plan,
    sorts: PreparedSorts,
    tables: HashMap<usize, Table>,
    pending: VecDeque<Pending>,
    first_ticket: u64,
    next_ticket: u64,
    outstanding: Outstanding,
    failure: Option<EngineError>,
}

impl Engine {
    pub(crate) fn new(plan: Plan, sorts: PreparedSorts) -> Self {
        let root = plan.root;
        let mut engine = Self {
            plan,
            sorts,
            tables: HashMap::new(),
            pending: VecDeque::new(),
            first_ticket: 0,
            next_ticket: 0,
            outstanding: Outstanding::default(),
            failure: None,
        };
        if let Err(error) = engine.demand(root) {
            engine.failure = Some(error);
        }
        engine
    }

    pub fn arena(&self) -> &Arena {
        &self.plan.arena
    }

    pub fn answers(&self) -> &[Arc<Answer>] {
        self.rows(self.plan.root)
    }

    pub fn rows(&self, node: usize) -> &[Arc<Answer>] {
        self.tables
            .get(&node)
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
        let Pending { ticket, work } = self.pending.pop_front()?;
        let result = match dispatch_ticket(self.first_ticket, self.next_ticket, ticket) {
            Some(next) => {
                self.first_ticket = next;
                self.dispatch(work)
            }
            None => Err(EngineError::InvalidTask),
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
        let first = self.answers().len();
        let mut spent = 0;
        while spent < work && self.pump().is_some() {
            spent += 1;
        }
        Advance {
            status: self.status(),
            spent,
            emitted: first..self.answers().len(),
        }
    }

    fn push(&mut self, work: Work) -> Result<(), EngineError> {
        let ticket = self.next_ticket;
        self.next_ticket = ticket.checked_add(1).ok_or(EngineError::Capacity)?;
        self.pending.push_back(Pending { ticket, work });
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

    fn demand(&mut self, node: usize) -> Result<(), EngineError> {
        self.check_node(node)?;
        if let Entry::Vacant(entry) = self.tables.entry(node) {
            let activations = self
                .outstanding
                .activations
                .checked_add(1)
                .ok_or(EngineError::Capacity)?;
            entry.insert(Table::default());
            self.outstanding.activations = activations;
            self.enqueue(TaskTag::Activate { node })?;
        }
        Ok(())
    }

    fn subscribe(
        &mut self,
        source: usize,
        consumer: Consumer,
    ) -> Result<Registration, EngineError> {
        self.demand(source)?;
        let table = self
            .tables
            .get_mut(&source)
            .ok_or(EngineError::InvalidTask)?;
        let reader = table.readers.len();
        let retained = table.rows.len();
        let queued = retained > 0;
        self.outstanding.deliveries = self
            .outstanding
            .deliveries
            .checked_add(retained)
            .ok_or(EngineError::Capacity)?;
        table.readers.push(Reader {
            consumer,
            next: 0,
            queued,
        });
        if queued {
            self.enqueue(TaskTag::Consume { source, reader })?;
        }
        Ok(Registration {
            source,
            reader,
            consumer,
            retained,
        })
    }

    fn start_kernel(&mut self, node: usize, state: AnswerJob) -> Result<(), EngineError> {
        self.outstanding.kernels = self
            .outstanding
            .kernels
            .checked_add(1)
            .ok_or(EngineError::Capacity)?;
        self.push(Work::Kernel {
            node,
            id: self.next_ticket,
            state,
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
            width: row.width,
            columns: row.columns,
            remaining: row.constraints.into_iter(),
            retained: Vec::new(),
            current: None,
        }))
    }

    fn kernel(
        &mut self,
        node: usize,
        id: u64,
        state: AnswerJob,
    ) -> Result<StepEffect, EngineError> {
        match state
            .step(&mut self.plan.arena)
            .map_err(|_| EngineError::AnswerKernel)?
        {
            JobStep::Pending(state) => {
                self.push(Work::Kernel { node, id, state })?;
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
                    self.start_reduction(node, row)?;
                }
                Ok(StepEffect::KernelReady { candidate })
            }
        }
    }

    fn reduce(&mut self, mut reduction: Reduction) -> Result<StepEffect, EngineError> {
        if let Some((term, mut job)) = reduction.current.take() {
            let mut allowance = 1;
            let status = job
                .advance(&self.sorts, &self.plan.arena, &mut allowance)
                .map_err(|_| EngineError::ConstraintKernel)?;
            match status {
                ConstraintStep::Pending => reduction.current = Some((term, job)),
                ConstraintStep::Residual => reduction.retained.push(term),
                ConstraintStep::Holds(true) => {}
                ConstraintStep::Holds(false) => {
                    self.outstanding.reductions = self
                        .outstanding
                        .reductions
                        .checked_sub(1)
                        .ok_or(EngineError::InvalidTask)?;
                    return Ok(StepEffect::ReductionReady { candidate: false });
                }
            }
        } else if let Some(term) = reduction.remaining.next() {
            reduction.current = Some((term, self.sorts.start_constraint(term)));
        } else {
            self.outstanding.reductions = self
                .outstanding
                .reductions
                .checked_sub(1)
                .ok_or(EngineError::InvalidTask)?;
            self.start_publication(
                reduction.node,
                Arc::new(Answer {
                    width: reduction.width,
                    columns: reduction.columns,
                    constraints: reduction.retained,
                }),
            )?;
            return Ok(StepEffect::ReductionReady { candidate: true });
        }
        self.push(Work::Reduce(reduction))?;
        Ok(StepEffect::ReductionPending)
    }

    fn activate(&mut self, node: usize) -> Result<StepEffect, EngineError> {
        let instruction = self
            .plan
            .nodes
            .get(node)
            .cloned()
            .ok_or(EngineError::InvalidPlan)?;
        let mut registrations = [None; 2];
        match instruction {
            Instruction::Empty => {}
            Instruction::Unit => self.start_reduction(node, Answer::unit())?,
            Instruction::Equation(left, right) => {
                self.start_kernel(node, AnswerJob::start_equation(left, right))?
            }
            Instruction::Domain(term) => self.start_kernel(node, AnswerJob::start_domain(term))?,
            Instruction::Call {
                target,
                left,
                right,
            } => {
                registrations[0] = Some(self.subscribe(
                    target,
                    Consumer::Transport {
                        target: node,
                        left,
                        right,
                    },
                )?);
            }
            Instruction::Choice { left, right } => {
                if left >= node || right >= node {
                    return Err(EngineError::InvalidPlan);
                }
                registrations[0] = Some(self.subscribe(left, Consumer::Forward { target: node })?);
                registrations[1] = Some(self.subscribe(right, Consumer::Forward { target: node })?);
            }
            Instruction::Both { left, right } => {
                if left >= node || right >= node {
                    return Err(EngineError::InvalidPlan);
                }
                registrations[0] = Some(self.subscribe(left, Consumer::JoinLeft { target: node })?);
                registrations[1] =
                    Some(self.subscribe(right, Consumer::JoinRight { target: node })?);
            }
            Instruction::Hide { count, body } => {
                if body >= node {
                    return Err(EngineError::InvalidPlan);
                }
                registrations[0] = Some(self.subscribe(
                    body,
                    Consumer::Hide {
                        target: node,
                        count,
                    },
                )?);
            }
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

    /// Walk one structural key cell or commit a completed key. Cells compare
    /// by value even when their hashes collide.
    fn publish(&mut self, mut work: Publication) -> Result<StepEffect, EngineError> {
        let table = self
            .tables
            .get_mut(&work.node)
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
                self.outstanding.publications = self
                    .outstanding
                    .publications
                    .checked_sub(1)
                    .ok_or(EngineError::InvalidTask)?;
                let leaf = table
                    .index
                    .get_mut(work.path)
                    .ok_or(EngineError::InvalidTask)?;
                if leaf.row.is_some() {
                    return Ok(StepEffect::Duplicate);
                }
                let limit = table.readers.len();
                self.outstanding.deliveries = self
                    .outstanding
                    .deliveries
                    .checked_add(limit)
                    .ok_or(EngineError::Capacity)?;
                let index = table.rows.len();
                leaf.row = Some(index);
                table.rows.push(work.row);
                if limit > 0 {
                    self.enqueue(TaskTag::Wake {
                        source: work.node,
                        next: 0,
                        limit,
                    })?;
                }
                return Ok(StepEffect::Published(RowId {
                    node: work.node,
                    index,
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
            .get_mut(&source)
            .ok_or(EngineError::InvalidTask)?;
        if next >= limit || limit > table.readers.len() {
            return Err(EngineError::InvalidTask);
        }
        let reader = &mut table.readers[next];
        let armed = !reader.queued && reader.next < table.rows.len();
        if armed {
            reader.queued = true;
            self.enqueue(TaskTag::Consume {
                source,
                reader: next,
            })?;
        }
        if let Some(after) = resume_prefix(next, limit) {
            self.enqueue(TaskTag::Wake {
                source,
                next: after,
                limit,
            })?;
        }
        Ok(StepEffect::Woke { armed })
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
            .join_slot(target)
            .map(|slot| HeadKey::of(row, slot, &self.plan.arena));
        let table = self
            .tables
            .get_mut(&target)
            .ok_or(EngineError::InvalidTask)?;
        let update = join_prefix(
            arrived_left,
            arrived.index,
            table.left_seen,
            table.right_seen,
        )
        .ok_or(EngineError::InvalidTask)?;
        let limit = update.opposite_limit;
        let (own, other) = if arrived_left {
            (&mut table.left_index, &table.right_index)
        } else {
            (&mut table.right_index, &table.left_index)
        };
        let candidates = match key {
            Some(key) => {
                let retained = other.candidates(key, limit);
                own.insert(key, arrived.index)
                    .map_err(|_| EngineError::Capacity)?;
                retained
            }
            None => Candidates::All(0..limit),
        };
        let scheduled = match &candidates {
            Candidates::All(rows) => rows.len(),
            Candidates::Matching { same, open, .. } => same
                .len()
                .checked_add(open.len())
                .ok_or(EngineError::Capacity)?,
        };
        if scheduled > limit {
            return Err(EngineError::InvalidTask);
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
            .get_mut(&source)
            .ok_or(EngineError::InvalidTask)?;
        let reader = table
            .readers
            .get_mut(reader_id)
            .ok_or(EngineError::InvalidTask)?;
        if !reader.queued {
            return Err(EngineError::InvalidTask);
        }
        let position =
            consume_cursor(reader.next, table.rows.len()).ok_or(EngineError::InvalidTask)?;
        let row = Arc::clone(&table.rows[position.row]);
        let consumer = reader.consumer;
        reader.next = position.next;
        reader.queued = position.more;
        self.outstanding.deliveries = self
            .outstanding
            .deliveries
            .checked_sub(1)
            .ok_or(EngineError::InvalidTask)?;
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
                self.start_kernel(target, AnswerJob::start_transport(row, left, right))?;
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
        let Some(Instruction::Both { left, right }) = self.plan.nodes.get(work.target).copied()
        else {
            return Err(EngineError::InvalidTask);
        };
        let table = self
            .tables
            .get(&work.target)
            .ok_or(EngineError::InvalidTask)?;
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
            Work::Kernel { node, id, state } => self.kernel(node, id, state),
            Work::Reduce(reduction) => self.reduce(reduction),
            Work::Join(work) => self.join(work),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::validation::{validate, ValidationBudget};
    use rwlog_graph::{Expr, SourceProgram};
    use rwlog_term::Node;

    fn engine(nodes: Vec<Instruction>, root: usize, arena: Arena) -> Engine {
        let sorts = validate(
            &SourceProgram::default(),
            &Expr::Zero,
            ValidationBudget::default(),
        )
        .unwrap();
        let mut plan = Plan::compile(SourceProgram::default(), Expr::Zero);
        plan.nodes = nodes;
        plan.root = root;
        plan.arena = arena;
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
                registrations: [
                    Some(Registration {
                        source: 1,
                        retained: 1,
                        ..
                    }),
                    _
                ],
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
        let steps = drain(&mut engine);
        let mut pairs: Vec<_> = steps
            .iter()
            .filter_map(|step| match step.effect {
                StepEffect::Joined {
                    target: 4,
                    left,
                    right,
                    ..
                } => Some((left.index, right.index)),
                _ => None,
            })
            .collect();
        pairs.sort_unstable();
        assert_eq!(pairs, vec![(0, 0), (0, 1), (1, 0), (1, 1)]);
        assert_eq!(engine.answers().len(), 2);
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
        let sorts = validate(&program, &query, ValidationBudget::default()).unwrap();
        let plan = Plan::compile(program, query);
        let root = plan.root;
        assert_eq!(plan.join_slot(root), Some(0));
        let mut engine = Engine::new(plan, sorts);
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
