//! One checked source for protected service and relational execution.

mod source_tape;
mod validation;

pub use rwlog_graph::{
    Expr, SourceProgram, SourceSortCase, SourceSortDef, SourceSortDefault, SourceTerm, Span,
    SymbolId,
};
pub use rwlog_term::{Node, TermId};
pub use validation::{ValidationBudget, ValidationError};

use rwlog_certificate::answer::SpanReadout;
use rwlog_certificate::gate::{AdmittedSource, Status};
pub use rwlog_driver::family::{Cell, Term as SourceNode};
use rwlog_driver::runtime::{Published, Runtime as Driver};
use rwlog_driver::Entry;
mod ports;
use ports::Execution;

struct PlanTape(AdmittedSource);

impl rwlog_relational::planner::Source for PlanTape {
    fn record(&self, position: usize) -> Option<rwlog_relational::planner::Record> {
        self.0.protected().plan_record(position)
    }
}

impl rwlog_relational::demand::Patterns for PlanTape {
    fn terms(&self) -> &[rwlog_family::Record] {
        &self.0.scope().input.terms
    }
    fn guards(&self) -> &[usize] {
        &self.0.scope().input.guards
    }

    fn inhabited(&self, origin: usize) -> Option<bool> {
        use rwlog_certificate::ground::{seed, Seed};
        match seed(self.0.scope(), origin) {
            Seed::Unsupported => None,
            Seed::Empty => Some(false),
            Seed::Pair(_, _) => Some(true),
        }
    }
}

impl rwlog_driver::closure::Extent for PlanTape {
    fn nodes(&self) -> usize {
        self.0.scope().input.instructions.len()
    }
}

impl rwlog_driver::family::Source for PlanTape {
    fn record(&self, position: usize) -> Option<rwlog_driver::family::Record> {
        self.0.protected().plan_record(position)
    }

    fn terms(&self) -> &[SourceNode] {
        &self.0.scope().input.terms
    }

    fn ground(&self) -> &[bool] {
        &self.0.scope().input.term_ground
    }
}

impl rwlog_driver::Counters<rwlog_certificate::gate::Advance> for PlanTape {
    fn counters(&self, report: &rwlog_certificate::gate::Advance) -> (usize, usize, usize) {
        (report.spent, report.first, report.end)
    }
}

impl rwlog_driver::Protected for PlanTape {
    type Report = rwlog_certificate::gate::Advance;

    fn root(&self) -> usize {
        self.0.scope().input.root
    }

    fn advance(&mut self, work: usize, available: bool) -> Self::Report {
        self.0.protected_mut().advance(work, available)
    }

    fn slots(report: &Self::Report) -> usize {
        report.graph_slots
    }
}

impl rwlog_driver::Relational<PlanTape> for Execution {
    fn new(root: usize) -> Self {
        Execution::new(root)
    }

    fn available(&self) -> bool {
        Execution::available(self)
    }

    fn advance(&mut self, source: &PlanTape, slots: usize) -> (usize, usize) {
        Execution::advance(self, source, slots)
    }
}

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
    /// Number of service slots consumed by this call.
    pub spent: usize,
    /// Slots reserved for relational planning and execution.
    pub graph_work: usize,
    /// Distinct candidate labels tested at variable frontiers in this call.
    pub join_probes: usize,
    /// Previously opened separator demands reused in this call.
    pub separator_reuses: usize,
    /// The answer range published by this call.
    pub emitted: std::ops::Range<u128>,
}

/// The public source cursor and its stable answer readout.
pub struct Query {
    driver: Driver<PlanTape, Execution>,
    symbols: Vec<String>,
}

/// Start both evaluators over the same validated source DAG.
pub fn start(
    program: SourceProgram,
    query: Expr,
    validation_budget: ValidationBudget,
) -> Result<Query, ValidationError> {
    let result = (|| {
        let structure = validation::validate_structure(&program, &query)?;
        let (checked, symbols) =
            source_tape::start(&program, &query, structure, validation_budget)?;
        Ok(Query {
            driver: Driver::start(PlanTape(checked)),
            symbols,
        })
    })();
    source_tape::release(program, query);
    result
}

fn engine_status(exact: bool, status: Status) -> EngineStatus {
    match rwlog_driver::status(exact, status, Status::Complete) {
        Status::Pending => EngineStatus::Pending,
        Status::Complete => EngineStatus::Complete,
        Status::Malformed => EngineStatus::Failed(EngineError::AnswerKernel),
    }
}

impl Query {
    /// Spend at most the requested budget. While compiling exact families,
    /// a call can return after one slot even for a larger grant.
    pub fn advance(&mut self, work: usize) -> Advance {
        let step = self.driver.advance(work);
        Advance {
            status: engine_status(step.exact, step.reference.status),
            spent: step.reference.spent,
            graph_work: step.reference.graph_slots,
            join_probes: step.probes,
            separator_reuses: step.reuses,
            emitted: step.first..step.end,
        }
    }

    pub fn status(&self) -> EngineStatus {
        engine_status(
            self.driver.exact(),
            self.driver.gate().0.protected().status(),
        )
    }

    /// Borrow the exact answers preserved by the gate.
    pub fn answers(&self) -> AnswerFamily<'_> {
        AnswerFamily {
            driver: &self.driver,
        }
    }

    /// Inspect a term from a published row. Slot numbers are local to the row.
    pub fn node(&self, id: TermId) -> Option<Node> {
        self.driver.gate().0.protected().nodes().get(id).copied()
    }

    pub fn symbol(&self, id: SymbolId) -> Option<&str> {
        self.symbols.get(id).map(String::as_str)
    }
}

/// The cumulative family of published answers. Reading a span materializes
/// only its own columns and guards.
pub struct AnswerFamily<'query> {
    driver: &'query Driver<PlanTape, Execution>,
}

impl<'query> AnswerFamily<'query> {
    pub fn len(&self) -> u128 {
        self.driver
            .count(self.driver.gate().0.protected().published_len())
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn get(&self, index: impl TryInto<u128>) -> Option<Answer<'query>> {
        let index = usize::try_from(index.try_into().ok()?).ok()?;
        let source = &self.driver.gate().0;
        let gate = source.protected();
        match (self.driver.entry(gate.published_len(), index), self.driver) {
            (Published::Previous(Entry::Row(i)), _) => gate.read_answer(i).map(Answer::Span),
            (Published::Previous(Entry::Family(root)), Driver::General(q)) => {
                Some(Answer::Factored(Factors {
                    root,
                    table: &q.table,
                    terms: &source.scope().input.terms,
                }))
            }
            (Published::Relation, Driver::Component(c)) => Some(Answer::Finite(Finite {
                store: c.tables.store(),
                root: source.scope().input.root,
                terms: &source.scope().input.terms,
            })),
            _ => None,
        }
    }
}

pub enum Answer<'query> {
    Span(SpanReadout),
    Factored(Factors<'query>),
    Finite(Finite<'query>),
}

/// The exact root of an indexed fixed point. A completed relation may
/// contain zero pairs. Each endpoint is a handle into this source DAG.
pub struct Finite<'query> {
    store: &'query rwlog_driver::closure::Store,
    root: usize,
    terms: &'query [SourceNode],
}

impl Finite<'_> {
    pub fn terms(&self) -> &[SourceNode] {
        self.terms
    }

    pub fn contains(&self, x: usize, y: usize) -> bool {
        self.store.has(self.terms.len() + 1, self.root, x, y)
    }
}

/// A borrowed exact family. Product links refer to earlier cells. Point
/// endpoints refer to source DAG nodes, separate from the span arena.
pub struct Factors<'query> {
    pub root: Cell,
    table: &'query rwlog_driver::family::Table,
    terms: &'query [SourceNode],
}

impl Factors<'_> {
    pub fn cell(&self, id: usize) -> Cell {
        self.table.cell(id)
    }

    /// Source node tags are variable (0), symbol (1), application (2).
    pub fn term(&self, id: usize) -> Option<SourceNode> {
        self.terms.get(id).copied()
    }

    pub fn records(&self) -> usize {
        self.table.len()
    }
}
