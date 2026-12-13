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
use rwlog_driver::Cursor;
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
    cursor: Cursor<PlanTape, Execution>,
    symbols: Vec<String>,
}

/// Validate the source and give the checked integer tape to the reference.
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
            cursor: Cursor::start(PlanTape(checked)),
            symbols,
        })
    })();
    source_tape::release(program, query);
    result
}

fn engine_status(status: Status) -> EngineStatus {
    match status {
        Status::Pending => EngineStatus::Pending,
        Status::Complete => EngineStatus::Complete,
        Status::Malformed => EngineStatus::Failed(EngineError::AnswerKernel),
    }
}

impl Query {
    /// Advance the query using the requested service budget.
    pub fn advance(&mut self, work: usize) -> Advance {
        let (step, join_probes, separator_reuses) = self.cursor.advance(work);
        Advance {
            status: engine_status(step.status),
            spent: step.spent,
            graph_work: step.graph_slots,
            join_probes,
            separator_reuses,
            emitted: step.first as u128..step.end as u128,
        }
    }

    pub fn status(&self) -> EngineStatus {
        engine_status(self.cursor.gate.0.protected().status())
    }

    /// Borrow the exact answers preserved by the gate.
    pub fn answers(&self) -> AnswerFamily<'_> {
        AnswerFamily {
            checked: self.cursor.gate.0.protected(),
        }
    }

    /// Inspect a term from a published row. Slot numbers are local to the row.
    pub fn node(&self, id: TermId) -> Option<Node> {
        self.cursor.gate.0.protected().nodes().get(id).copied()
    }

    pub fn symbol(&self, id: SymbolId) -> Option<&str> {
        self.symbols.get(id).map(String::as_str)
    }
}

/// The cumulative family of published answers. Reading a span materializes
/// only its own columns and guards.
pub struct AnswerFamily<'query> {
    checked: &'query rwlog_certificate::gate::Query,
}

impl<'query> AnswerFamily<'query> {
    pub fn len(&self) -> u128 {
        self.checked.published_len() as u128
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn get(&self, index: impl TryInto<u128>) -> Option<Answer> {
        let index = usize::try_from(index.try_into().ok()?).ok()?;
        self.checked.read_answer(index).map(Answer::Span)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Span(SpanReadout),
}
