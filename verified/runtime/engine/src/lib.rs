//! Source queries serviced by the extracted protected cursor.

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

struct PlanTape<'a>(&'a rwlog_certificate::gate::Query);

impl rwlog_relational::planner::Source for PlanTape<'_> {
    fn record(&self, position: usize) -> Option<rwlog_relational::planner::Record> {
        self.0.plan_record(position)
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
    /// Slots reserved for optimization, including a successful family publication.
    pub graph_work: usize,
    /// The answer range published by this call.
    pub emitted: std::ops::Range<u128>,
}

/// The public source cursor and its stable answer readout.
pub struct Query {
    checked: AdmittedSource,
    planner: rwlog_relational::planner::Planner,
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
        let planner = rwlog_relational::planner::Planner::new(checked.scope().input.root);
        Ok(Query {
            checked,
            planner,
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
        let step = self
            .checked
            .protected_mut()
            .advance(work, self.planner.request().is_some());
        if step.status == Status::Pending {
            self.planner
                .advance(&PlanTape(self.checked.protected()), step.graph_slots);
        }
        Advance {
            status: engine_status(step.status),
            spent: step.spent,
            graph_work: step.graph_slots,
            emitted: step.first as u128..step.end as u128,
        }
    }

    pub fn status(&self) -> EngineStatus {
        engine_status(self.checked.protected().status())
    }

    /// Borrow the exact answers preserved by the gate.
    pub fn answers(&self) -> AnswerFamily<'_> {
        AnswerFamily {
            checked: self.checked.protected(),
        }
    }

    /// Inspect a term from a published row. Slot numbers are local to the row.
    pub fn node(&self, id: TermId) -> Option<Node> {
        self.checked.protected().nodes().get(id).copied()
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
