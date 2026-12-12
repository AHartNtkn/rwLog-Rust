//! Source queries serviced by the extracted protected cursor.

#[cfg(test)]
mod engine;
#[cfg(test)]
mod join_index;
#[cfg(test)]
mod row_constraints;
mod source_tape;
mod validation;

pub use rwlog_answers::{Answer, AnswerFamily};
pub use rwlog_graph::{
    Expr, SourceProgram, SourceSortCase, SourceSortDef, SourceSortDefault, SourceTerm, Span,
    SymbolId,
};
pub use rwlog_term::{Node, TermId};
pub use validation::{ValidationBudget, ValidationError};

use rwlog_certificate::gate::{Query as CheckedQuery, Status};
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
    /// Number of service slots consumed by this call.
    pub spent: usize,
    /// The published row range added by this call.
    pub emitted: std::ops::Range<usize>,
}

/// The public source cursor and its stable answer readout.
pub struct Query {
    checked: CheckedQuery,
    symbols: Vec<String>,
    answers: AnswerFamily,
}

/// Validate the source and give the checked integer tape to the reference.
pub fn start(
    program: SourceProgram,
    query: Expr,
    validation_budget: ValidationBudget,
) -> Result<Query, ValidationError> {
    let result = (|| {
        validation::validate_structure(&program, &query)?;
        let source = source_tape::start(&program, &query);
        validation::validate_sorts(&program.sorts, validation_budget)?;
        let (checked, symbols) = source.ok_or(ValidationError::SourceCertificateRejected)?;
        Ok(Query {
            checked,
            symbols,
            answers: AnswerFamily::new(),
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
    /// Resume the protected cursor using the requested service budget.
    pub fn advance(&mut self, work: usize) -> Advance {
        let step = self.checked.advance(work, false);
        for index in step.first..step.end {
            let row = self.checked.answer(index).expect("published row");
            self.answers.push(Arc::new(Answer {
                width: row.width,
                visible_width: row.visible_width,
                columns: vec![(0, row.left), (1, row.right)],
                constraints: self.checked.guards()[row.first_guard..row.end_guard].to_vec(),
            }));
        }
        Advance {
            status: engine_status(step.status),
            spent: step.spent,
            emitted: step.first..step.end,
        }
    }

    pub fn status(&self) -> EngineStatus {
        engine_status(self.checked.status())
    }

    /// The cumulative, immutable rows that have been published so far.
    pub fn answers(&self) -> &[Arc<Answer>] {
        &self.answers
    }

    /// Inspect a term from a published row. Slot numbers are local to the row.
    pub fn node(&self, id: TermId) -> Option<Node> {
        self.checked.nodes().get(id).copied()
    }

    pub fn symbol(&self, id: SymbolId) -> Option<&str> {
        self.symbols.get(id).map(String::as_str)
    }
}
