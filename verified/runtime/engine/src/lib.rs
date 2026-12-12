//! Source queries over a shared, incrementally evaluated relational graph.

mod engine;
mod join_index;
mod row_constraints;
mod source_tape;
mod validation;

pub use engine::{Advance, EngineError, EngineStatus};
pub use rwlog_answers::{Answer, AnswerFamily};
pub use rwlog_graph::{
    Expr, SourceProgram, SourceSortCase, SourceSortDef, SourceSortDefault, SourceTerm, Span,
    SymbolId,
};
pub use rwlog_term::{Node, TermId};
pub use validation::{ValidationBudget, ValidationError};

use engine::Engine;
use rwlog_certificate::gate::{Query as CheckedQuery, Status};
use rwlog_graph::Plan;
use std::sync::Arc;

/// The public source cursor and its stable answer readout.
pub struct Query {
    checked: CheckedQuery,
    optimizer: Engine,
    graph_available: bool,
    symbols: Vec<String>,
    answers: AnswerFamily,
}

/// Validate the source and give the checked integer tape to the reference.
pub fn start(
    program: SourceProgram,
    query: Expr,
    validation_budget: ValidationBudget,
) -> Result<Query, ValidationError> {
    validation::validate_structure(&program, &query)?;
    let source = source_tape::start(&program, &query);
    let plan = Plan::compile(program, query);
    let sorts = validation::prepare_sorts(&plan, validation_budget)?;
    let (checked, symbols) = source.ok_or(ValidationError::SourceCertificateRejected)?;
    Ok(Query {
        checked,
        optimizer: Engine::new(plan, sorts),
        graph_available: true,
        symbols,
        answers: AnswerFamily::new(),
    })
}

fn engine_status(status: Status) -> EngineStatus {
    match status {
        Status::Pending => EngineStatus::Pending,
        Status::Complete => EngineStatus::Complete,
        Status::Malformed => EngineStatus::Failed(EngineError::AnswerKernel),
    }
}

impl Query {
    /// Resume the extracted gatekeeper. Native graph results are speculative.
    pub fn advance(&mut self, work: usize) -> Advance {
        let step = self.checked.advance(work, self.graph_available);
        for index in step.first..step.end {
            let row = self.checked.answer(index).expect("published row");
            self.answers.push(Arc::new(Answer {
                width: row.width,
                visible_width: row.visible_width,
                columns: vec![(0, row.left), (1, row.right)],
                constraints: self.checked.guards()[row.first_guard..row.end_guard].to_vec(),
            }));
        }
        if step.graph_slots > 0 && step.status == Status::Pending {
            let proposed = self.optimizer.advance(step.graph_slots);
            if proposed.status != EngineStatus::Pending || !proposed.emitted.is_empty() {
                self.graph_available = false;
            }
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
