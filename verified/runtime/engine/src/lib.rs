//! Source queries over a shared, incrementally evaluated relational graph.

mod engine;
mod join_index;
mod row_constraints;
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
use rwlog_graph::Plan;
use std::sync::Arc;

/// Owns the validated source snapshot and its suspended evaluation.
pub struct Query {
    engine: Engine,
}

/// Validate and intern a source program, then open its query.
pub fn start(
    program: SourceProgram,
    query: Expr,
    validation_budget: ValidationBudget,
) -> Result<Query, ValidationError> {
    validation::validate_structure(&program, &query)?;
    let plan = Plan::compile(program, query);
    let sorts = validation::prepare_sorts(&plan, validation_budget)?;
    Ok(Query {
        engine: Engine::new(plan, sorts),
    })
}

impl Query {
    /// Resume evaluation. The emission range indexes `answers()`.
    pub fn advance(&mut self, work: usize) -> Advance {
        self.engine.advance(work)
    }

    pub fn status(&self) -> EngineStatus {
        self.engine.status()
    }

    /// The cumulative, immutable rows that have been published so far.
    pub fn answers(&self) -> &[Arc<Answer>] {
        self.engine.answers()
    }

    /// Inspect a term from a published row. Slot numbers are local to the row.
    pub fn node(&self, id: TermId) -> Option<Node> {
        self.engine.arena().nodes().get(id).copied()
    }

    pub fn symbol(&self, id: SymbolId) -> Option<&str> {
        self.engine.arena().symbol(id)
    }
}
