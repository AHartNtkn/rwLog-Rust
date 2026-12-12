//! Source queries over a shared, incrementally evaluated relational graph.

mod engine;
mod join_index;
mod reference;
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
use reference::{Reference, ReferenceStep};
use row_constraints::RowReduction;
use rwlog_agenda::reduction::ReductionStep;
use rwlog_answers::AnswerError;
use rwlog_graph::Plan;
use std::collections::HashSet;
use std::sync::Arc;
use validation::GroundStates;

/// Owns the validated source snapshot and its suspended evaluation.
pub struct Query {
    engine: Engine,
    optimized: bool,
    reference_next: bool,
    reference: Reference,
    reduction: Option<RowReduction>,
    reference_ground: GroundStates,
    status: EngineStatus,
    answers: AnswerFamily,
    checked_terms: usize,
    seen: HashSet<Arc<Answer>>,
}

/// Validate and intern a source program, then open its query.
pub fn start(
    program: SourceProgram,
    query: Expr,
    validation_budget: ValidationBudget,
) -> Result<Query, ValidationError> {
    validation::validate_structure(&program, &query)?;
    let reference = Reference::new(&program, &query);
    let plan = Plan::compile(program, query);
    let sorts = validation::prepare_sorts(&plan, validation_budget)?;
    Ok(Query {
        engine: Engine::new(plan, sorts),
        optimized: true,
        reference_next: false,
        reference,
        reduction: None,
        reference_ground: GroundStates::default(),
        status: EngineStatus::Pending,
        answers: AnswerFamily::new(),
        checked_terms: 0,
        seen: HashSet::new(),
    })
}

impl Query {
    /// Resume the graph and protected reference policies. Each receives every
    /// other service slot while both can run, including across single-slot calls.
    pub fn advance(&mut self, work: usize) -> Advance {
        let first = self.answers.len();
        let mut spent = 0;
        while spent < work && self.status == EngineStatus::Pending {
            let service_reference = self.reference_next || !self.optimized;
            let outcome = if service_reference {
                self.reference_step()
            } else {
                self.optimized_step()
            };
            self.reference_next = !service_reference;
            spent += 1;
            match outcome {
                Ok(true) => {
                    self.status = match self.check_terms() {
                        Ok(()) => EngineStatus::Complete,
                        Err(error) => EngineStatus::Failed(error),
                    };
                }
                Ok(false) => {}
                Err(error) => self.status = EngineStatus::Failed(error),
            }
        }
        Advance {
            status: self.status,
            spent,
            emitted: first..self.answers.len(),
        }
    }

    fn optimized_step(&mut self) -> Result<bool, EngineError> {
        let step = self.engine.advance(1);
        for index in step.emitted {
            self.publish(self.engine.answers()[index].clone())?;
        }
        match step.status {
            EngineStatus::Complete => Ok(true),
            EngineStatus::Pending => Ok(false),
            EngineStatus::Failed(_) => {
                self.optimized = false;
                Ok(false)
            }
        }
    }

    fn reference_step(&mut self) -> Result<bool, EngineError> {
        let (arena, sorts) = self.engine.reference_parts();
        if let Some(job) = self.reduction.take() {
            let step = job
                .step(sorts, arena, &mut self.reference_ground)
                .map_err(|_| EngineError::ConstraintKernel)?;
            match step {
                ReductionStep::Pending(next) => self.reduction = Some(next),
                ReductionStep::Ready(Some(row)) => self.publish(Arc::new(row))?,
                ReductionStep::Ready(None) => {}
            }
            return Ok(false);
        }
        match self.reference.step(arena).map_err(|error| match error {
            AnswerError::Capacity => EngineError::Capacity,
            AnswerError::Malformed => EngineError::AnswerKernel,
        })? {
            ReferenceStep::Pending => Ok(false),
            ReferenceStep::Emit(row) => {
                if row.constraints.is_empty() {
                    self.publish(row)?;
                } else {
                    self.reduction = Some(RowReduction::new((*row).clone()));
                }
                Ok(false)
            }
            ReferenceStep::Complete => Ok(true),
        }
    }

    fn check_terms(&mut self) -> Result<(), EngineError> {
        let arena = self.engine.arena();
        if !rwlog_certificate::check_arena_suffix(
            arena.nodes(),
            arena.symbol_count(),
            self.checked_terms,
        ) {
            return Err(EngineError::AnswerKernel);
        }
        self.checked_terms = arena.nodes().len();
        Ok(())
    }

    fn publish(&mut self, row: Arc<Answer>) -> Result<(), EngineError> {
        self.check_terms()?;
        if self.seen.contains(&row) {
            return Ok(());
        }
        self.seen
            .try_reserve(1)
            .map_err(|_| EngineError::Capacity)?;
        self.answers
            .try_reserve(1)
            .map_err(|_| EngineError::Capacity)?;
        self.seen.insert(row.clone());
        self.answers.push(row);
        Ok(())
    }

    pub fn status(&self) -> EngineStatus {
        self.status
    }

    /// The cumulative, immutable rows that have been published so far.
    pub fn answers(&self) -> &[Arc<Answer>] {
        &self.answers
    }

    /// Inspect a term from a published row. Slot numbers are local to the row.
    pub fn node(&self, id: TermId) -> Option<Node> {
        self.engine.arena().nodes().get(id).copied()
    }

    pub fn symbol(&self, id: SymbolId) -> Option<&str> {
        self.engine.arena().symbol(id)
    }
}
