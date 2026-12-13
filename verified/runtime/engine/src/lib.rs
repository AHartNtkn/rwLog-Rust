//! Source queries serviced by the extracted protected cursor.

mod optimization;
mod source_tape;
mod table;
mod validation;

pub use rwlog_certificate::family::{FamilyId, FamilyNode};
pub use rwlog_certificate::family_cardinality::{Cardinality, FamilyCount};
pub use rwlog_certificate::family_rank::RankRead;
pub use rwlog_certificate::family_view::{FamilyView, GroundRows, SymbolicSpan};
pub use rwlog_certificate::query::ExactAnswer as Answer;
pub use rwlog_graph::{
    Expr, SourceProgram, SourceSortCase, SourceSortDef, SourceSortDefault, SourceTerm, Span,
    SymbolId,
};
pub use rwlog_term::{Node, TermId};
pub use validation::{ValidationBudget, ValidationError};

use rwlog_certificate::gate::Status;
use rwlog_certificate::query::{Offer, Query as CheckedQuery};
use std::task::Poll;

use optimization::Optimizer;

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
    checked: CheckedQuery,
    symbols: Vec<String>,
    optimizer: Option<Optimizer>,
    offer: Option<Offer>,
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
        let optimizer = Some(Optimizer::new(checked.scope().input.root));
        Ok(Query {
            checked,
            symbols,
            optimizer,
            offer: None,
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
        let claim = if work > 0 { self.offer.take() } else { None };
        let checked = self.checked.advance(work, self.optimizer.is_some(), claim);
        let step = checked.report;
        if step.status != Status::Pending {
            self.optimizer = None;
            self.offer = None;
        } else if checked.optimizer_slots > 0 {
            if let Some(optimizer) = &mut self.optimizer {
                if let Poll::Ready(candidate) =
                    optimizer.poll(self.checked.scope(), checked.optimizer_slots)
                {
                    if !matches!(&candidate, Some(Offer::Partial(_))) {
                        self.optimizer = None;
                    }
                    self.offer = candidate;
                }
            }
        }
        Advance {
            status: engine_status(step.status),
            spent: step.spent,
            graph_work: step.graph_slots,
            emitted: checked.first..checked.end,
        }
    }

    pub fn status(&self) -> EngineStatus {
        engine_status(self.checked.status())
    }

    /// Borrow the exact answers preserved by the gate.
    pub fn answers(&self) -> AnswerFamily<'_> {
        AnswerFamily {
            checked: &self.checked,
        }
    }

    /// Inspect a term from a published row. Slot numbers are local to the row.
    pub fn node(&self, id: TermId) -> Option<Node> {
        self.checked.nodes().get(id).copied()
    }

    pub fn symbol(&self, id: SymbolId) -> Option<&str> {
        self.symbols.get(id).map(String::as_str)
    }
}

/// The cumulative family of published answers. Reading a span materializes
/// only its own columns and guards.
pub struct AnswerFamily<'query> {
    checked: &'query CheckedQuery,
}

impl<'query> AnswerFamily<'query> {
    pub fn len(&self) -> u128 {
        self.checked.published_len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn get(&self, index: impl TryInto<u128>) -> Option<Answer> {
        self.checked.read_answer(index.try_into().ok()?)
    }

    /// Read one pair of a finite ground family as handles into the checked source DAG.
    pub fn ground_pair(&self, id: FamilyId, index: usize) -> Option<(TermId, TermId)> {
        self.checked.ground_pair(id, index)
    }

    /// Read a source DAG descriptor for a term returned by a ground family.
    pub fn source_node(&self, id: TermId) -> Option<Node> {
        self.checked.source_node(id)
    }

    /// Borrow one checked descriptor, including its span guards or table rows.
    /// Each read uses one credit. Circuit links address the same answer view.
    pub fn materialize(&self, id: FamilyId, work: usize) -> Option<FamilyView<'query>> {
        self.checked.materialize(id, work)
    }

    /// Decide membership in a compiled family for a pair of ground terms.
    /// The arena uses this query's symbol IDs and child-before-parent order.
    /// An undecided result indicates unavailable data or exhausted fuel.
    pub fn contains(
        &self,
        id: FamilyId,
        nodes: &[Node],
        pair: (TermId, TermId),
        fuel: usize,
    ) -> Option<bool> {
        self.checked.contains(id, nodes, pair, fuel)
    }

    /// Start a budgeted count of distinct ground pairs in the selected family.
    pub fn cardinality(&self, id: FamilyId) -> Option<FamilyCount<'query>> {
        self.checked.cardinality(id)
    }

    /// Read a node of a published family. Links use IDs in the same query.
    pub fn node(&self, id: FamilyId) -> Option<FamilyNode> {
        self.checked.family_node(id)
    }
}
