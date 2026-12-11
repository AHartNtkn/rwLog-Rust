//! The retained source snapshot for a bounded productive query.

use super::{Answers, Expr, Memo, Unfolding};
use crate::{
    productive_source::{self, Captured, Limits, Prepare},
    store::Store,
};

/// The selected source fragment or one of its two limits declined admission.
pub enum Refusal {
    Unsupported,
    CapacityLimit,
    WorkLimit,
}

pub(crate) enum Admission {
    Ready(Cursor),
    Declined(Refusal, Unfolding, Expr),
}

/// A checked query with its retained definition table and productive cursor.
pub struct Cursor {
    captured: Captured,
    definitions: Vec<Expr>,
    memo: Memo,
    query: Expr,
}

/// An observation either retains the same query or gives its whole answer.
pub enum Step {
    Pending(Cursor),
    Complete {
        answers: Answers,
        unfolding: Unfolding,
    },
}

pub struct Observation {
    pub step: Step,
    pub edge_visits: usize,
    pub facts_processed: usize,
}

fn decline(
    arena: Store,
    definitions: Vec<Expr>,
    memo: Memo,
    query: Expr,
    reason: Refusal,
) -> Admission {
    Admission::Declined(
        reason,
        Unfolding {
            arena,
            definitions,
            memo,
        },
        query,
    )
}

pub(crate) fn admit(unfolding: Unfolding, query: Expr, limits: Limits) -> Admission {
    let Unfolding {
        arena,
        definitions,
        memo,
    } = unfolding;
    let outcome = productive_source::prepare(arena, &definitions, &query, limits);
    match outcome {
        Prepare::Ready(captured) => Admission::Ready(Cursor {
            captured,
            definitions,
            memo,
            query,
        }),
        Prepare::Unsupported(arena) => {
            decline(arena, definitions, memo, query, Refusal::Unsupported)
        }
        Prepare::CapacityLimit(arena) => {
            decline(arena, definitions, memo, query, Refusal::CapacityLimit)
        }
        Prepare::WorkLimit(arena) => decline(arena, definitions, memo, query, Refusal::WorkLimit),
    }
}

impl Cursor {
    pub fn keys(&self) -> &[usize] {
        self.captured.keys()
    }

    pub fn body_nodes(&self) -> usize {
        self.captured.body_nodes()
    }

    /// Service at most this many reverse subscriptions.
    pub fn advance(self, edge_limit: usize) -> Observation {
        let Self {
            captured,
            definitions,
            memo,
            query,
        } = self;
        let observation = captured.advance(edge_limit);
        let step = match observation.report {
            productive_source::Report::Pending(captured) => Step::Pending(Self {
                captured,
                definitions,
                memo,
                query,
            }),
            productive_source::Report::Complete { answers, arena } => Step::Complete {
                answers,
                unfolding: Unfolding {
                    arena,
                    definitions,
                    memo,
                },
            },
        };
        Observation {
            step,
            edge_visits: observation.edge_visits,
            facts_processed: observation.facts_processed,
        }
    }
}
