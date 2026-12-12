//! Resumable reduction of the constraints on an answer row.

use std::collections::HashMap;

use rwlog_answers::Answer;
use rwlog_graph::Arena;
use rwlog_sorts::filter::{Cursor, GuardPoll, GuardStep, VecGuards};
use rwlog_sorts::grouping::GroupingError;
use rwlog_sorts::projection::{self, UnaryGuard};
use rwlog_sorts::reduction::{self, ReductionPhase, ReductionProgress};
use rwlog_term::{unary_local, TermId};

use crate::validation::{ConstraintError, ConstraintJob, GroundStates, PreparedSorts};

pub(crate) struct RowReduction {
    row: Answer,
    phase: ReductionPhase<HashMap<usize, usize>>,
    current: Option<ConstraintJob>,
}

pub(crate) enum ReductionStep {
    Pending(RowReduction),
    Ready(Option<Answer>),
}

impl From<GroupingError> for ConstraintError {
    fn from(error: GroupingError) -> Self {
        match error {
            GroupingError::Invalid => Self::Malformed,
            GroupingError::Capacity => Self::Capacity,
        }
    }
}

struct GuardDecoder<'a> {
    sorts: &'a PreparedSorts,
    arena: &'a Arena,
}

impl UnaryGuard for GuardDecoder<'_> {
    fn decode(&self, term: TermId) -> Option<(usize, usize)> {
        let (name, slot) = unary_local(self.arena.nodes(), term)?;
        Some((slot, self.sorts.sort_column(name)?))
    }

    fn visible_only(&self, term: TermId, visible: usize) -> bool {
        projection::in_scope(self.arena.scope_width(term), visible)
    }
}

struct GuardCheck<'a> {
    sorts: &'a PreparedSorts,
    arena: &'a Arena,
    current: &'a mut Option<ConstraintJob>,
    states: &'a mut GroundStates,
}

impl GuardPoll<ConstraintError> for GuardCheck<'_> {
    fn poll(&mut self, term: TermId) -> Result<GuardStep, ConstraintError> {
        let Some(job) = self.current else {
            *self.current = Some(self.sorts.start_constraint(term));
            return Ok(GuardStep::Pending);
        };
        let result = job.advance(self.sorts, self.arena, self.states, &mut 1)?;
        if result != GuardStep::Pending {
            *self.current = None;
        }
        Ok(result)
    }
}

impl RowReduction {
    pub(crate) fn new(row: Answer) -> Self {
        Self {
            row,
            phase: ReductionPhase::Check(Cursor::default()),
            current: None,
        }
    }

    pub(crate) fn step(
        mut self,
        sorts: &PreparedSorts,
        arena: &Arena,
        states: &mut GroundStates,
    ) -> Result<ReductionStep, ConstraintError> {
        let mut poll = GuardCheck {
            sorts,
            arena,
            current: &mut self.current,
            states,
        };
        match reduction::step::<VecGuards, _, _, _, _>(
            self.phase,
            &mut self.row.constraints,
            &mut poll,
            &GuardDecoder { sorts, arena },
            (self.row.width, self.row.visible_width),
            sorts.membership_table(),
        )? {
            ReductionProgress::Pending(phase) => {
                self.phase = phase;
                Ok(ReductionStep::Pending(self))
            }
            ReductionProgress::Refuted => Ok(ReductionStep::Ready(None)),
            ReductionProgress::Retain => Ok(ReductionStep::Ready(Some(self.row))),
            ReductionProgress::Visible(guards) => {
                Ok(ReductionStep::Ready(Some(self.row.project_visible(guards))))
            }
        }
    }
}
