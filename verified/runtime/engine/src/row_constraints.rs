//! Resumable reduction of the constraints on an answer row.

use std::collections::HashMap;

use rwlog_agenda::reduction::ReductionStep;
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
    current: Option<ConstraintJob>,
    states: GroundStates,
}

impl GuardPoll<ConstraintError> for GuardCheck<'_> {
    fn poll(&mut self, term: TermId) -> Result<GuardStep, ConstraintError> {
        let Some(job) = self.current.as_mut() else {
            self.current = Some(self.sorts.start_constraint(term));
            return Ok(GuardStep::Pending);
        };
        let result = job.advance(self.sorts, self.arena, &mut self.states, &mut 1)?;
        if result != GuardStep::Pending {
            self.current = None;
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
        self,
        sorts: &PreparedSorts,
        arena: &Arena,
        states: &mut GroundStates,
    ) -> Result<ReductionStep<Self, Answer>, ConstraintError> {
        let Self {
            mut row,
            phase,
            current,
        } = self;
        let mut poll = GuardCheck {
            sorts,
            arena,
            current,
            states: core::mem::take(states),
        };
        let reduced = reduction::step::<VecGuards, _, _, _, _>(
            phase,
            &mut row.constraints,
            &mut poll,
            &GuardDecoder { sorts, arena },
            (row.width, row.visible_width),
            sorts.membership_table(),
        );
        let GuardCheck {
            current,
            states: observed,
            ..
        } = poll;
        *states = observed;
        match reduced {
            Err(error) => Err(error),
            Ok(ReductionProgress::Pending(phase)) => Ok(ReductionStep::Pending(Self {
                row,
                phase,
                current,
            })),
            Ok(ReductionProgress::Refuted) => Ok(ReductionStep::Ready(None)),
            Ok(ReductionProgress::Retain) => Ok(ReductionStep::Ready(Some(row))),
            Ok(ReductionProgress::Visible(guards)) => {
                Ok(ReductionStep::Ready(Some(row.project_visible(guards))))
            }
        }
    }
}
