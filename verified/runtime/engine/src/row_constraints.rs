//! Resumable reduction of the constraints on an answer row.

use std::collections::HashMap;

use rwlog_answers::Answer;
use rwlog_graph::Arena;
use rwlog_sorts::filter::{self, Cursor, FilterStep, GuardPoll, GuardStep};
use rwlog_sorts::grouping::GroupingError;
use rwlog_sorts::projection::{self, ProjectStep, Projection, UnaryGuard};
use rwlog_term::{unary_local, TermId};

use crate::validation::{ConstraintError, ConstraintJob, GroundStates, PreparedSorts};

pub(crate) struct RowReduction {
    phase: Phase,
}

enum Phase {
    Check(Check),
    Project(Project),
}

pub(crate) enum ReductionStep {
    Pending(RowReduction),
    Ready(Option<Answer>),
}

struct Check {
    row: Answer,
    cursor: Cursor,
    current: Option<ConstraintJob>,
}

struct Project {
    row: Answer,
    projection: Projection<HashMap<usize, usize>>,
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
            phase: Phase::Check(Check {
                row,
                cursor: Cursor::default(),
                current: None,
            }),
        }
    }

    pub(crate) fn step(
        self,
        sorts: &PreparedSorts,
        arena: &Arena,
        states: &mut GroundStates,
    ) -> Result<ReductionStep, ConstraintError> {
        match self.phase {
            Phase::Check(check) => check.step(sorts, arena, states),
            Phase::Project(project) => project.step(sorts, arena),
        }
    }
}

impl Check {
    fn step(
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
        match filter::step(&mut self.cursor, &mut self.row.constraints, &mut poll)? {
            FilterStep::Pending => Ok(ReductionStep::Pending(RowReduction {
                phase: Phase::Check(self),
            })),
            FilterStep::Refuted => Ok(ReductionStep::Ready(None)),
            FilterStep::Done(kept) => {
                self.row.constraints.truncate(kept);
                if self.row.width == self.row.visible_width {
                    Ok(ReductionStep::Ready(Some(self.row)))
                } else if self.row.constraints.is_empty() {
                    Ok(ReductionStep::Ready(Some(
                        self.row.project_visible(Vec::new()),
                    )))
                } else {
                    Ok(ReductionStep::Pending(RowReduction {
                        phase: Phase::Project(Project::new(self.row)),
                    }))
                }
            }
        }
    }
}

impl Project {
    fn new(row: Answer) -> Self {
        Self {
            row,
            projection: projection::begin(HashMap::new()),
        }
    }

    fn step(
        mut self,
        sorts: &PreparedSorts,
        arena: &Arena,
    ) -> Result<ReductionStep, ConstraintError> {
        let (members, states) = sorts.membership_table();
        match projection::step(
            &mut self.projection,
            &GuardDecoder { sorts, arena },
            &self.row.constraints,
            self.row.width,
            self.row.visible_width,
            members,
            states,
        )
        .map_err(|error| match error {
            GroupingError::Invalid => ConstraintError::Malformed,
            GroupingError::Capacity => ConstraintError::Capacity,
        })? {
            ProjectStep::Pending => Ok(ReductionStep::Pending(RowReduction {
                phase: Phase::Project(self),
            })),
            ProjectStep::KeepOriginal => Ok(ReductionStep::Ready(Some(self.row))),
            ProjectStep::Projected => Ok(ReductionStep::Ready(Some(
                self.row.project_visible(self.projection.kept),
            ))),
            ProjectStep::Empty => Ok(ReductionStep::Ready(None)),
        }
    }
}
