//! Resumable reduction of the constraints on an answer row.

use std::collections::HashMap;

use rwlog_answers::Answer;
use rwlog_graph::Arena;
use rwlog_sorts::grouping::GroupingError;
use rwlog_sorts::projection::{self, ProjectStep, Projection, UnaryGuard};
use rwlog_term::{unary_local, TermId};

use crate::validation::{ConstraintError, ConstraintJob, ConstraintStep, PreparedSorts};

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
    remaining: std::vec::IntoIter<TermId>,
    current: Option<(TermId, ConstraintJob)>,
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
}

fn push<T>(items: &mut Vec<T>, item: T) -> Result<(), ConstraintError> {
    items
        .try_reserve(1)
        .map_err(|_| ConstraintError::Capacity)?;
    items.push(item);
    Ok(())
}

impl RowReduction {
    pub(crate) fn new(mut row: Answer) -> Self {
        let remaining = std::mem::take(&mut row.constraints).into_iter();
        Self {
            phase: Phase::Check(Check {
                row,
                remaining,
                current: None,
            }),
        }
    }

    pub(crate) fn step(
        self,
        sorts: &PreparedSorts,
        arena: &Arena,
    ) -> Result<ReductionStep, ConstraintError> {
        match self.phase {
            Phase::Check(check) => check.step(sorts, arena),
            Phase::Project(project) => project.step(sorts, arena),
        }
    }
}

impl Check {
    fn step(
        mut self,
        sorts: &PreparedSorts,
        arena: &Arena,
    ) -> Result<ReductionStep, ConstraintError> {
        if let Some((term, mut job)) = self.current.take() {
            let mut credit = 1;
            match job.advance(sorts, arena, &mut credit)? {
                ConstraintStep::Pending => self.current = Some((term, job)),
                ConstraintStep::Residual => push(&mut self.row.constraints, term)?,
                ConstraintStep::Holds(true) => {}
                ConstraintStep::Holds(false) => return Ok(ReductionStep::Ready(None)),
            }
        } else if let Some(term) = self.remaining.next() {
            self.current = Some((term, sorts.start_constraint(term)));
        } else if self.row.constraints.is_empty() || self.row.width == self.row.visible_width {
            self.row.width = self.row.visible_width;
            return Ok(ReductionStep::Ready(Some(self.row)));
        } else {
            return Ok(ReductionStep::Pending(RowReduction {
                phase: Phase::Project(Project::new(self.row)),
            }));
        }
        Ok(ReductionStep::Pending(RowReduction {
            phase: Phase::Check(self),
        }))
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
            ProjectStep::Projected => {
                self.row.width = self.row.visible_width;
                self.row.constraints = self.projection.kept;
                Ok(ReductionStep::Ready(Some(self.row)))
            }
            ProjectStep::Empty => Ok(ReductionStep::Ready(None)),
        }
    }
}
