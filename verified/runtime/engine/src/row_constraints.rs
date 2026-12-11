//! Resumable reduction of the constraints on an answer row.

use std::collections::HashMap;

use rwlog_answers::Answer;
use rwlog_graph::Arena;
use rwlog_sorts::guard::HiddenGroupStep;
use rwlog_term::{Node, TermId};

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
    next: usize,
    groups: Vec<Vec<usize>>,
    by_slot: HashMap<usize, usize>,
    kept: Vec<TermId>,
    group: usize,
    state: usize,
    guard: usize,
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
            next: 0,
            groups: Vec::new(),
            by_slot: HashMap::new(),
            kept: Vec::new(),
            group: 0,
            state: 0,
            guard: 0,
        }
    }

    fn unary_guard(sorts: &PreparedSorts, arena: &Arena, term: TermId) -> Option<(usize, usize)> {
        let nodes = arena.nodes();
        let &Node::App(head, argument) = nodes.get(term)? else {
            return None;
        };
        let (&Node::Sym(name), &Node::Var(slot)) = (nodes.get(head)?, nodes.get(argument)?) else {
            return None;
        };
        Some((slot, sorts.sort_column(name)?))
    }

    fn hidden_guard(&mut self, slot: usize, column: usize) -> Result<(), ConstraintError> {
        let group = if let Some(&group) = self.by_slot.get(&slot) {
            group
        } else {
            let group = self.groups.len();
            self.by_slot
                .try_reserve(1)
                .map_err(|_| ConstraintError::Capacity)?;
            push(&mut self.groups, Vec::new())?;
            self.by_slot.insert(slot, group);
            group
        };
        push(&mut self.groups[group], column)
    }

    fn step(
        mut self,
        sorts: &PreparedSorts,
        arena: &Arena,
    ) -> Result<ReductionStep, ConstraintError> {
        if let Some(&term) = self.row.constraints.get(self.next) {
            let Some((slot, column)) = Self::unary_guard(sorts, arena, term) else {
                return Ok(ReductionStep::Ready(Some(self.row)));
            };
            if slot >= self.row.width {
                return Err(ConstraintError::Malformed);
            }
            if slot < self.row.visible_width {
                push(&mut self.kept, term)?;
            } else {
                self.hidden_guard(slot, column)?;
            }
            self.next += 1;
        } else if let Some(columns) = self.groups.get(self.group) {
            match sorts.hidden_group_step(columns, self.state, self.guard) {
                HiddenGroupStep::Continue { state, guard } => {
                    self.state = state;
                    self.guard = guard;
                }
                HiddenGroupStep::Witness => {
                    self.guard = 0;
                    self.state = 0;
                    self.group += 1;
                }
                HiddenGroupStep::Empty => return Ok(ReductionStep::Ready(None)),
                HiddenGroupStep::Invalid => return Err(ConstraintError::Malformed),
            }
        } else {
            self.row.width = self.row.visible_width;
            self.row.constraints = self.kept;
            return Ok(ReductionStep::Ready(Some(self.row)));
        }
        Ok(ReductionStep::Pending(RowReduction {
            phase: Phase::Project(self),
        }))
    }
}
