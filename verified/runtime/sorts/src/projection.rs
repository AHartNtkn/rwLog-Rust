//! One bounded step of unary sort projection on a scoped row.

use crate::grouping::{record, Group, GroupIndex, GroupingError};
use crate::guard::{hidden_group_step, HiddenGroupStep};

pub trait UnaryGuard {
    fn decode(&self, term: usize) -> Option<(usize, usize)>;
}

pub struct Projection<Index> {
    next: usize,
    deferred: bool,
    groups: Vec<Group>,
    index: Index,
    pub kept: Vec<usize>,
    group: usize,
    state: usize,
    guard: usize,
}

pub enum ProjectStep {
    Pending,
    KeepOriginal,
    Projected,
    Empty,
}

pub fn begin<Index>(index: Index) -> Projection<Index> {
    Projection {
        next: 0,
        deferred: false,
        groups: Vec::new(),
        index,
        kept: Vec::new(),
        group: 0,
        state: 0,
        guard: 0,
    }
}

/// Scan one guard or check one bit of one hidden variable's sort intersection.
pub fn step<Index: GroupIndex, Decoder: UnaryGuard>(
    project: &mut Projection<Index>,
    decoder: &Decoder,
    constraints: &[usize],
    width: usize,
    visible: usize,
    members: &[Vec<bool>],
    states: usize,
) -> Result<ProjectStep, GroupingError> {
    if let Some(&term) = constraints.get(project.next) {
        let Some((slot, column)) = decoder.decode(term) else {
            // An unrelated guard can block removal of hidden slots, but it
            // cannot turn an empty recognized intersection into a witness.
            project.deferred = true;
            project.next += 1;
            return Ok(ProjectStep::Pending);
        };
        if slot >= width {
            return Err(GroupingError::Invalid);
        }
        if slot < visible {
            if project.kept.len() == usize::MAX || !Index::reserve_column(&mut project.kept) {
                return Err(GroupingError::Capacity);
            }
            project.kept.push(term);
        } else {
            record(&mut project.groups, &mut project.index, slot, column)?;
        }
        project.next += 1;
        return Ok(ProjectStep::Pending);
    }
    let Some(group) = project.groups.get(project.group) else {
        return Ok(if project.deferred {
            ProjectStep::KeepOriginal
        } else {
            ProjectStep::Projected
        });
    };
    match hidden_group_step(
        members,
        &group.columns,
        states,
        project.state,
        project.guard,
    ) {
        HiddenGroupStep::Continue {
            state: next_state,
            guard: next_test,
        } => {
            project.state = next_state;
            project.guard = next_test;
        }
        HiddenGroupStep::Witness => {
            project.guard = 0;
            project.state = 0;
            project.group += 1;
        }
        HiddenGroupStep::Empty => return Ok(ProjectStep::Empty),
        HiddenGroupStep::Invalid => return Err(GroupingError::Invalid),
    }
    Ok(ProjectStep::Pending)
}
