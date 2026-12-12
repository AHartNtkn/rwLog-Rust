//! Shared guard filtering and hidden-variable projection for a scoped row.

use crate::filter::{self, CheckedRow, Cursor, GuardBuffer, GuardPoll};
use crate::grouping::{GroupIndex, GroupingError};
use crate::projection::{self, ProjectStep, Projection, UnaryGuard};

pub enum ReductionPhase<Index> {
    Check(Cursor),
    Project(Projection<Index>),
}

pub enum ReductionProgress<Index> {
    Pending(ReductionPhase<Index>),
    Retain,
    Visible(Vec<usize>),
    Refuted,
}

/// Service one row reduction credit while retaining unfinished local work.
pub fn step<Buffer, Error, Poll, Index, Decoder>(
    phase: ReductionPhase<Index>,
    guards: &mut Vec<usize>,
    poll: &mut Poll,
    decoder: &Decoder,
    scope: (usize, usize),
    membership: (&[Vec<bool>], usize),
) -> Result<ReductionProgress<Index>, Error>
where
    Buffer: GuardBuffer,
    Error: From<GroupingError>,
    Poll: GuardPoll<Error>,
    Index: GroupIndex + Default,
    Decoder: UnaryGuard,
{
    let (width, visible) = scope;
    Ok(match phase {
        ReductionPhase::Check(mut cursor) => {
            match filter::check_row::<Buffer, _, _>(&mut cursor, guards, poll, width, visible)? {
                CheckedRow::Pending => ReductionProgress::Pending(ReductionPhase::Check(cursor)),
                CheckedRow::Refuted => ReductionProgress::Refuted,
                CheckedRow::Retain => ReductionProgress::Retain,
                CheckedRow::Visible => ReductionProgress::Visible(Vec::new()),
                CheckedRow::Project => ReductionProgress::Pending(ReductionPhase::Project(
                    projection::begin(Index::default()),
                )),
            }
        }
        ReductionPhase::Project(project) => {
            let (step, project) = project_step(project, decoder, guards, scope, membership);
            match step? {
                ProjectStep::Pending => {
                    ReductionProgress::Pending(ReductionPhase::Project(project))
                }
                ProjectStep::KeepOriginal => ReductionProgress::Retain,
                ProjectStep::Projected => ReductionProgress::Visible(project.kept),
                ProjectStep::Empty => ReductionProgress::Refuted,
            }
        }
    })
}

fn project_step<Index: GroupIndex, Decoder: UnaryGuard>(
    mut project: Projection<Index>,
    decoder: &Decoder,
    guards: &[usize],
    scope: (usize, usize),
    membership: (&[Vec<bool>], usize),
) -> (Result<ProjectStep, GroupingError>, Projection<Index>) {
    let (width, visible) = scope;
    let (members, states) = membership;
    let step = projection::step(
        &mut project,
        decoder,
        guards,
        width,
        visible,
        members,
        states,
    );
    (step, project)
}
