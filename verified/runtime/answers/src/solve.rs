//! Run one slot, matching, or readback transition of a prepared answer job.

use crate::AnswerError;

pub(crate) enum SolvePhase<Registers, Matching, Read> {
    Allocate(Registers),
    Match(Matching),
    Read(Read),
}

pub(crate) enum SolveStep<Registers, Matching, Read, Row> {
    Pending(SolvePhase<Registers, Matching, Read>),
    Ready(Option<Row>),
}

pub(crate) enum MatchProgress {
    Pending,
    Impossible,
    Solved,
}

pub(crate) trait DraftSolver<Registers, Matching, Read, Row> {
    fn allocate(&mut self, job: &mut Registers) -> Result<bool, AnswerError>;
    fn begin_match(&mut self, job: Registers) -> Matching;
    fn match_step(
        &mut self,
        job: &mut Matching,
        credits: usize,
    ) -> Result<MatchProgress, AnswerError>;
    fn begin_read(&mut self, job: Matching) -> Result<Read, AnswerError>;
    fn read_step(&mut self, job: &mut Read) -> Result<Option<Row>, AnswerError>;
}

pub(crate) fn step<Registers, Matching, Read, Row, Solver>(
    solver: &mut Solver,
    phase: SolvePhase<Registers, Matching, Read>,
) -> Result<SolveStep<Registers, Matching, Read, Row>, AnswerError>
where
    Solver: DraftSolver<Registers, Matching, Read, Row>,
{
    let next = match phase {
        SolvePhase::Allocate(mut job) => {
            if solver.allocate(&mut job)? {
                SolvePhase::Match(solver.begin_match(job))
            } else {
                SolvePhase::Allocate(job)
            }
        }
        SolvePhase::Match(mut job) => match solver.match_step(&mut job, 1)? {
            MatchProgress::Pending => SolvePhase::Match(job),
            MatchProgress::Impossible => return Ok(SolveStep::Ready(None)),
            MatchProgress::Solved => SolvePhase::Read(solver.begin_read(job)?),
        },
        SolvePhase::Read(mut job) => {
            if let Some(row) = solver.read_step(&mut job)? {
                return Ok(SolveStep::Ready(Some(row)));
            }
            SolvePhase::Read(job)
        }
    };
    Ok(SolveStep::Pending(next))
}
