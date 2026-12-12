//! Run one slot, matching, or readback transition of a prepared answer job.

use crate::AnswerError;
use rwlog_term::evidence::Refutation;

pub enum JobProgress<Job, Row> {
    Pending(Job),
    Ready(Option<Row>),
}

pub enum KernelStep {
    Pending,
    Ready { candidate: bool },
}

pub trait KernelHost<Job, Row, Error> {
    fn step_job(&mut self, job: Job) -> Result<JobProgress<Job, Row>, Error>;
    fn resume_job(
        &mut self,
        target: usize,
        id: u64,
        job: Job,
        enforce_key: bool,
    ) -> Result<(), Error>;
    fn retire_kernel(&mut self) -> Result<(), Error>;
    fn satisfies_key(&self, target: usize, row: &Row) -> bool;
    fn restrict_row(&mut self, target: usize, row: Row) -> Result<(), Error>;
    fn reduce_row(&mut self, target: usize, row: Row) -> Result<(), Error>;
}

/// Service a queued answer job and submit the next required operation.
pub fn service_job<Job, Row, Error, Host>(
    host: &mut Host,
    target: usize,
    id: u64,
    job: Job,
    enforce_key: bool,
) -> Result<KernelStep, Error>
where
    Host: KernelHost<Job, Row, Error>,
{
    match host.step_job(job)? {
        JobProgress::Pending(next) => {
            host.resume_job(target, id, next, enforce_key)?;
            Ok(KernelStep::Pending)
        }
        JobProgress::Ready(output) => {
            host.retire_kernel()?;
            let Some(row) = output else {
                return Ok(KernelStep::Ready { candidate: false });
            };
            let accepted = !enforce_key || host.satisfies_key(target, &row);
            let submitted = if accepted {
                host.reduce_row(target, row)
            } else {
                host.restrict_row(target, row)
            };
            submitted?;
            Ok(KernelStep::Ready { candidate: true })
        }
    }
}

pub(crate) enum SolvePhase<Registers, Matching, Read> {
    Allocate(Registers),
    Match(Matching),
    Read(Read),
}

pub(crate) enum SolveStep<Registers, Matching, Read, Row> {
    Pending(SolvePhase<Registers, Matching, Read>),
    Ready(Option<Row>),
    Refuted(Refutation),
}

pub(crate) enum MatchProgress {
    Pending,
    Impossible,
    Refuted(Refutation),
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
            MatchProgress::Refuted(proof) => return Ok(SolveStep::Refuted(proof)),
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
