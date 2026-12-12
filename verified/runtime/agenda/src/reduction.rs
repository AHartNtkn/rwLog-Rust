//! Service one constraint-reduction ticket on the shared agenda.

pub struct ReductionJob<State> {
    pub id: u64,
    pub state: State,
}

pub enum ReductionStep<State, Row> {
    Pending(State),
    Ready(Option<Row>),
}

pub enum ReductionServiceProgress {
    Pending,
    Ready { candidate: bool },
}

pub trait ReductionHost<State, Row, Error> {
    fn step_reduction(&mut self, state: State) -> Result<ReductionStep<State, Row>, Error>;
    fn resume_reduction(&mut self, target: usize, job: ReductionJob<State>) -> Result<(), Error>;
    fn retire_reduction(&mut self) -> Result<(), Error>;
    fn publish_reduced(&mut self, target: usize, row: Row) -> Result<(), Error>;
}

/// Keep the job's identity while it pauses. A completed reduction pays
/// its work charge before handing a surviving row to publication.
pub fn service_reduction<State, Row, Error, Host>(
    host: &mut Host,
    target: usize,
    job: ReductionJob<State>,
) -> Result<ReductionServiceProgress, Error>
where
    Host: ReductionHost<State, Row, Error>,
{
    match host.step_reduction(job.state)? {
        ReductionStep::Pending(state) => {
            host.resume_reduction(target, ReductionJob { id: job.id, state })?;
            Ok(ReductionServiceProgress::Pending)
        }
        ReductionStep::Ready(row) => {
            host.retire_reduction()?;
            let candidate = row.is_some();
            if let Some(row) = row {
                host.publish_reduced(target, row)?;
            }
            Ok(ReductionServiceProgress::Ready { candidate })
        }
    }
}
