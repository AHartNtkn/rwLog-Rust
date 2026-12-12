//! Check a table's own work and the latest prefix of each registered input.

use crate::{checked_lifecycle, Lifecycle, Outstanding};

#[derive(Clone, Copy)]
pub enum InputProgress {
    Open,
    Unread,
    Drained,
    Empty,
}

pub fn input_progress(closed: bool, cursor: usize, rows: usize) -> InputProgress {
    if !closed {
        InputProgress::Open
    } else if rows == 0 {
        InputProgress::Empty
    } else if cursor == rows {
        InputProgress::Drained
    } else {
        InputProgress::Unread
    }
}

fn drained(input: InputProgress) -> bool {
    matches!(input, InputProgress::Drained | InputProgress::Empty)
}

/// A closed empty operand settles a conjunction even if its other input
/// can still grow. Otherwise every registered input must be fully serviced.
pub fn can_close(pending: usize, join: bool, left: InputProgress, right: InputProgress) -> bool {
    pending == 0
        && ((drained(left) && drained(right))
            || (join
                && (matches!(left, InputProgress::Empty) || matches!(right, InputProgress::Empty))))
}

/// A completion walk follows an open producer only after its current
/// reader prefix and row-producing agenda entries have drained.
pub fn component_input_ready(closed: bool, row_work: usize, cursor: usize, rows: usize) -> bool {
    cursor == rows && (closed || row_work == 0)
}

#[derive(Clone, Copy)]
pub struct Input {
    pub source: usize,
    pub reader: usize,
}

pub struct ReaderFrontier {
    pub closed: bool,
    pub row_work: usize,
    pub cursor: usize,
    pub rows: usize,
}

pub trait ReaderFrontiers<Error> {
    fn reader_frontier(&self, input: Input) -> Result<ReaderFrontier, Error>;
}

fn registered_input<Host: ReaderFrontiers<Error>, Error>(
    host: &Host,
    input: Option<Input>,
) -> Result<InputProgress, Error> {
    let Some(input) = input else {
        return Ok(InputProgress::Drained);
    };
    let frontier = host.reader_frontier(input)?;
    Ok(input_progress(
        frontier.closed,
        frontier.cursor,
        frontier.rows,
    ))
}

/// Read the two registered consumers used by the ordinary closure check.
pub fn registered_progress<Host: ReaderFrontiers<Error>, Error>(
    host: &Host,
    join: bool,
    left: Option<Input>,
    right: Option<Input>,
) -> Result<(bool, InputProgress, InputProgress), Error> {
    Ok((
        join,
        registered_input(host, left)?,
        registered_input(host, right)?,
    ))
}

fn quiet_input<Host: ReaderFrontiers<Error>, Error>(
    host: &Host,
    input: Option<Input>,
) -> Result<Option<Option<usize>>, Error> {
    let Some(input) = input else {
        return Ok(Some(None));
    };
    let frontier = host.reader_frontier(input)?;
    if !component_input_ready(
        frontier.closed,
        frontier.row_work,
        frontier.cursor,
        frontier.rows,
    ) {
        return Ok(None);
    }
    Ok(Some(if frontier.closed {
        None
    } else {
        Some(input.source)
    }))
}

pub fn quiet_inputs<Host: ReaderFrontiers<Error>, Error>(
    host: &Host,
    left: Option<Input>,
    right: Option<Input>,
) -> Result<Option<(Option<usize>, Option<usize>)>, Error> {
    let Some(left) = quiet_input(host, left)? else {
        return Ok(None);
    };
    let Some(right) = quiet_input(host, right)? else {
        return Ok(None);
    };
    Ok(Some((left, right)))
}

pub fn component_dependencies<Host: ReaderFrontiers<Error>, Error>(
    host: &Host,
    closed: bool,
    row_work: usize,
    left: Option<Input>,
    right: Option<Input>,
) -> Result<Option<(Option<usize>, Option<usize>)>, Error> {
    if closed {
        Ok(Some((None, None)))
    } else if row_work != 0 {
        Ok(None)
    } else {
        quiet_inputs(host, left, right)
    }
}

pub trait TableClosure<Error> {
    fn sealed(&self, table: usize) -> Result<bool, Error>;
    fn row_work(&self, table: usize) -> usize;
    fn inputs(&self, table: usize) -> Result<(bool, InputProgress, InputProgress), Error>;
    fn seal(&mut self, table: usize) -> Result<(), Error>;
    fn request_component(&mut self, table: usize) -> Result<(), Error>;
}

/// Service a closure check after a producer, reader, or source seal changes
/// the table's readiness.
pub fn check_table<Host: TableClosure<Error>, Error>(
    host: &mut Host,
    table: usize,
) -> Result<(), Error> {
    if host.sealed(table)? {
        return Ok(());
    }
    let pending = host.row_work(table);
    if pending != 0 {
        return Ok(());
    }
    let (join, left, right) = host.inputs(table)?;
    if can_close(pending, join, left, right) {
        host.seal(table)?;
    } else {
        host.request_component(table)?;
    }
    Ok(())
}

/// A complete report requires a root seal. A quiet agenda with an open
/// root indicates an obligation without a scheduled path.
pub fn query_lifecycle(
    queued: bool,
    outstanding: Outstanding,
    failed: bool,
    first_ticket: u64,
    next_ticket: u64,
    root_closed: bool,
) -> Lifecycle {
    match checked_lifecycle(queued, outstanding, failed, first_ticket, next_ticket) {
        Lifecycle::Pending if root_closed => Lifecycle::Complete,
        Lifecycle::Complete if !root_closed => Lifecycle::Unscheduled,
        status => status,
    }
}

pub enum ComponentError {
    Invalid,
    Capacity,
}

/// The walk reads actual dependency frontiers and stores its stamps in
/// the existing table slots.
pub trait ComponentGraph {
    fn quiet_dependencies(
        &self,
        node: usize,
    ) -> Result<Option<(Option<usize>, Option<usize>)>, ComponentError>;
    fn stamp(&mut self, node: usize, stamp: u64) -> Result<bool, ComponentError>;
    fn reserve(work: &mut Vec<usize>) -> bool;
    fn pop(work: &mut Vec<usize>) -> Option<usize>;
}

pub struct ComponentProbe {
    root: usize,
    stamp: u64,
    next: Vec<usize>,
    dirty: bool,
}

pub enum ProbeResult {
    Pending,
    Retry(usize),
    Busy(usize),
    Sealed(usize),
}

/// The caller supplies the fresh ticket of the start task as the stamp.
pub fn begin_component<Graph: ComponentGraph>(
    graph: &mut Graph,
    root: usize,
    stamp: u64,
) -> Result<ComponentProbe, ComponentError> {
    let mut next = Vec::new();
    if !Graph::reserve(&mut next) {
        return Err(ComponentError::Capacity);
    }
    match graph.stamp(root, stamp) {
        Ok(true) => {
            next.push(root);
            Ok(ComponentProbe {
                root,
                stamp,
                next,
                dirty: false,
            })
        }
        Ok(false) => Err(ComponentError::Invalid),
        Err(error) => Err(error),
    }
}

pub fn note_row_work(probe: &mut ComponentProbe, marked: u64) {
    if marked == probe.stamp {
        probe.dirty = true;
    }
}

fn discover<Graph: ComponentGraph>(
    graph: &mut Graph,
    probe: &mut ComponentProbe,
    dependency: Option<usize>,
) -> Result<(), ComponentError> {
    let Some(source) = dependency else {
        return Ok(());
    };
    match graph.stamp(source, probe.stamp) {
        Ok(true) => {
            if probe.next.len() == usize::MAX || !Graph::reserve(&mut probe.next) {
                return Err(ComponentError::Capacity);
            }
            probe.next.push(source);
            Ok(())
        }
        Ok(false) => Ok(()),
        Err(error) => Err(error),
    }
}

/// Read one table and add its previously unseen open dependencies.
/// Mutation of a watched table prevents the current walk from sealing.
pub fn service_component<Graph: ComponentGraph>(
    graph: &mut Graph,
    probe: &mut ComponentProbe,
) -> Result<ProbeResult, ComponentError> {
    if probe.dirty {
        return Ok(ProbeResult::Retry(probe.root));
    }
    let Some(node) = Graph::pop(&mut probe.next) else {
        return Err(ComponentError::Invalid);
    };
    let (left, right) = match graph.quiet_dependencies(node) {
        Ok(Some(dependencies)) => dependencies,
        Ok(None) => return Ok(ProbeResult::Busy(probe.root)),
        Err(error) => return Err(error),
    };
    if let Err(error) = discover(graph, probe, left) {
        return Err(error);
    }
    if let Err(error) = discover(graph, probe, right) {
        return Err(error);
    }
    if probe.next.is_empty() {
        Ok(ProbeResult::Sealed(probe.root))
    } else {
        Ok(ProbeResult::Pending)
    }
}

pub trait ComponentRequests {
    fn retain_component(&mut self, probe: ComponentProbe);
    fn release_component(&mut self, root: usize);
}

/// Service one visit and apply its result to the starting table.
pub fn advance_component<Host, Error>(
    host: &mut Host,
    mut probe: ComponentProbe,
) -> Result<(), Error>
where
    Host: ComponentGraph + TableClosure<Error> + ComponentRequests,
    Error: From<ComponentError>,
{
    match service_component(host, &mut probe)? {
        ProbeResult::Pending => host.retain_component(probe),
        ProbeResult::Retry(root) => {
            host.release_component(root);
            check_table(host, root)?;
        }
        ProbeResult::Busy(root) => host.release_component(root),
        ProbeResult::Sealed(root) => {
            host.release_component(root);
            host.seal(root)?;
        }
    }
    Ok(())
}

/// Fields used to take an active walk or start the next queued request.
pub trait ComponentAgenda<Error> {
    fn take_active_component(&mut self) -> Option<ComponentProbe>;
    fn take_waiting_component(&mut self) -> Option<usize>;
    fn component_stamp(&self) -> u64;
    fn has_component_work(&self) -> bool;
    fn schedule_component_visit(&mut self) -> Result<(), Error>;
    fn clear_component_ticket(&mut self);
}

fn finish_component_ticket<Host: ComponentAgenda<Error>, Error>(
    host: &mut Host,
) -> Result<(), Error> {
    if host.has_component_work() {
        host.schedule_component_visit()?;
    } else {
        host.clear_component_ticket();
    }
    Ok(())
}

fn visit_component_ticket<Host, Error>(host: &mut Host, probe: ComponentProbe) -> Result<(), Error>
where
    Host: ComponentGraph + TableClosure<Error> + ComponentRequests + ComponentAgenda<Error>,
    Error: From<ComponentError>,
{
    advance_component(host, probe)?;
    finish_component_ticket(host)
}

/// Continue the active walk or start one waiting root. A successful visit
/// keeps at most one closure ticket for the remaining work.
pub fn service_component_ticket<Host, Error>(host: &mut Host, invalid: Error) -> Result<(), Error>
where
    Host: ComponentGraph + TableClosure<Error> + ComponentRequests + ComponentAgenda<Error>,
    Error: From<ComponentError>,
{
    let probe = match host.take_active_component() {
        Some(probe) => probe,
        None => {
            let root = host.take_waiting_component().ok_or(invalid)?;
            if host.sealed(root)? || host.row_work(root) != 0 {
                host.release_component(root);
                return finish_component_ticket(host);
            }
            let stamp = host.component_stamp();
            begin_component(host, root, stamp)?
        }
    };
    visit_component_ticket(host, probe)
}
