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

pub enum ProbeAction {
    Wait,
    Continue,
    Activate(usize),
}

/// A sealed refutation selects the finite producer. An inconclusive probe
/// can only select the original instruction or continue to another candidate.
pub fn resolve_probe(
    closed: bool,
    empty: bool,
    original: usize,
    without_calls: usize,
    more: bool,
) -> ProbeAction {
    if !closed {
        ProbeAction::Wait
    } else if empty {
        ProbeAction::Activate(without_calls)
    } else if more {
        ProbeAction::Continue
    } else {
        ProbeAction::Activate(original)
    }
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
