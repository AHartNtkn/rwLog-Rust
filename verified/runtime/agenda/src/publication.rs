//! Cursor through a row's structural publication key.

use crate::delivery::{commit_publication, Committed, DeliveryError, DeliveryWork, Publication};
use crate::queue::{schedule, Fifo, Ticketed};
use crate::Outstanding;
use std::collections::HashMap;

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub enum KeyCell {
    Width(usize),
    Column(usize, usize),
    Constraint(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PublishPhase {
    Width,
    Column(usize),
    Constraint(usize),
    Finish,
}

/// The same row and initial ticket identify a publication across resumes.
pub struct RowPublication<Row> {
    pub id: u64,
    pub row: Row,
    pub path: usize,
    pub phase: PublishPhase,
}

pub enum PublicationProgress {
    Indexed { next_phase: PublishPhase },
    Duplicate,
    Published { row: usize },
}

pub trait PublicationHost<Row, Error> {
    fn advance_publication_key(
        &mut self,
        target: usize,
        path: usize,
        phase: PublishPhase,
        row: &Row,
    ) -> Result<Option<(usize, PublishPhase)>, Error>;
    fn resume_publication(
        &mut self,
        target: usize,
        state: RowPublication<Row>,
    ) -> Result<(), Error>;
    fn commit_publication_leaf(
        &mut self,
        target: usize,
        path: usize,
        row: Row,
    ) -> Result<Publication, Error>;
}

/// Service one key step or commit the completed path on the same table.
pub fn service_publication<Host: PublicationHost<Row, Error>, Row, Error>(
    host: &mut Host,
    target: usize,
    mut state: RowPublication<Row>,
) -> Result<PublicationProgress, Error> {
    if let Some((path, next_phase)) =
        host.advance_publication_key(target, state.path, state.phase, &state.row)?
    {
        state.path = path;
        state.phase = next_phase;
        host.resume_publication(target, state)?;
        return Ok(PublicationProgress::Indexed { next_phase });
    }
    Ok(
        match host.commit_publication_leaf(target, state.path, state.row)? {
            Publication::Duplicate => PublicationProgress::Duplicate,
            Publication::Appended { row, .. } => PublicationProgress::Published { row },
        },
    )
}

pub enum KeyStep {
    Cell(KeyCell, PublishPhase),
    Skip(PublishPhase),
    Finish,
}

type Edge = (usize, KeyCell);

pub trait EdgeIndex {
    fn find(&self, edge: Edge) -> Option<usize>;
    fn insert(&mut self, edge: Edge, child: usize);
}

impl EdgeIndex for HashMap<Edge, usize> {
    fn find(&self, edge: Edge) -> Option<usize> {
        self.get(&edge).copied()
    }

    fn insert(&mut self, edge: Edge, child: usize) {
        self.insert(edge, child);
    }
}

/// Append a child only on a missing edge, preserving existing path IDs.
pub fn descend<I: EdgeIndex>(
    leaves: &mut Vec<Option<usize>>,
    edges: &mut I,
    parent: usize,
    cell: KeyCell,
) -> Result<usize, DeliveryError> {
    let end = leaves.len();
    if parent >= end {
        return Err(DeliveryError::Invalid);
    }
    let edge = (parent, cell);
    if let Some(child) = edges.find(edge) {
        return Ok(child);
    }
    if end == usize::MAX {
        return Err(DeliveryError::Capacity);
    }
    leaves.push(None);
    edges.insert(edge, end);
    Ok(end)
}

/// Advance the held key path by one cell or separator. A finished key
/// is ready for the shared leaf commit.
pub fn advance_key<I: EdgeIndex>(
    leaves: &mut Vec<Option<usize>>,
    edges: &mut I,
    path: usize,
    width: usize,
    columns: &[(usize, usize)],
    constraints: &[usize],
    phase: PublishPhase,
) -> Result<Option<(usize, PublishPhase)>, DeliveryError> {
    match next_cell(width, columns, constraints, phase) {
        KeyStep::Cell(cell, next) => Ok(Some((descend(leaves, edges, path, cell)?, next))),
        KeyStep::Skip(next) => Ok(Some((path, next))),
        KeyStep::Finish => Ok(None),
    }
}

pub fn commit_leaf<Row>(
    leaves: &mut Vec<Option<usize>>,
    path: usize,
    rows: &mut Vec<Row>,
    readers: usize,
    row: Row,
    debt: Outstanding,
) -> Result<Committed, DeliveryError> {
    if path >= leaves.len() {
        return Err(DeliveryError::Invalid);
    }
    commit_publication(rows, &mut leaves[path], readers, row, debt)
}

fn blocks_publication(
    leaves: &[Option<usize>],
    path: usize,
    readers: usize,
    publications: usize,
    ticket: u64,
) -> bool {
    ticket == u64::MAX
        && readers > 0
        && publications > 0
        && path < leaves.len()
        && leaves[path].is_none()
}

/// Commit a row and schedule the preexisting reader prefix when it grew.
pub fn publish_leaf<Row, Work: DeliveryWork, Queue: Fifo<Ticketed<Work>>>(
    closed: bool,
    leaves: &mut Vec<Option<usize>>,
    path: usize,
    rows: &mut Vec<Row>,
    readers: usize,
    row: Row,
    debt: &mut Outstanding,
    source: usize,
    pending: &mut Queue,
    ticket: &mut u64,
) -> Result<Publication, DeliveryError> {
    if closed {
        return Err(DeliveryError::Invalid);
    }
    if blocks_publication(leaves, path, readers, debt.publications, *ticket) {
        return Err(DeliveryError::Capacity);
    }
    let committed = commit_leaf(leaves, path, rows, readers, row, *debt)?;
    *debt = committed.updated;
    match committed.publication {
        Publication::Appended { row, readers } => {
            if readers > 0 {
                *ticket = schedule(pending, *ticket, Work::wake(source, 0, readers))
                    .ok_or(DeliveryError::Capacity)?;
            }
            Ok(Publication::Appended { row, readers })
        }
        Publication::Duplicate => Ok(Publication::Duplicate),
    }
}

/// The table retains one edge index and a dense vector of leaf values.
pub struct RowIndex {
    leaves: Vec<Option<usize>>,
    edges: HashMap<Edge, usize>,
}

impl Default for RowIndex {
    fn default() -> Self {
        let mut leaves = Vec::new();
        leaves.push(None);
        Self {
            leaves,
            edges: HashMap::new(),
        }
    }
}

impl RowIndex {
    pub fn advance_key(
        &mut self,
        path: usize,
        width: usize,
        columns: &[(usize, usize)],
        constraints: &[usize],
        phase: PublishPhase,
    ) -> Result<Option<(usize, PublishPhase)>, DeliveryError> {
        advance_key(
            &mut self.leaves,
            &mut self.edges,
            path,
            width,
            columns,
            constraints,
            phase,
        )
    }

    pub fn publish<Row, Work: DeliveryWork, Queue: Fifo<Ticketed<Work>>>(
        &mut self,
        closed: bool,
        path: usize,
        rows: &mut Vec<Row>,
        readers: usize,
        row: Row,
        debt: &mut Outstanding,
        source: usize,
        pending: &mut Queue,
        ticket: &mut u64,
    ) -> Result<Publication, DeliveryError> {
        publish_leaf(
            closed,
            &mut self.leaves,
            path,
            rows,
            readers,
            row,
            debt,
            source,
            pending,
            ticket,
        )
    }
}

pub fn next_cell(
    width: usize,
    columns: &[(usize, usize)],
    constraints: &[usize],
    phase: PublishPhase,
) -> KeyStep {
    match phase {
        PublishPhase::Width => KeyStep::Cell(KeyCell::Width(width), PublishPhase::Column(0)),
        PublishPhase::Column(index) => {
            if index < columns.len() {
                let (slot, term) = columns[index];
                KeyStep::Cell(KeyCell::Column(slot, term), PublishPhase::Column(index + 1))
            } else {
                KeyStep::Skip(PublishPhase::Constraint(0))
            }
        }
        PublishPhase::Constraint(index) => {
            if index < constraints.len() {
                KeyStep::Cell(
                    KeyCell::Constraint(constraints[index]),
                    PublishPhase::Constraint(index + 1),
                )
            } else {
                KeyStep::Skip(PublishPhase::Finish)
            }
        }
        PublishPhase::Finish => KeyStep::Finish,
    }
}
