//! Cursor through a row's structural publication key.

use crate::delivery::{commit_publication, Committed, DeliveryError};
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

/// The table retains one edge index and a dense vector of leaf values.
pub struct RowIndex {
    leaves: Vec<Option<usize>>,
    edges: HashMap<Edge, usize>,
}

impl Default for RowIndex {
    fn default() -> Self {
        Self {
            leaves: vec![None],
            edges: HashMap::new(),
        }
    }
}

impl RowIndex {
    pub fn step(&mut self, parent: usize, cell: KeyCell) -> Result<usize, DeliveryError> {
        descend(&mut self.leaves, &mut self.edges, parent, cell)
    }

    pub fn commit<Row>(
        &mut self,
        path: usize,
        rows: &mut Vec<Row>,
        readers: usize,
        row: Row,
        debt: Outstanding,
    ) -> Result<Committed, DeliveryError> {
        commit_leaf(&mut self.leaves, path, rows, readers, row, debt)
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
