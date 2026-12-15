//! Scheduling across disjoint extraction units. Each port is instantiated
//! with the corresponding extracted Rust entry points in the driver theorem.

pub mod closure;
pub mod demand;
pub mod family;
pub mod leaf;
pub mod runtime;
pub mod select;
pub trait Protected {
    type Report;
    fn root(&self) -> usize;
    fn advance(&mut self, work: usize, available: bool) -> Self::Report;
    fn slots(report: &Self::Report) -> usize;
}

pub trait Relational<G> {
    fn new(root: usize) -> Self;
    fn available(&self) -> bool;
    fn advance(&mut self, source: &G, slots: usize) -> (usize, usize);
}

pub struct Cursor<G, R> {
    pub gate: G,
    graph: R,
}

impl<G: Protected, R: Relational<G>> Cursor<G, R> {
    pub fn start(gate: G) -> Self {
        let graph = R::new(gate.root());
        Self { gate, graph }
    }

    pub fn advance(&mut self, work: usize) -> (G::Report, usize, usize) {
        let report = self.gate.advance(work, self.graph.available());
        let (probes, reuses) = self.graph.advance(&self.gate, G::slots(&report));
        (report, probes, reuses)
    }
}

use family::{Cell, Source, Table};

/// Access to the protected receipt, in (spent, first, end) order.
pub trait Counters<T> {
    fn counters(&self, report: &T) -> (usize, usize, usize);
}

pub struct Query<G, R> {
    pub cursor: Cursor<G, R>,
    pub table: Table,
}

pub struct Receipt<T> {
    pub reference: T,
    pub probes: usize,
    pub reuses: usize,
    pub exact: bool,
    pub first: u128,
    pub end: u128,
}

pub enum Entry {
    Row(usize),
    Family(Cell),
    Missing,
}

impl Cell {
    pub fn exact(self) -> bool {
        !matches!(self, Self::Open)
    }

    fn width(self) -> u128 {
        match self {
            Self::Open | Self::Empty => 0,
            _ => 1,
        }
    }

    pub fn count(self, rows: usize) -> u128 {
        rows as u128 + self.width()
    }

    pub fn entry(self, rows: usize, index: usize) -> Entry {
        if index < rows {
            Entry::Row(index)
        } else if index == rows && self.width() != 0 {
            Entry::Family(self)
        } else {
            Entry::Missing
        }
    }
}

impl<G: Protected + Source + Counters<G::Report>, R: Relational<G>> Query<G, R> {
    pub fn start(gate: G) -> Self {
        Self {
            cursor: Cursor::start(gate),
            table: Table::new(),
        }
    }

    pub fn result(&self) -> Cell {
        self.table.cell(self.cursor.gate.root())
    }

    /// Until the root cell is decided, pair each service slot with one
    /// DAG instruction or one restriction step. Stop at the first possible
    /// publication, even when given a large grant. An unsupported root
    /// restores the normal batch size. A sealed result freezes the prefix.
    pub fn advance(&mut self, work: usize) -> Receipt<G::Report> {
        let root = self.cursor.gate.root();
        let old = self.table.cell(root);
        let compiling = self.table.len() <= root;
        let grant = if old.exact() {
            0
        } else if compiling && work != 0 {
            1
        } else {
            work
        };
        let (reference, probes, reuses) = self.cursor.advance(grant);
        let (spent, first, end) = self.cursor.gate.counters(&reference);
        if compiling && spent != 0 {
            self.table.step(&self.cursor.gate);
        }
        let new = self.table.cell(root);
        Receipt {
            reference,
            probes,
            reuses,
            exact: new.exact(),
            first: old.count(first),
            end: new.count(end),
        }
    }
}

/// Both status readout and advance receipts use this completion rule.
pub fn status<T>(exact: bool, protected: T, complete: T) -> T {
    if exact {
        complete
    } else {
        protected
    }
}
