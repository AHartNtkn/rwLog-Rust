//! Dispatch over the same checked graph and publication prefix. A back edge
//! selects a finite component only if all leaves lie in the indexed domain.
use crate::closure::{admissible, Extent, Tables};
use crate::family::{Cell, Source};
use crate::{Counters, Entry, Protected, Query, Receipt, Relational};

pub fn recursive<S: Source + Extent>(source: &S) -> bool {
    let n = source.nodes();
    let d = source.terms().len();
    if d == usize::MAX {
        return false;
    }
    let w = d + 1;
    if n > usize::MAX / w / w / w {
        return false;
    }
    let mut cycle = false;
    let mut i = 0;
    while i < n {
        let Some(record) = source.record(i) else {
            cycle = false;
            break;
        };
        if !admissible(source.ground(), record) {
            cycle = false;
            break;
        }
        if record.0 == 6 && record.1 >= i {
            cycle = true;
        }
        i += 1;
    }
    cycle
}

pub struct Component<G> {
    pub gate: G,
    pub tables: Tables,
}

impl<G: Protected + Source + Extent + Counters<G::Report>> Component<G> {
    pub fn advance(&mut self, work: usize) -> Receipt<G::Report> {
        let old = self.tables.closed;
        let grant = if old || work == 0 { 0 } else { 1 };
        let reference = self.gate.advance(grant, true);
        let (spent, first, end) = self.gate.counters(&reference);
        if spent != 0 {
            self.tables.step(&self.gate);
        }
        Receipt {
            reference,
            probes: 0,
            reuses: 0,
            exact: self.tables.closed,
            first: count(first, old),
            end: count(end, self.tables.closed),
        }
    }
}

fn count(rows: usize, closed: bool) -> u128 {
    if closed {
        rows as u128 + 1
    } else {
        rows as u128
    }
}

pub enum Published {
    Previous(Entry),
    Relation,
}

pub enum Runtime<G, R> {
    Component(Component<G>),
    General(Query<G, R>),
}

impl<G: Protected + Source + Extent + Counters<G::Report>, R: Relational<G>> Runtime<G, R> {
    pub fn start(gate: G) -> Self {
        if recursive(&gate) {
            Self::Component(Component {
                gate,
                tables: Tables::new(),
            })
        } else {
            Self::General(Query::start(gate))
        }
    }

    pub fn gate(&self) -> &G {
        match self {
            Self::Component(c) => &c.gate,
            Self::General(q) => &q.cursor.gate,
        }
    }

    pub fn advance(&mut self, work: usize) -> Receipt<G::Report> {
        match self {
            Self::Component(c) => c.advance(work),
            Self::General(q) => q.advance(work),
        }
    }

    pub fn exact(&self) -> bool {
        match self {
            Self::Component(c) => c.tables.closed,
            Self::General(q) => q.result().exact(),
        }
    }

    pub fn count(&self, rows: usize) -> u128 {
        match self {
            Self::Component(c) => count(rows, c.tables.closed),
            Self::General(q) => q.result().count(rows),
        }
    }

    pub fn entry(&self, rows: usize, index: usize) -> Published {
        match self {
            Self::Component(c) => {
                if index == rows && c.tables.closed {
                    Published::Relation
                } else {
                    Published::Previous(Cell::Open.entry(rows, index))
                }
            }
            Self::General(q) => Published::Previous(q.result().entry(rows, index)),
        }
    }
}
