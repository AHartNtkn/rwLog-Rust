//! Exact cells on the checked, postorder relational DAG. Open cells carry
//! no negative information. Completed cells are immutable and may be used
//! by any later parent, including a resolved call or a converse.
pub type Term = (u8, usize, usize);
pub type Record = (u8, usize, usize, usize, usize);

pub trait Source {
    fn record(&self, position: usize) -> Option<Record>;
    fn terms(&self) -> &[Term];
    fn ground(&self) -> &[bool];
}

#[derive(Clone, Copy)]
pub enum Cell {
    Open,
    Empty,
    Point(usize, usize),
    Identity,
    /// Independent choice of constructor applied to an earlier product.
    /// None denotes the identity tail. The last flag flips the interface.
    Product(usize, usize, Option<usize>, bool),
}

impl Cell {
    pub fn converse(self) -> Self {
        match self {
            Self::Point(x, y) => Self::Point(y, x),
            Self::Product(a, b, tail, flipped) => Self::Product(a, b, tail, !flipped),
            other => other,
        }
    }

    fn union(self, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, value) => value,
            (value, Self::Empty) => value,
            (Self::Product(a, b, None, x), Self::Product(c, d, None, y)) => {
                if a == b && c == d && x == y {
                    Self::Product(a, c, None, x)
                } else {
                    Self::Open
                }
            }
            _ => Self::Open,
        }
    }

    fn compose(self, position: usize, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, _) => Self::Empty,
            (_, Self::Empty) => Self::Empty,
            (Self::Identity, value) => value,
            (value, Self::Identity) => value,
            (Self::Product(_, _, _, false), Self::Product(a, b, None, false)) => {
                Self::Product(a, b, Some(position), false)
            }
            _ => Self::Open,
        }
    }
}

/// One pending point restriction. The original point is retained until
/// every coordinate has been checked. No candidate words are allocated.
#[derive(Clone, Copy)]
pub struct Probe {
    point: (usize, usize),
    base: usize,
    current: usize,
    layer: Cell,
}

#[derive(Clone, Copy)]
pub enum Decision {
    Done(Cell),
    More(Probe),
}

fn restrict(x: usize, y: usize, value: Cell) -> Decision {
    match value {
        Cell::Empty => Decision::Done(Cell::Empty),
        Cell::Product(_, _, _, flipped) => Decision::More(Probe {
            point: (x, y),
            base: if flipped { y } else { x },
            current: if flipped { x } else { y },
            layer: value,
        }),
        Cell::Identity => {
            if x == y {
                Decision::Done(Cell::Point(x, y))
            } else {
                Decision::Done(Cell::Empty)
            }
        }
        _ => Decision::Done(Cell::Open),
    }
}

fn meet(left: Cell, right: Cell) -> Decision {
    match (left, right) {
        (Cell::Empty, _) => Decision::Done(Cell::Empty),
        (_, Cell::Empty) => Decision::Done(Cell::Empty),
        (Cell::Point(x, y), other) => restrict(x, y, other),
        (other, Cell::Point(x, y)) => restrict(x, y, other),
        _ => Decision::Done(Cell::Open),
    }
}

fn read(cells: &[Cell], id: usize) -> Cell {
    match cells.get(id) {
        Some(&value) => value,
        None => Cell::Open,
    }
}

impl Probe {
    pub fn step(self, terms: &[Term], cells: &[Cell]) -> Decision {
        let Cell::Product(a, b, tail, _) = self.layer else {
            return Decision::Done(Cell::Open);
        };
        let Some(&(tag, head, arg)) = terms.get(self.current) else {
            return Decision::Done(Cell::Open);
        };
        if tag != 2 {
            return Decision::Done(Cell::Empty);
        }
        let Some(&(kind, name, _)) = terms.get(head) else {
            return Decision::Done(Cell::Open);
        };
        if kind != 1 || (a != name && b != name) {
            return Decision::Done(Cell::Empty);
        }
        match tail {
            Some(id) => Decision::More(Probe {
                current: arg,
                layer: read(cells, id),
                ..self
            }),
            None => {
                if self.base == arg {
                    Decision::Done(Cell::Point(self.point.0, self.point.1))
                } else {
                    Decision::Done(Cell::Empty)
                }
            }
        }
    }
}

pub(crate) fn leaf(terms: &[Term], ground: &[bool], x: usize, y: usize) -> Cell {
    if let Some(&true) = ground.get(x) {
        if let Some(&true) = ground.get(y) {
            return Cell::Point(x, y);
        }
    }
    let Some(&(0, _, _)) = terms.get(x) else {
        return Cell::Open;
    };
    if x == y {
        return Cell::Identity;
    }
    let Some(&(2, f, arg)) = terms.get(y) else {
        return Cell::Open;
    };
    if arg == x {
        if let Some(&(1, name, _)) = terms.get(f) {
            return Cell::Product(name, name, None, false);
        }
    }
    Cell::Open
}

fn lower(cells: &[Cell], terms: &[Term], ground: &[bool], record: Record) -> Decision {
    let (op, x, y, first, end) = record;
    let value = match op {
        0 => Cell::Empty,
        1 => {
            if first == end {
                leaf(terms, ground, x, y)
            } else {
                Cell::Open
            }
        }
        2 => read(cells, x).union(read(cells, y)),
        3 => return meet(read(cells, x), read(cells, y)),
        4 => read(cells, x).compose(x, read(cells, y)),
        5 => read(cells, x).converse(),
        6 => read(cells, x),
        _ => Cell::Open,
    };
    Decision::Done(value)
}

pub struct Table {
    cells: Vec<Cell>,
    pending: Option<Probe>,
}

impl Table {
    pub fn new() -> Self {
        Self {
            cells: Vec::new(),
            pending: None,
        }
    }

    pub fn len(&self) -> usize {
        self.cells.len()
    }

    pub fn cell(&self, position: usize) -> Cell {
        read(&self.cells, position)
    }

    pub fn step<S: Source>(&mut self, source: &S) {
        let decision = match self.pending {
            Some(probe) => probe.step(source.terms(), &self.cells),
            None => match source.record(self.cells.len()) {
                Some(record) => lower(&self.cells, source.terms(), source.ground(), record),
                None => Decision::Done(Cell::Open),
            },
        };
        match decision {
            Decision::Done(value) => {
                self.cells.push(value);
                self.pending = None;
            }
            Decision::More(probe) => self.pending = Some(probe),
        }
    }
}
