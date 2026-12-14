//! Inflationary finite relations on the checked instruction graph.
//! Each dependency reads the same retained relation, including backward
//! edges and consumers reached after the producer wrote a tuple.
use crate::family::{Record, Source};

pub trait Extent {
    fn nodes(&self) -> usize;
}

pub struct Store {
    pub(crate) bits: Vec<bool>,
}

impl Store {
    fn new() -> Self {
        Self { bits: Vec::new() }
    }

    pub fn has(&self, width: usize, node: usize, x: usize, y: usize) -> bool {
        if x >= width || y >= width || width == 0 {
            return false;
        }
        if node >= self.bits.len() / width / width {
            return false;
        }
        self.bits[(node * width + x) * width + y]
    }

    fn insert(&mut self, key: usize) -> bool {
        if self.bits[key] {
            false
        } else {
            self.bits[key] = true;
            true
        }
    }

    fn fires(&self, width: usize, record: Record, x: usize, y: usize, m: usize) -> bool {
        let (op, a, b, _, _) = record;
        match op {
            1 => x == a && y == b,
            2 => self.has(width, a, x, y) || self.has(width, b, x, y),
            3 => self.has(width, a, x, y) && self.has(width, b, x, y),
            4 => self.has(width, a, x, m) && self.has(width, b, m, y),
            5 => self.has(width, a, y, x),
            6 => self.has(width, a, x, y),
            _ => false,
        }
    }
}

fn marked(flags: &[bool], id: usize) -> bool {
    if let Some(&yes) = flags.get(id) {
        yes
    } else {
        false
    }
}

pub(crate) fn admissible(ground: &[bool], record: Record) -> bool {
    let (op, a, b, first, end) = record;
    if op != 1 {
        return true;
    }
    first == end && marked(ground, a) && marked(ground, b)
}

pub struct Tables {
    store: Store,
    next: usize,
    changed: bool,
    pub closed: bool,
    pub declined: bool,
}

impl Tables {
    pub fn new() -> Self {
        Self {
            store: Store::new(),
            next: 0,
            changed: false,
            closed: false,
            declined: false,
        }
    }

    /// The extra position supplies a join witness on a term-free tape.
    /// A size overflow declines this representation without claiming closure.
    pub fn step<S: Source + Extent>(&mut self, source: &S) {
        if self.closed || self.declined {
            return;
        }
        let n = source.nodes();
        let d = source.terms().len();
        if n == 0 || d == usize::MAX {
            self.declined = true;
            return;
        }
        let w = d + 1;
        if n > usize::MAX / w / w / w {
            self.declined = true;
            return;
        }
        let cells = n * w * w;
        if self.store.bits.len() < cells {
            self.store.bits.push(false);
            return;
        }
        let key = self.next / w;
        let i = key / w / w;
        let x = key / w % w;
        let y = key % w;
        let m = self.next % w;
        let Some(record) = source.record(i) else {
            self.declined = true;
            return;
        };
        if !admissible(source.ground(), record) {
            self.declined = true;
            return;
        }
        if self.store.fires(w, record, x, y, m) && self.store.insert(key) {
            self.changed = true;
        }
        self.next += 1;
        if self.next == cells * w {
            self.closed = !self.changed;
            self.changed = false;
            self.next = 0;
        }
    }

    pub fn store(&self) -> &Store {
        &self.store
    }
}
