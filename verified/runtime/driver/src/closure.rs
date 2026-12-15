//! Shared table and FIFO of demand, publication and replay events.
use crate::demand::{self, Job, Slot};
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
}

pub(crate) fn marked(flags: &[bool], id: usize) -> bool {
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
    slots: Vec<Slot>,
    jobs: Vec<Job>,
    next: usize,
    pub closed: bool,
}

impl Tables {
    pub fn new() -> Self {
        let mut jobs = Vec::new();
        jobs.push(Job::Roots(0, 0));
        Self {
            store: Store::new(),
            slots: Vec::new(),
            jobs,
            next: 0,
            closed: false,
        }
    }

    /// One bucket allocation or one event per charged slot. The dispatch
    /// check bounds all addresses and queue lengths before service begins.
    pub fn step<S: Source + Extent>(&mut self, source: &S, root: usize) {
        if self.closed {
            return;
        }
        let w = source.terms().len() + 1;
        let cells = source.nodes() * w * w;
        if self.store.bits.len() < cells {
            self.store.bits.push(false);
            self.slots.push(Slot {
                asked: false,
                listeners: Vec::new(),
            });
            return;
        }
        let job = self.jobs[self.next];
        let (i, x, y) = demand::target(job, root);
        let index = (i * w + x) * w + y;
        let effect = demand::run(
            source,
            w,
            root,
            job,
            &self.slots[index],
            self.store.bits[index],
        );
        if effect.ask {
            self.slots[index].asked = true;
        }
        if effect.emit {
            self.store.bits[index] = true;
        }
        if let Some(c) = effect.listen {
            self.slots[index].listeners.push(c);
        }
        if let Some(a) = effect.first {
            self.jobs.push(a);
        }
        if let Some(b) = effect.second {
            self.jobs.push(b);
        }
        self.next += 1;
        self.closed = self.next == self.jobs.len();
    }

    pub fn store(&self) -> &Store {
        &self.store
    }
}
