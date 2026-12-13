//! Scoped relational regions with explicit internal and projected ports.

use crate::index::{Index, Radix};
use crate::queue::{Fifo, Queue};

/// Operation, operands, and guard range from a checked source instruction.
pub type Record = (u8, usize, usize, usize, usize);

/// Read the numeric instruction for one position in the checked source tape.
pub trait Source {
    fn record(&self, position: usize) -> Option<Record>;
}

pub enum Predicate {
    Empty,
    Pattern {
        terms: Vec<usize>,
        first_guard: usize,
        end_guard: usize,
    },
    Call(usize),
    Choice(Vec<usize>),
}

pub struct Factor {
    pub predicate: Predicate,
    pub arguments: Vec<usize>,
}

pub struct Region {
    pub interface: Vec<usize>,
    pub factors: Vec<Factor>,
    pub incidence: Vec<Vec<usize>>,
}

impl Region {
    fn binary() -> Self {
        let mut interface = Vec::new();
        interface.push(0);
        interface.push(1);
        let mut incidence = Vec::new();
        incidence.push(Vec::new());
        incidence.push(Vec::new());
        Self {
            interface,
            factors: Vec::new(),
            incidence,
        }
    }

    fn fresh(&mut self) -> usize {
        let slot = self.incidence.len();
        self.incidence.push(Vec::new());
        slot
    }

    fn factor(&mut self, predicate: Predicate, arguments: Vec<usize>) {
        let index = self.factors.len();
        let mut i = 0;
        while i < arguments.len() {
            self.incidence[arguments[i]].push(index);
            i += 1;
        }
        self.factors.push(Factor {
            predicate,
            arguments,
        });
    }
}

#[derive(Clone, Copy)]
pub struct Work {
    region: usize,
    source: usize,
    first: usize,
    last: usize,
}

pub struct Planner<M = Radix, Q = Queue<Work>> {
    frontier: Q,
    regions_at: M,
    regions: Vec<Region>,
}

impl Planner {
    pub fn new(root: usize) -> Self {
        Self::with_storage(root, Radix::new(), Queue::new())
    }
}

impl<M: Index, Q: Fifo<Work>> Planner<M, Q> {
    pub fn with_storage(root: usize, regions_at: M, frontier: Q) -> Self {
        let mut planner = Self {
            frontier,
            regions_at,
            regions: Vec::new(),
        };
        planner.reserve(root);
        planner
    }

    fn reserve(&mut self, source: usize) -> usize {
        if let Some(id) = self.regions_at.get(source) {
            return id;
        }
        let region = self.regions.len();
        self.regions_at.insert(source, region);
        self.regions.push(Region::binary());
        self.frontier.push(Work {
            region,
            source,
            first: 0,
            last: 1,
        });
        region
    }

    pub fn request(&self) -> Option<usize> {
        let Some(work) = self.frontier.front() else {
            return None;
        };
        Some(work.source)
    }

    pub fn region(&self, id: usize) -> Option<&Region> {
        self.regions.get(id)
    }

    pub fn advance<S: Source>(&mut self, source: &S, credits: usize) {
        let mut consumed = 0;
        while consumed < credits {
            let Some(position) = self.request() else {
                return;
            };
            let Some(record) = source.record(position) else {
                return;
            };
            self.lower(record);
            consumed += 1;
        }
    }

    /// Apply one source instruction to the front of the lowering queue.
    pub fn lower(&mut self, (op, left, right, first_guard, end_guard): Record) {
        let Some(work) = self.frontier.take() else {
            return;
        };
        let predicate = match op {
            0 => Predicate::Empty,
            1 => {
                let mut terms = Vec::new();
                terms.push(left);
                terms.push(right);
                Predicate::Pattern {
                    terms,
                    first_guard,
                    end_guard,
                }
            }
            2 => {
                let first = self.reserve(left);
                let second = self.reserve(right);
                let mut alternatives = Vec::new();
                alternatives.push(first);
                alternatives.push(second);
                Predicate::Choice(alternatives)
            }
            3 => {
                self.frontier.push(Work {
                    source: left,
                    ..work
                });
                self.frontier.push(Work {
                    source: right,
                    ..work
                });
                return;
            }
            4 => {
                let middle = self.regions[work.region].fresh();
                self.frontier.push(Work {
                    source: left,
                    last: middle,
                    ..work
                });
                self.frontier.push(Work {
                    source: right,
                    first: middle,
                    ..work
                });
                return;
            }
            5 => {
                self.frontier.push(Work {
                    source: left,
                    first: work.last,
                    last: work.first,
                    ..work
                });
                return;
            }
            6 => Predicate::Call(self.reserve(left)),
            _ => return,
        };
        let mut arguments = Vec::new();
        arguments.push(work.first);
        arguments.push(work.last);
        self.regions[work.region].factor(predicate, arguments);
    }
}
