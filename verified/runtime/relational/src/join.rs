//! Generic join over immutable prefix tries. At one variable, a demand is
//! the ordered vector of current prefixes of exactly its incident factors.

use crate::index::{Index, Radix};

use crate::trie::Trie;

/// Choose the shortest enumeration, including the empty projection.
pub fn pivot(arena: &Trie, prefixes: &[usize]) -> Option<usize> {
    let Some(&first) = prefixes.get(0) else {
        return None;
    };
    let mut best = first;
    let mut i = 1;
    while i < prefixes.len() {
        let next = prefixes[i];
        if arena.nodes[next].labels.len() < arena.nodes[best].labels.len() {
            best = next;
        }
        i += 1;
    }
    Some(best)
}

/// A value extends this partial assignment iff every incident relation
/// has that edge. Return the whole next frontier in incidence order.
pub fn restrict(arena: &Trie, prefixes: &[usize], value: usize) -> Option<Vec<usize>> {
    let mut children = Vec::new();
    let mut i = 0;
    while i < prefixes.len() {
        let Some(child) = arena.lookup(prefixes[i], value) else {
            return None;
        };
        children.push(child);
        i += 1;
    }
    Some(children)
}

/// All satisfying extensions of a single separator demand, built lazily.
/// The cached children share their entire suffix with the immutable input.
struct Fiber {
    prefixes: Vec<usize>,
    driver: usize,
    scanned: usize,
    answers: Vec<(usize, Vec<usize>)>,
}

impl Fiber {
    /// Examine at most one candidate. A rejected candidate advances the
    /// scan without changing the prefix that any reader can already see.
    fn probe(&mut self, arena: &Trie) -> bool {
        let Some(&value) = arena.nodes[self.driver].labels.get(self.scanned) else {
            return false;
        };
        self.scanned += 1;
        if let Some(children) = restrict(arena, &self.prefixes, value) {
            self.answers.push((value, children));
        }
        true
    }
}

#[derive(Clone, Copy)]
struct Frame {
    fiber: usize,
    next: usize,
}

pub struct Join {
    // One local cache per conjunction. Neither source nor factor arena
    // may change after the first demand is opened.
    keys: Trie,
    by_key: Radix,
    fibers: Vec<Fiber>,
    stack: Vec<Frame>,
    tips: Vec<usize>,
    values: Vec<usize>,
}

pub enum JoinStep {
    Pending,
    Probe,
    Reuse,
    Row(Vec<usize>),
    Exhausted,
}

fn gather(ids: &[usize], values: &[usize]) -> Vec<usize> {
    let mut row = Vec::new();
    let mut i = 0;
    while i < ids.len() {
        row.push(values[ids[i]]);
        i += 1;
    }
    row
}

fn scatter(ids: &[usize], values: &[usize], tips: &mut Vec<usize>) {
    let mut i = 0;
    while i < ids.len() {
        tips[ids[i]] = values[i];
        i += 1;
    }
}

/// A variable plus the entire ordered prefix vector. No hash equivalence,
/// no global assignment copy and no dependence on unrelated variables.
fn intern(keys: &mut Trie, variable: usize, prefixes: &[usize]) -> usize {
    let key = keys.extend(0, variable);
    keys.path(key, prefixes)
}

impl Join {
    pub fn new() -> Self {
        let mut keys = Trie::new();
        keys.root();
        Self {
            keys,
            by_key: Radix::new(),
            fibers: Vec::new(),
            stack: Vec::new(),
            tips: Vec::new(),
            values: Vec::new(),
        }
    }

    pub fn add_factor(&mut self, root: usize) -> usize {
        let id = self.tips.len();
        self.tips.push(root);
        id
    }

    fn open(&mut self, arena: &Trie, variable: usize, incident: &[usize]) -> JoinStep {
        let prefixes = gather(incident, &self.tips);
        let key = intern(&mut self.keys, variable, &prefixes);
        let (fiber, step) = match self.by_key.get(key) {
            Some(existing) => (existing, JoinStep::Reuse),
            None => {
                let Some(driver) = pivot(arena, &prefixes) else {
                    return JoinStep::Exhausted;
                };
                let id = self.fibers.len();
                self.by_key.insert(key, id);
                self.fibers.push(Fiber {
                    prefixes,
                    driver,
                    scanned: 0,
                    answers: Vec::new(),
                });
                (id, JoinStep::Pending)
            }
        };
        self.stack.push(Frame { fiber, next: 0 });
        step
    }

    /// One demand opening, candidate probe, descent or backtrack. At
    /// variable d, only the factors incident on d can change their tips.
    pub fn step(
        &mut self,
        incidence: &[Vec<usize>],
        interface: &[usize],
        arena: &Trie,
    ) -> JoinStep {
        let depth = self.values.len();
        if depth == incidence.len() {
            let row = gather(interface, &self.values);
            self.values.resize(depth - 1, 0);
            return JoinStep::Row(row);
        }
        let incident = &incidence[depth];
        if self.stack.len() == depth {
            return self.open(arena, depth, incident);
        }
        let frame = &mut self.stack[depth];
        let fiber = &mut self.fibers[frame.fiber];
        if frame.next < fiber.answers.len() {
            let (value, children) = &fiber.answers[frame.next];
            scatter(incident, children, &mut self.tips);
            self.values.push(*value);
            frame.next += 1;
            return JoinStep::Pending;
        }
        if fiber.probe(arena) {
            return JoinStep::Probe;
        }
        scatter(incident, &fiber.prefixes, &mut self.tips);
        let last = *frame;
        self.stack.resize(depth, last);
        if depth == 0 {
            JoinStep::Exhausted
        } else {
            self.values.resize(depth - 1, 0);
            JoinStep::Pending
        }
    }
}
