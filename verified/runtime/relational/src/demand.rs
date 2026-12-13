//! Demand-driven finite factors for the scoped planner. A region is solved
//! once per checked query. A parent consumes projected rows through its own
//! port map. Unsupported obligations never become proofs of emptiness.

use crate::index::{Index, Radix};
use crate::join::{self, Join};
use crate::planner::{Planner, Predicate, Region, Source};
use crate::trie::Trie;

/// The protected unit already classifies a pattern in its fixed sort scope.
/// None leaves the factor open, false denotes the empty relation.
pub trait Patterns {
    fn inhabited(&self, origin: usize) -> Option<bool>;
}

struct Rows {
    key: Trie,
    seen: Radix,
    delta: Vec<Vec<usize>>,
}

impl Rows {
    fn new() -> Self {
        let mut key = Trie::new();
        key.root();
        Self {
            key,
            seen: Radix::new(),
            delta: Vec::new(),
        }
    }

    fn insert(&mut self, row: Vec<usize>) {
        let at = self.key.path(0, &row);
        if self.seen.get(at).is_none() {
            self.seen.insert(at, self.delta.len());
            self.delta.push(row);
        }
    }
}

/// Translate an argument map to trie column order once per input factor.
/// Scoped lowering gives each factor distinct argument ports.
fn column_order(arguments: &[usize]) -> Vec<usize> {
    let mut order = Vec::new();
    let mut i = 0;
    while i < arguments.len() {
        order.push(i);
        let mut j = i;
        while j > 0 && arguments[order[j - 1]] > arguments[i] {
            order[j] = order[j - 1];
            j -= 1;
        }
        order[j] = i;
        i += 1;
    }
    order
}

#[derive(Clone, Copy)]
struct Edge {
    region: usize,
    inline: bool,
}

struct Input {
    arena: Trie,
    root: usize,
    order: Vec<usize>,
    pending: Vec<Edge>,
    offset: usize,
}

impl Input {
    fn new() -> Self {
        Self {
            arena: Trie::new(),
            root: 0,
            order: Vec::new(),
            pending: Vec::new(),
            offset: 0,
        }
    }

    fn feed(&mut self, tuple: &[usize]) {
        let mut at = self.root;
        let mut i = 0;
        while i < self.order.len() {
            at = self.arena.extend(at, tuple[self.order[i]]);
            i += 1;
        }
    }

    fn include<P: Patterns>(&mut self, patterns: &P, predicate: &Predicate) -> bool {
        match predicate {
            Predicate::Empty => (),
            Predicate::Pattern { origin, terms, .. } => match patterns.inhabited(*origin) {
                Some(true) => self.feed(terms),
                Some(false) => (),
                None => return false,
            },
            Predicate::Choice(ids) => {
                let mut i = ids.len();
                while i > 0 {
                    i -= 1;
                    self.pending.push(Edge {
                        region: ids[i],
                        inline: true,
                    });
                }
            }
            Predicate::Call(id) => self.pending.push(Edge {
                region: *id,
                inline: false,
            }),
        }
        true
    }
}

struct Task {
    region: usize,
    factor: usize,
    input: Input,
    join: Join,
    supported: bool,
}

/// A task is live exactly while its demand is waiting for inputs or joining.
/// Only its projected output survives after the task leaves the stack.
enum State {
    Active,
    Sealed,
    Unsupported,
}

struct Table {
    state: State,
    rows: Rows,
}

pub struct Execution {
    plan: Planner,
    table_at: Radix,
    tables: Vec<Table>,
    stack: Vec<Option<Task>>,
    height: usize,
}

impl Execution {
    pub fn new(root: usize) -> Self {
        Self {
            plan: Planner::new(root),
            table_at: Radix::new(),
            tables: Vec::new(),
            stack: Vec::new(),
            height: 0,
        }
    }

    pub fn available(&self) -> bool {
        self.tables.is_empty() || self.height > 0
    }

    fn demand(&mut self, region: usize) {
        self.table_at.insert(region, self.tables.len());
        self.tables.push(Table {
            state: State::Active,
            rows: Rows::new(),
        });
        let task = Some(Task {
            region,
            factor: 0,
            input: Input::new(),
            join: Join::new(),
            supported: true,
        });
        if self.height < self.stack.len() {
            self.stack[self.height] = task;
        } else {
            self.stack.push(task);
        }
        self.height += 1;
    }

    /// Flatten unshared union branches directly into the caller's trie.
    /// Calls are memoized even when they reference simple choices.
    fn inline(edge: Edge, region: &Region) -> bool {
        if !edge.inline || region.factors.len() != 1 {
            return false;
        }
        let factor = &region.factors[0];
        if matches!(factor.predicate, Predicate::Call(_)) {
            return false;
        }
        if region.interface.len() != factor.arguments.len() {
            return false;
        }
        let mut i = 0;
        while i < region.interface.len() {
            if region.interface[i] != factor.arguments[i] {
                return false;
            }
            i += 1;
        }
        true
    }

    fn tick<P: Patterns>(&mut self, patterns: &P) -> (bool, bool) {
        if self.height == 0 {
            self.demand(0);
            return (false, false);
        }
        let depth = self.height - 1;
        let Some(task) = &mut self.stack[depth] else {
            return (false, false);
        };
        let Some(region) = self.plan.region(task.region) else {
            return (false, false);
        };
        let count = task.input.pending.len();
        if count > 0 {
            let edge = task.input.pending[count - 1];
            let id = edge.region;
            let Some(child) = self.plan.region(id) else {
                return (false, false);
            };
            if Self::inline(edge, child) {
                task.input.pending.resize(count - 1, edge);
                task.supported &= task.input.include(patterns, &child.factors[0].predicate);
                return (false, false);
            }
            let Some(index) = self.table_at.get(id) else {
                self.demand(id);
                return (false, false);
            };
            let table = &self.tables[index];
            match table.state {
                State::Active | State::Unsupported => task.supported = false,
                State::Sealed => {
                    if task.input.offset < table.rows.delta.len() {
                        task.input.feed(&table.rows.delta[task.input.offset]);
                        task.input.offset += 1;
                        return (false, false);
                    }
                }
            }
            task.input.offset = 0;
            task.input.pending.resize(count - 1, edge);
            return (false, false);
        }
        if task.factor < region.factors.len() {
            let factor = &region.factors[task.factor];
            task.input.order = column_order(&factor.arguments);
            task.input.root = task.input.arena.root();
            task.join.add_factor(task.input.root);
            task.supported &= task.input.include(patterns, &factor.predicate);
            task.factor += 1;
            return (false, false);
        }
        let Some(table) = self.table_at.get(task.region) else {
            return (false, false);
        };
        if task.supported {
            match task.join.step(region, &task.input.arena) {
                join::JoinStep::Pending => return (false, false),
                join::JoinStep::Probe => return (true, false),
                join::JoinStep::Reuse => return (false, true),
                join::JoinStep::Row(row) => {
                    self.tables[table].rows.insert(row);
                    return (false, false);
                }
                join::JoinStep::Exhausted => self.tables[table].state = State::Sealed,
            }
        } else {
            self.tables[table].state = State::Unsupported;
        }
        self.stack[depth] = None;
        self.height = depth;
        (false, false)
    }

    /// The counters measure candidate probes and separator reuses on this grant.
    pub fn advance<S: Source + Patterns>(&mut self, source: &S, credits: usize) -> (usize, usize) {
        let mut spent = 0;
        let mut probes = 0;
        let mut reuses = 0;
        while spent < credits {
            if !self.available() {
                break;
            }
            if let Some(position) = self.plan.request() {
                let Some(record) = source.record(position) else {
                    break;
                };
                self.plan.lower(record);
            } else {
                let (probe, reuse) = self.tick(source);
                if probe {
                    probes += 1;
                }
                if reuse {
                    reuses += 1;
                }
            }
            spent += 1;
        }
        (probes, reuses)
    }
}
