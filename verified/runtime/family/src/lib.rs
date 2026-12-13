//! One scoped product over any number of factors, followed by projection.
//! The same descriptor format is used for source templates and solved DAGs.
//! No source variable number is used as an allocation size.

pub type Record = (u8, usize, usize);
pub type Span = (Vec<Record>, Vec<usize>, Vec<usize>);

/// Implemented by the indexed arena shared with relational demands.
pub trait Index {
    fn new() -> Self;
    fn get(&self, key: usize) -> Option<usize>;
    fn set(&mut self, key: usize, value: usize);
}

/// Concrete operations are the directly extracted term::direct::System.
pub trait Arena {
    fn new() -> Self;
    fn fresh(&mut self) -> usize;
    fn symbol(&mut self, name: usize) -> usize;
    fn apply(&mut self, left: usize, right: usize) -> usize;
    fn equate(&mut self, a: usize, b: usize);
    fn solve(&mut self) -> u8;
    fn inspect(&self, id: usize) -> Option<Record>;
}

/// Queries on the automaton and fixed vocabulary checked at startup.
pub trait Sorts {
    fn atom(&self, symbol: usize) -> Option<usize>;
    fn apply(&self, left: usize, right: usize) -> Option<usize>;
    fn column(&self, name: usize) -> Option<usize>;
    fn member(&self, column: usize, state: usize) -> Option<bool>;
    fn disequality(&self) -> Option<usize>;
}

#[derive(Clone, Copy)]
enum Visit {
    Enter(usize),
    Build(usize, usize, usize),
    Link(usize, usize),
}

/// The cache is local to one factor instance on input, and to the whole
/// joint binding environment on output. Every descriptor is visited once.
struct Walk<I> {
    stack: Vec<Visit>,
    memo: I,
}

impl<I: Index> Walk<I> {
    fn new() -> Self {
        Self {
            stack: Vec::new(),
            memo: I::new(),
        }
    }

    fn next(&mut self) -> Option<Visit> {
        let end = self.stack.len();
        if end == 0 {
            return None;
        }
        let item = self.stack[end - 1];
        self.stack.resize(end - 1, item);
        Some(item)
    }

    fn children(&mut self, id: usize, left: usize, right: usize) {
        self.stack.push(Visit::Build(id, left, right));
        self.stack.push(Visit::Enter(right));
        self.stack.push(Visit::Enter(left));
    }

    fn import<A: Arena>(&mut self, arena: &mut A, terms: &[Record]) {
        match self.next() {
            None => (),
            Some(Visit::Enter(id)) => {
                if self.memo.get(id).is_some() {
                    return;
                }
                let (tag, x, y) = terms[id];
                match tag {
                    0 => self.memo.set(id, arena.fresh()),
                    1 => self.memo.set(id, arena.symbol(x)),
                    _ => self.children(id, x, y),
                }
            }
            Some(Visit::Build(id, left, right)) => {
                if let (Some(x), Some(y)) = (self.memo.get(left), self.memo.get(right)) {
                    self.memo.set(id, arena.apply(x, y));
                }
            }
            Some(Visit::Link(_, _)) => (),
        }
    }
}

struct Output<I> {
    terms: Vec<Record>,
    columns: Vec<usize>,
    guards: Vec<usize>,
    atoms: I,
    applications: Vec<Option<I>>,
    states: Vec<Option<usize>>,
    ground: Vec<bool>,
    width: usize,
}

impl<I: Index> Output<I> {
    fn new() -> Self {
        Self {
            terms: Vec::new(),
            columns: Vec::new(),
            guards: Vec::new(),
            atoms: I::new(),
            applications: Vec::new(),
            states: Vec::new(),
            ground: Vec::new(),
            width: 0,
        }
    }

    fn append(&mut self, term: Record, ground: bool, state: Option<usize>) -> usize {
        let id = self.terms.len();
        self.terms.push(term);
        self.applications.push(None);
        self.states.push(state);
        self.ground.push(ground);
        id
    }

    fn variable(&mut self) -> usize {
        let slot = self.width;
        self.width += 1;
        self.append((0, slot, 0), false, None)
    }

    fn symbol<S: Sorts>(&mut self, sorts: &S, name: usize) -> usize {
        if let Some(id) = self.atoms.get(name) {
            return id;
        }
        let id = self.append((1, name, 0), true, sorts.atom(name));
        self.atoms.set(name, id);
        id
    }

    fn application<S: Sorts>(&mut self, sorts: &S, x: usize, y: usize) -> usize {
        let id = self.terms.len();
        if self.applications[x].is_none() {
            self.applications[x] = Some(I::new());
        }
        if let Some(by_right) = &mut self.applications[x] {
            if let Some(old) = by_right.get(y) {
                return old;
            }
            by_right.set(y, id);
        }
        let state = match (self.states[x], self.states[y]) {
            (Some(left), Some(right)) => sorts.apply(left, right),
            _ => None,
        };
        self.append((2, x, y), self.ground[x] && self.ground[y], state)
    }

    /// Residuals, including a constraint with a variable operator, must be
    /// re-evaluated after the next restriction. Never interpret them as false.
    fn decide<S: Sorts>(&self, sorts: &S, guard: usize) -> Option<bool> {
        let (2, head, arg) = self.terms[guard] else {
            return None;
        };
        match self.terms[head] {
            (1, name, _) => match self.states[arg] {
                Some(state) => match sorts.column(name) {
                    Some(column) => sorts.member(column, state),
                    None => Some(false),
                },
                None => None,
            },
            (2, op, left) => {
                let (1, name, _) = self.terms[op] else {
                    return None;
                };
                let Some(neq) = sorts.disequality() else {
                    return None;
                };
                if neq != name {
                    return None;
                }
                if left == arg {
                    return Some(false);
                }
                if self.ground[left] && self.ground[arg] {
                    Some(true)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

pub struct Product<A, I> {
    arena: A,
    ports: usize,
    walk: Walk<I>,
    cursor: usize,
    guards: Vec<usize>,
    solved: bool,
    output: Output<I>,
}

impl<A: Arena, I: Index> Product<A, I> {
    pub fn new() -> Self {
        Self {
            arena: A::new(),
            ports: 0,
            walk: Walk::new(),
            cursor: 0,
            guards: Vec::new(),
            solved: false,
            output: Output::new(),
        }
    }

    /// The first allocations are the region variables. Equal port references
    /// in any two factor maps therefore impose the same equation target.
    pub fn allocate(&mut self, width: usize) -> bool {
        if self.ports == width {
            return true;
        }
        self.arena.fresh();
        self.ports += 1;
        false
    }

    /// One step importing a factor. The guard range can refer directly
    /// into the source tape. On completion the next factor gets a fresh memo.
    pub fn include(
        &mut self,
        terms: &[Record],
        columns: &[usize],
        guards: &[usize],
        first: usize,
        end: usize,
        arguments: &[usize],
    ) -> bool {
        if !self.walk.stack.is_empty() {
            self.walk.import(&mut self.arena, terms);
            return false;
        }
        let column = self.cursor < arguments.len();
        let root = if column {
            columns[self.cursor]
        } else {
            let offset = self.cursor - arguments.len();
            if offset == end - first {
                self.walk = Walk::new();
                self.cursor = 0;
                return true;
            }
            guards[first + offset]
        };
        if let Some(id) = self.walk.memo.get(root) {
            if column {
                self.arena.equate(arguments[self.cursor], id);
            } else {
                self.guards.push(id);
            }
            self.cursor += 1;
        } else {
            self.walk.stack.push(Visit::Enter(root));
        }
        false
    }

    fn project<S: Sorts>(&mut self, sorts: &S) -> bool {
        match self.walk.next() {
            Some(Visit::Enter(id)) => {
                if self.walk.memo.get(id).is_some() {
                    return true;
                }
                let Some((tag, x, y)) = self.arena.inspect(id) else {
                    return false;
                };
                match tag {
                    0 => self.walk.memo.set(id, self.output.variable()),
                    1 => self.walk.memo.set(id, self.output.symbol(sorts, x)),
                    2 => self.walk.children(id, x, y),
                    _ => {
                        self.walk.stack.push(Visit::Link(id, x));
                        self.walk.stack.push(Visit::Enter(x));
                    }
                }
            }
            Some(Visit::Build(id, left, right)) => {
                let (Some(x), Some(y)) = (self.walk.memo.get(left), self.walk.memo.get(right))
                else {
                    return false;
                };
                self.walk.memo.set(id, self.output.application(sorts, x, y));
            }
            Some(Visit::Link(id, target)) => {
                let Some(tip) = self.walk.memo.get(target) else {
                    return false;
                };
                self.walk.memo.set(id, tip);
            }
            None => return false,
        }
        true
    }

    /// Return 0 for pending, 1 for a solved family, 2 for refutation and
    /// 3 for a malformed system. A solved span keeps all residual guards.
    pub fn step<S: Sorts>(&mut self, sorts: &S, interface: &[usize]) -> u8 {
        if !self.solved {
            let result = self.arena.solve();
            if result != 1 {
                return result;
            }
            self.solved = true;
            return 0;
        }
        if !self.walk.stack.is_empty() {
            return if self.project(sorts) { 0 } else { 3 };
        }
        let column = self.cursor < interface.len();
        let root = if column {
            interface[self.cursor]
        } else {
            let offset = self.cursor - interface.len();
            if offset == self.guards.len() {
                return 1;
            }
            self.guards[offset]
        };
        if let Some(id) = self.walk.memo.get(root) {
            if column {
                self.output.columns.push(id);
            } else {
                match self.output.decide(sorts, id) {
                    Some(false) => return 2,
                    Some(true) => (),
                    None => self.output.guards.push(id),
                }
            }
            self.cursor += 1;
        } else {
            self.walk.stack.push(Visit::Enter(root));
        }
        0
    }

    pub fn finish(self) -> Span {
        (self.output.terms, self.output.columns, self.output.guards)
    }
}
