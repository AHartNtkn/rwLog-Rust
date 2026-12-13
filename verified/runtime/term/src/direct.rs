//! Directly extracted scoped unification for the protected reference lane.

use crate::view::{hop, Bindings, Head, Hop, Node, View};

pub type Equation = (View, View);

fn take_last<T: Copy>(stack: &mut Vec<T>) -> Option<T> {
    let length = stack.len();
    if length == 0 {
        return None;
    }
    let top = length - 1;
    let item = stack[top];
    stack.resize(top, item);
    Some(item)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Solved,
    NoSolution,
    Pending,
    Malformed,
}

#[derive(Clone, Copy)]
enum Phase {
    Pending,
    Left(View, View),
    Right(View, Head, View),
    Occurs(usize, View),
    Done(Status),
}

fn contains(memo: &[View], candidate: View) -> bool {
    let mut index = 0;
    while index < memo.len() {
        let seen = memo[index];
        if seen.term == candidate.term && seen.offset == candidate.offset {
            return true;
        }
        index += 1;
    }
    false
}

fn remember(memo: &mut Vec<View>, candidate: View) {
    if memo.len().checked_add(1).is_some() {
        memo.push(candidate);
    }
}

#[derive(Clone, Copy)]
enum ScanFrame {
    Visit(View),
    // The children are discharged before this marker records absence.
    Finish(View),
}

/// One mutable finite equation system with scoped views into an immutable arena.
struct Kernel {
    bindings: Bindings,
    pending: Vec<Equation>,
    occurs: Vec<ScanFrame>,
    phase: Phase,
    memo: Vec<View>,
}

impl Kernel {
    fn empty(equations: Vec<Equation>) -> Self {
        Self {
            bindings: Vec::new(),
            pending: equations,
            occurs: Vec::new(),
            phase: Phase::Pending,
            memo: Vec::new(),
        }
    }

    fn compare(&mut self, left: View, left_head: Head, right: View, right_head: Head) -> Phase {
        if left.term == right.term && left.offset == right.offset {
            return Phase::Pending;
        }
        match (left_head, right_head) {
            (Head::Var(x), Head::Var(y)) if x == y => Phase::Pending,
            (Head::Var(x), _) => {
                self.occurs.push(ScanFrame::Visit(right));
                Phase::Occurs(x, right)
            }
            (_, Head::Var(y)) => {
                self.occurs.push(ScanFrame::Visit(left));
                Phase::Occurs(y, left)
            }
            (Head::Sym(x), Head::Sym(y)) if x == y => Phase::Pending,
            (Head::App(a, b), Head::App(c, d)) => {
                self.pending.push((b, d));
                self.pending.push((a, c));
                Phase::Pending
            }
            _ => Phase::Done(Status::NoSolution),
        }
    }

    fn scan_occurs(&mut self, nodes: &[Node], slot: usize, rhs: View) -> Phase {
        match take_last(&mut self.occurs) {
            None => {
                if take_last(&mut self.memo).is_some() {
                    return Phase::Occurs(slot, rhs);
                }
                self.bindings[slot] = Some(rhs);
                Phase::Pending
            }
            Some(ScanFrame::Finish(candidate)) => {
                remember(&mut self.memo, candidate);
                Phase::Occurs(slot, rhs)
            }
            Some(ScanFrame::Visit(candidate)) => {
                if contains(&self.memo, candidate) {
                    return Phase::Occurs(slot, rhs);
                }
                match hop(nodes, &self.bindings, candidate) {
                    Ok(Hop::Link(next)) => {
                        self.occurs.push(ScanFrame::Finish(candidate));
                        self.occurs.push(ScanFrame::Visit(next));
                        Phase::Occurs(slot, rhs)
                    }
                    Ok(Hop::Ready(Head::Var(found))) if found == slot => {
                        Phase::Done(Status::NoSolution)
                    }
                    Ok(Hop::Ready(Head::App(left, right))) => {
                        self.occurs.push(ScanFrame::Finish(candidate));
                        self.occurs.push(ScanFrame::Visit(right));
                        self.occurs.push(ScanFrame::Visit(left));
                        Phase::Occurs(slot, rhs)
                    }
                    Ok(Hop::Ready(_)) => {
                        remember(&mut self.memo, candidate);
                        Phase::Occurs(slot, rhs)
                    }
                    Err(_) => Phase::Done(Status::Malformed),
                }
            }
        }
    }

    fn step(&mut self, nodes: &[Node]) {
        self.phase = match self.phase {
            Phase::Pending => match take_last(&mut self.pending) {
                Some((left, right)) => Phase::Left(left, right),
                None => Phase::Done(Status::Solved),
            },
            Phase::Left(left, right) => match hop(nodes, &self.bindings, left) {
                Ok(Hop::Link(next)) => Phase::Left(next, right),
                Ok(Hop::Ready(head)) => Phase::Right(left, head, right),
                Err(_) => Phase::Done(Status::Malformed),
            },
            Phase::Right(left, head, right) => match hop(nodes, &self.bindings, right) {
                Ok(Hop::Link(next)) => Phase::Right(left, head, next),
                Ok(Hop::Ready(other)) => self.compare(left, head, right, other),
                Err(_) => Phase::Done(Status::Malformed),
            },
            Phase::Occurs(slot, rhs) => self.scan_occurs(nodes, slot, rhs),
            Phase::Done(status) => Phase::Done(status),
        };
    }
}

/// The protected lane needs only dense bindings and a finite scoped match.
pub struct Unifier {
    width: usize,
    state: Kernel,
}

impl Unifier {
    pub fn has_room(&self) -> bool {
        self.state.pending.len().checked_add(2).is_some()
            && self.state.occurs.len().checked_add(2).is_some()
    }

    pub fn new(width: usize, equations: Vec<Equation>) -> Self {
        Self {
            width,
            state: Kernel::empty(equations),
        }
    }

    /// Allocate one blank slot or execute one matching transition.
    pub fn step(&mut self, nodes: &[Node]) -> Status {
        if self.state.bindings.len() < self.width {
            self.state.bindings.push(None);
            return Status::Pending;
        }
        self.state.step(nodes);
        match self.state.phase {
            Phase::Done(status) => status,
            _ => Status::Pending,
        }
    }

    pub fn bindings(&self) -> &[Option<View>] {
        &self.state.bindings
    }

    pub fn into_bindings(self) -> Bindings {
        self.state.bindings
    }
}

/// A region builds one equation system over all its ports. Dense variables
/// are allocated here, independently of the spelling of each source variable.
/// All views have offset zero because the arena already owns the joint scope.
pub struct System {
    nodes: Vec<Node>,
    solver: Unifier,
}

impl System {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            solver: Unifier::new(0, Vec::new()),
        }
    }

    pub fn fresh(&mut self) -> usize {
        let id = self.nodes.len();
        self.nodes.push(Node::Var(self.solver.width));
        self.solver.width += 1;
        id
    }

    pub fn symbol(&mut self, name: usize) -> usize {
        let id = self.nodes.len();
        self.nodes.push(Node::Sym(name));
        id
    }

    pub fn apply(&mut self, left: usize, right: usize) -> usize {
        let id = self.nodes.len();
        self.nodes.push(Node::App(left, right));
        id
    }

    pub fn equate(&mut self, left: usize, right: usize) {
        self.solver.state.pending.push((
            View {
                term: left,
                offset: 0,
            },
            View {
                term: right,
                offset: 0,
            },
        ));
    }

    /// None denotes a pending match. Malformed arenas cannot refute a demand.
    pub fn solve(&mut self) -> u8 {
        match self.solver.step(&self.nodes) {
            Status::Pending => 0,
            Status::Solved => 1,
            Status::NoSolution => 2,
            Status::Malformed => 3,
        }
    }

    /// A single dereference. Tag 3 is a link in the solved bindings.
    pub fn inspect(&self, term: usize) -> Option<(u8, usize, usize)> {
        match hop(
            &self.nodes,
            self.solver.bindings(),
            View { term, offset: 0 },
        ) {
            Ok(Hop::Link(next)) => Some((3, next.term, 0)),
            Ok(Hop::Ready(Head::Var(slot))) => Some((0, slot, 0)),
            Ok(Hop::Ready(Head::Sym(name))) => Some((1, name, 0)),
            Ok(Hop::Ready(Head::App(left, right))) => Some((2, left.term, right.term)),
            Err(_) => None,
        }
    }
}

impl Default for System {
    fn default() -> Self {
        Self::new()
    }
}
