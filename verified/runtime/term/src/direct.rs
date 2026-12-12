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

#[cfg(test)]
mod tests {
    use super::*;

    fn at(term: usize, offset: usize) -> View {
        View { term, offset }
    }

    fn finish(matching: &mut Unifier, nodes: &[Node]) -> Status {
        for _ in 0..128 {
            let status = matching.step(nodes);
            if status != Status::Pending {
                return status;
            }
        }
        panic!("small scoped example must finish");
    }

    #[test]
    fn allocates_dense_slots_and_keeps_independent_operand_scopes() {
        let nodes = [Node::Var(0), Node::Sym(3)];
        let x = at(0, 0);
        let y = at(0, 1);
        let a = at(1, 0);
        let mut matching = Unifier::new(2, vec![(x, a), (y, x)]);
        assert!(matching.bindings().is_empty());
        assert_eq!(matching.step(&nodes), Status::Pending);
        assert_eq!(matching.bindings(), &[None]);
        assert_eq!(matching.step(&nodes), Status::Pending);
        assert_eq!(matching.bindings(), &[None, None]);
        assert_eq!(finish(&mut matching, &nodes), Status::Solved);
        assert_eq!(matching.into_bindings(), [Some(a), Some(x)]);
    }

    #[test]
    fn distinguishes_rigid_clash_cycle_and_malformed_source() {
        let nodes = [Node::Var(0), Node::Sym(3), Node::Sym(5), Node::App(1, 0)];
        let mut clash = Unifier::new(0, vec![(at(1, 0), at(2, 0))]);
        assert_eq!(finish(&mut clash, &nodes), Status::NoSolution);
        let mut cycle = Unifier::new(2, vec![(at(0, 0), at(3, 1)), (at(3, 0), at(0, 1))]);
        assert_eq!(finish(&mut cycle, &nodes), Status::NoSolution);
        let mut malformed = Unifier::new(0, vec![(at(0, 0), at(1, 0))]);
        assert_eq!(finish(&mut malformed, &nodes), Status::Malformed);
    }
}
