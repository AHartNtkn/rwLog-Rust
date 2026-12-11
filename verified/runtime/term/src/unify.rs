use crate::view::{charge, hop, Bindings, Head, Hop, Node, View};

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
    Paused,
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

/// An owned matching attempt. Reuse the same immutable arena when resuming.
#[derive(Clone)]
pub struct Unification {
    bindings: Bindings,
    pending: Vec<Equation>,
    occurs: Vec<View>,
    phase: Phase,
}

impl Unification {
    pub fn new(bindings: Bindings, equations: Vec<Equation>) -> Self {
        Self {
            bindings,
            pending: equations,
            occurs: Vec::new(),
            phase: Phase::Pending,
        }
    }

    pub fn solved_bindings(&self) -> Option<&[Option<View>]> {
        match self.phase {
            Phase::Done(Status::Solved) => Some(&self.bindings),
            _ => None,
        }
    }

    pub fn into_bindings(self) -> Option<Bindings> {
        match self.phase {
            Phase::Done(Status::Solved) => Some(self.bindings),
            _ => None,
        }
    }

    fn compare(&mut self, left: View, left_head: Head, right: View, right_head: Head) -> Phase {
        if left.term == right.term && left.offset == right.offset {
            return Phase::Pending;
        }
        match (left_head, right_head) {
            (Head::Var(x), Head::Var(y)) if x == y => Phase::Pending,
            (Head::Var(x), _) => {
                self.occurs.push(right);
                Phase::Occurs(x, right)
            }
            (_, Head::Var(y)) => {
                self.occurs.push(left);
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
                self.bindings[slot] = Some(rhs);
                Phase::Pending
            }
            Some(candidate) => match hop(nodes, &self.bindings, candidate) {
                Ok(Hop::Link(next)) => {
                    self.occurs.push(next);
                    Phase::Occurs(slot, rhs)
                }
                Ok(Hop::Ready(Head::Var(found))) if found == slot => {
                    Phase::Done(Status::NoSolution)
                }
                Ok(Hop::Ready(Head::App(left, right))) => {
                    self.occurs.push(right);
                    self.occurs.push(left);
                    Phase::Occurs(slot, rhs)
                }
                Ok(Hop::Ready(_)) => Phase::Occurs(slot, rhs),
                Err(_) => Phase::Done(Status::Malformed),
            },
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

    /// Advance one phase transition per work credit. A pause retains the
    /// current equation, root walk, or occurs-check stack.
    pub fn resume(&mut self, nodes: &[Node], work: &mut usize) -> Status {
        while let Phase::Pending | Phase::Left(..) | Phase::Right(..) | Phase::Occurs(..) =
            self.phase
        {
            if !charge(work) {
                break;
            }
            self.step(nodes);
        }
        match self.phase {
            Phase::Done(status) => status,
            _ => Status::Paused,
        }
    }
}

/// Move the delayed bindings from a completed, successful match.
pub fn take_solved_bindings(state: Unification) -> Option<Bindings> {
    state.into_bindings()
}

pub fn unify(
    nodes: &[Node],
    bindings: Bindings,
    equations: Vec<Equation>,
    work: &mut usize,
) -> (Unification, Status) {
    let mut state = Unification::new(bindings, equations);
    let status = state.resume(nodes, work);
    (state, status)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{read, resolve, Error};

    fn view(term: usize, offset: usize) -> View {
        View { term, offset }
    }

    fn resume_one_at_a_time(state: &mut Unification, nodes: &[Node]) -> Status {
        for _ in 0..128 {
            let mut work = 1;
            let result = state.resume(nodes, &mut work);
            if result != Status::Paused {
                return result;
            }
            assert_eq!(work, 0);
            assert!(state.solved_bindings().is_none());
        }
        panic!("the finite example did not finish");
    }

    #[test]
    fn scopes_remain_distinct_and_aliases_are_delayed() {
        let nodes = [Node::Var(0), Node::Sym(7)];
        let x = view(0, 0);
        let y = view(0, 1);
        let atom = view(1, 0);
        let mut state = Unification::new(vec![None; 2], vec![(y, atom), (x, y)]);
        assert_eq!(resume_one_at_a_time(&mut state, &nodes), Status::Solved);
        let bindings = state.into_bindings().unwrap();
        assert_eq!(bindings, [Some(y), Some(atom)]);
        let mut work = 3;
        assert_eq!(resolve(&nodes, &bindings, x, &mut work), Ok(atom));
        assert_eq!(work, 0);
    }

    #[test]
    fn paused_occurs_check_rejects_a_cycle_through_an_alias() {
        let nodes = [Node::Var(0), Node::Sym(7), Node::App(1, 0)];
        let x = view(0, 0);
        let y = view(0, 1);
        let wrapped_y = view(2, 1);
        let mut state = Unification::new(vec![None; 2], vec![(x, wrapped_y), (x, y)]);
        assert_eq!(resume_one_at_a_time(&mut state, &nodes), Status::NoSolution);
        assert_eq!(state.resume(&nodes, &mut 0), Status::NoSolution);
        assert!(state.into_bindings().is_none());
    }

    #[test]
    fn malformed_scope_and_forward_child_are_distinct_from_clash() {
        let nodes = [Node::Var(1), Node::App(0, 2), Node::Sym(7)];
        assert_eq!(read(&nodes, view(0, usize::MAX), 2), Err(Error::Malformed));
        assert_eq!(read(&nodes, view(1, 0), 2), Err(Error::Malformed));
        let mut state = Unification::new(vec![None; 2], vec![(view(1, 0), view(2, 0))]);
        assert_eq!(resume_one_at_a_time(&mut state, &nodes), Status::Malformed);
    }

    #[test]
    fn identical_scoped_dag_is_skipped_without_expanding_it() {
        let mut nodes = vec![Node::Var(0)];
        for node in 0..24 {
            nodes.push(Node::App(node, node));
        }
        let same = view(24, 0);
        let mut state = Unification::new(vec![None], vec![(same, same)]);
        let mut work = 4;
        assert_eq!(state.resume(&nodes, &mut work), Status::Solved);
        assert_eq!(work, 0);
        assert_eq!(state.solved_bindings(), Some(&[None][..]));
    }
}
