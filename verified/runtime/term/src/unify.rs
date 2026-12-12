use std::collections::BTreeSet;

use crate::evidence::{Event, Paths, Recording, Refutation, Solution};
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

/// The extracted kernel uses these four exact set operations on scoped views.
#[doc(hidden)]
pub trait OccursMemo {
    fn empty() -> Self;
    fn contains(&self, candidate: View) -> bool;
    fn remember(&mut self, candidate: View);
    fn discard_one(&mut self) -> bool;
}

#[doc(hidden)]
#[derive(Clone, Default)]
pub struct NativeMemo(BTreeSet<(usize, usize)>);

impl OccursMemo for NativeMemo {
    fn empty() -> Self {
        Self::default()
    }

    fn contains(&self, candidate: View) -> bool {
        self.0.contains(&(candidate.term, candidate.offset))
    }

    fn remember(&mut self, candidate: View) {
        self.0.insert((candidate.term, candidate.offset));
    }

    fn discard_one(&mut self) -> bool {
        self.0.pop_first().is_some()
    }
}

#[derive(Clone, Copy)]
enum ScanFrame {
    Visit(View, Option<usize>),
    // The children are discharged before this marker records absence.
    Finish(View),
}

/// An owned matching attempt. Reuse the same immutable arena when resuming.
#[derive(Clone)]
pub struct Unification<M = NativeMemo> {
    bindings: Bindings,
    pending: Vec<Equation>,
    occurs: Vec<ScanFrame>,
    phase: Phase,
    memo: M,
    evidence: Option<Recording>,
}

impl Unification {
    pub fn new(bindings: Bindings, equations: Vec<Equation>) -> Self {
        Self::with_memo(bindings, equations)
    }

    /// Optionally retain refutation evidence for a two-operand reference
    /// fusion. The left scope starts at zero and the right at `left_width`.
    pub fn new_reference(bindings: Bindings, equations: Vec<Equation>, left_width: usize) -> Self {
        let evidence = Recording::new(&equations, left_width);
        let mut state = Self::new(bindings, equations);
        state.evidence = evidence;
        state
    }
}

impl<M: OccursMemo> Unification<M> {
    fn with_memo(bindings: Bindings, equations: Vec<Equation>) -> Self {
        Self {
            bindings,
            pending: equations,
            occurs: Vec::new(),
            phase: Phase::Pending,
            memo: M::empty(),
            evidence: None,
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

    /// Return candidate contradiction evidence if the recorded run produced it.
    pub fn take_refutation(&mut self) -> Option<Refutation> {
        if !matches!(self.phase, Phase::Done(Status::NoSolution)) {
            return None;
        }
        self.evidence.take()?.finish()
    }

    /// Move out the equality ancestry after successful reference matching.
    pub fn take_solution_evidence(&mut self) -> Option<Solution> {
        if !matches!(self.phase, Phase::Done(Status::Solved)) {
            return None;
        }
        Some(self.evidence.take()?.solved())
    }

    fn note(&mut self, nodes: &[Node], event: Event) -> Paths {
        if let Some(evidence) = &mut self.evidence {
            if let Some(paths) = evidence.event(nodes, event) {
                return paths;
            }
            self.evidence = None;
        }
        Paths::default()
    }

    fn compare(
        &mut self,
        nodes: &[Node],
        left: View,
        left_head: Head,
        right: View,
        right_head: Head,
    ) -> Phase {
        if left.term == right.term && left.offset == right.offset {
            return Phase::Pending;
        }
        match (left_head, right_head) {
            (Head::Var(x), Head::Var(y)) if x == y => Phase::Pending,
            (Head::Var(x), _) => {
                let path = self
                    .note(
                        nodes,
                        Event::BeginOccurs {
                            right_variable: false,
                        },
                    )
                    .first;
                self.occurs.push(ScanFrame::Visit(right, path));
                Phase::Occurs(x, right)
            }
            (_, Head::Var(y)) => {
                let path = self
                    .note(
                        nodes,
                        Event::BeginOccurs {
                            right_variable: true,
                        },
                    )
                    .first;
                self.occurs.push(ScanFrame::Visit(left, path));
                Phase::Occurs(y, left)
            }
            (Head::Sym(x), Head::Sym(y)) if x == y => Phase::Pending,
            (Head::App(a, b), Head::App(c, d)) => {
                self.note(nodes, Event::Decompose(a, b, c, d));
                self.pending.push((b, d));
                self.pending.push((a, c));
                Phase::Pending
            }
            _ => {
                self.note(nodes, Event::Clash);
                Phase::Done(Status::NoSolution)
            }
        }
    }

    fn scan_occurs(&mut self, nodes: &[Node], slot: usize, rhs: View) -> Phase {
        match take_last(&mut self.occurs) {
            None => {
                // Clear one memo node per credit so the next binding starts fresh
                // without a single unbounded clear operation.
                if self.memo.discard_one() {
                    return Phase::Occurs(slot, rhs);
                }
                self.note(nodes, Event::Bind(slot));
                self.bindings[slot] = Some(rhs);
                Phase::Pending
            }
            Some(ScanFrame::Finish(candidate)) => {
                self.memo.remember(candidate);
                Phase::Occurs(slot, rhs)
            }
            Some(ScanFrame::Visit(candidate, path)) => {
                if self.memo.contains(candidate) {
                    return Phase::Occurs(slot, rhs);
                }
                match hop(nodes, &self.bindings, candidate) {
                    Ok(Hop::Link(next)) => {
                        let next_path = path.and_then(|parent| {
                            self.note(nodes, Event::OccursLink(parent, candidate, next))
                                .first
                        });
                        self.occurs.push(ScanFrame::Finish(candidate));
                        self.occurs.push(ScanFrame::Visit(next, next_path));
                        Phase::Occurs(slot, rhs)
                    }
                    Ok(Hop::Ready(Head::Var(found))) if found == slot => {
                        if let Some(end) = path {
                            self.note(nodes, Event::OccursFailure(end));
                        }
                        Phase::Done(Status::NoSolution)
                    }
                    Ok(Hop::Ready(Head::App(left, right))) => {
                        let paths = match path {
                            Some(parent) => {
                                self.note(nodes, Event::OccursChildren(parent, left, right))
                            }
                            None => Paths::default(),
                        };
                        self.occurs.push(ScanFrame::Finish(candidate));
                        self.occurs.push(ScanFrame::Visit(right, paths.second));
                        self.occurs.push(ScanFrame::Visit(left, paths.first));
                        Phase::Occurs(slot, rhs)
                    }
                    Ok(Hop::Ready(_)) => {
                        self.memo.remember(candidate);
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
                Some((left, right)) => {
                    self.note(nodes, Event::Begin);
                    Phase::Left(left, right)
                }
                None => Phase::Done(Status::Solved),
            },
            Phase::Left(left, right) => match hop(nodes, &self.bindings, left) {
                Ok(Hop::Link(next)) => {
                    self.note(nodes, Event::LeftLink(left, next));
                    Phase::Left(next, right)
                }
                Ok(Hop::Ready(head)) => Phase::Right(left, head, right),
                Err(_) => Phase::Done(Status::Malformed),
            },
            Phase::Right(left, head, right) => match hop(nodes, &self.bindings, right) {
                Ok(Hop::Link(next)) => {
                    self.note(nodes, Event::RightLink(right, next));
                    Phase::Right(left, head, next)
                }
                Ok(Hop::Ready(other)) => self.compare(nodes, left, head, right, other),
                Err(_) => Phase::Done(Status::Malformed),
            },
            Phase::Occurs(slot, rhs) => self.scan_occurs(nodes, slot, rhs),
            Phase::Done(status) => Phase::Done(status),
        };
    }

    /// Advance one phase transition per work credit. A pause retains the
    /// current equation, root walk, or occurs-check stack and memo.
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

pub fn take_solved_bindings<M: OccursMemo>(state: Unification<M>) -> Option<Bindings> {
    state.into_bindings()
}

pub fn unify(
    nodes: &[Node],
    bindings: Bindings,
    equations: Vec<Equation>,
    work: &mut usize,
) -> (Unification, Status) {
    unify_with_memo::<NativeMemo>(nodes, bindings, equations, work)
}

fn unify_with_memo<M: OccursMemo>(
    nodes: &[Node],
    bindings: Bindings,
    equations: Vec<Equation>,
    work: &mut usize,
) -> (Unification<M>, Status) {
    let mut state = Unification::with_memo(bindings, equations);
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

    fn resume_one_at_a_time(state: &mut Unification, nodes: &[Node], cap: usize) -> Status {
        for _ in 0..cap {
            let mut work = 1;
            let result = state.resume(nodes, &mut work);
            assert_eq!(work, 0);
            if result != Status::Paused {
                return result;
            }
            assert!(state.solved_bindings().is_none());
        }
        panic!("the example did not finish within the work cap");
    }

    #[test]
    fn scopes_remain_distinct_and_aliases_are_delayed() {
        let nodes = [Node::Var(0), Node::Sym(7)];
        let x = view(0, 0);
        let y = view(0, 1);
        let atom = view(1, 0);
        let mut state = Unification::new(vec![None; 2], vec![(y, atom), (x, y)]);
        assert_eq!(
            resume_one_at_a_time(&mut state, &nodes, 128),
            Status::Solved
        );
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
        assert_eq!(
            resume_one_at_a_time(&mut state, &nodes, 128),
            Status::NoSolution
        );
        assert_eq!(state.resume(&nodes, &mut 0), Status::NoSolution);
        assert!(state.into_bindings().is_none());
    }

    #[test]
    fn malformed_scope_and_forward_child_are_distinct_from_clash() {
        let nodes = [Node::Var(1), Node::App(0, 2), Node::Sym(7)];
        assert_eq!(read(&nodes, view(0, usize::MAX), 2), Err(Error::Malformed));
        assert_eq!(read(&nodes, view(1, 0), 2), Err(Error::Malformed));
        let mut state = Unification::new(vec![None; 2], vec![(view(1, 0), view(2, 0))]);
        assert_eq!(
            resume_one_at_a_time(&mut state, &nodes, 128),
            Status::Malformed
        );
    }

    fn repeated_ground_context(depth: usize) -> (Vec<Node>, usize) {
        let mut nodes = vec![Node::Var(0), Node::Var(1), Node::Sym(7)];
        let mut root = 2;
        for _ in 0..depth {
            nodes.push(Node::App(root, root));
            root += 1;
        }
        (nodes, root)
    }

    #[test]
    fn packed_occurs_search_reuses_completed_checks_across_pauses() {
        let depth = 48;
        let (nodes, root) = repeated_ground_context(depth);
        let rhs = view(root, 0);
        let mut state = Unification::new(vec![None; 2], vec![(view(0, 0), rhs)]);
        assert_eq!(
            resume_one_at_a_time(&mut state, &nodes, 4 * depth + 20),
            Status::Solved
        );
        assert_eq!(state.into_bindings(), Some(vec![Some(rhs), None]));
    }

    #[test]
    fn packed_occurs_search_still_checks_a_reachable_alias() {
        let depth = 48;
        let (mut nodes, root) = repeated_ground_context(depth);
        let rhs = view(nodes.len(), 0);
        nodes.push(Node::App(root, 1));
        let x = view(0, 0);
        let y = view(1, 0);
        let mut state = Unification::new(vec![None; 2], vec![(x, rhs), (y, x)]);
        assert_eq!(
            resume_one_at_a_time(&mut state, &nodes, 4 * depth + 30),
            Status::NoSolution
        );
        assert_eq!(state.resume(&nodes, &mut 0), Status::NoSolution);
    }

    #[test]
    fn occurs_memo_distinguishes_scopes_and_binding_phases() {
        let nodes = [
            Node::Var(0),
            Node::Var(1),
            Node::Var(2),
            Node::App(1, 2),
            Node::Sym(7),
            Node::App(0, 4),
        ];
        let x = view(0, 0);
        let y = view(1, 0);
        let z = view(2, 0);
        let q = view(0, 3);
        let mut state = Unification::new(vec![None; 4], vec![(x, view(3, 0)), (z, x), (y, q)]);
        assert_eq!(
            resume_one_at_a_time(&mut state, &nodes, 128),
            Status::NoSolution
        );
        let rhs = view(5, 0);
        let mut state = Unification::new(vec![None; 2], vec![(x, rhs), (y, rhs)]);
        assert_eq!(
            resume_one_at_a_time(&mut state, &nodes, 128),
            Status::NoSolution
        );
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
