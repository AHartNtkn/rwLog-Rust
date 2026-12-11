//! One credited transition of a memoized bottom-up walk over the term DAG.

use crate::{Node, TermId};

#[derive(Clone, Copy)]
pub enum GroundFrame {
    Visit(TermId),
    Apply(TermId, TermId, TermId),
}

pub trait Transitions {
    fn atom(&self, symbol: usize) -> Option<usize>;
    fn apply(&self, left: usize, right: usize) -> usize;
}

pub trait Storage {
    fn find(&self, term: TermId) -> Option<usize>;
    fn record(&mut self, term: TermId, state: usize) -> bool;
    fn pop(frames: &mut Vec<GroundFrame>) -> Option<GroundFrame>;
    fn reserve_branch(frames: &mut Vec<GroundFrame>) -> bool;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GroundProgress {
    Pending,
    Open,
    Done,
    Invalid,
    Capacity,
}

/// The arena and machine interpretation stay fixed for all retained states.
/// New arena nodes may be appended between calls.
pub fn step<M: Transitions, S: Storage>(
    nodes: &[Node],
    machine: &M,
    storage: &mut S,
    frames: &mut Vec<GroundFrame>,
) -> GroundProgress {
    let Some(frame) = S::pop(frames) else {
        return GroundProgress::Done;
    };
    let term = match frame {
        GroundFrame::Visit(term) | GroundFrame::Apply(term, _, _) => term,
    };
    if storage.find(term).is_some() {
        return GroundProgress::Pending;
    }
    let state = match frame {
        GroundFrame::Visit(term) => match nodes.get(term) {
            Some(Node::Var(_)) => return GroundProgress::Open,
            Some(Node::Sym(symbol)) => match machine.atom(*symbol) {
                Some(state) => state,
                None => return GroundProgress::Invalid,
            },
            Some(&Node::App(left, right)) if left < term && right < term => {
                if !S::reserve_branch(frames) {
                    return GroundProgress::Capacity;
                }
                frames.push(GroundFrame::Apply(term, left, right));
                frames.push(GroundFrame::Visit(right));
                frames.push(GroundFrame::Visit(left));
                return GroundProgress::Pending;
            }
            _ => return GroundProgress::Invalid,
        },
        GroundFrame::Apply(_, left, right) => match (storage.find(left), storage.find(right)) {
            (Some(left), Some(right)) => machine.apply(left, right),
            _ => return GroundProgress::Invalid,
        },
    };
    if storage.record(term, state) {
        GroundProgress::Pending
    } else {
        GroundProgress::Capacity
    }
}
