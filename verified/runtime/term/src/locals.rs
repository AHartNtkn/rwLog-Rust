//! Visit one immutable DAG descriptor to collect its local slot handles.

use crate::{Node, TermId};

pub trait LocalCollector {
    fn visit(&mut self, id: TermId) -> Option<bool>;
    fn variable(&mut self, slot: usize, id: TermId) -> bool;
    fn pop(frontier: &mut Vec<TermId>) -> Option<TermId>;
    fn reserve_children(frontier: &mut Vec<TermId>) -> bool;
}

pub enum LocalScan {
    Pending,
    Done,
    Invalid,
    Capacity,
}

pub fn step<Slots: LocalCollector>(
    nodes: &[Node],
    frontier: &mut Vec<TermId>,
    collector: &mut Slots,
) -> LocalScan {
    let Some(id) = Slots::pop(frontier) else {
        return LocalScan::Done;
    };
    match collector.visit(id) {
        Some(false) => return LocalScan::Pending,
        None => return LocalScan::Capacity,
        Some(true) => {}
    }
    match nodes.get(id) {
        Some(&Node::Var(slot)) => {
            if !collector.variable(slot, id) {
                return LocalScan::Capacity;
            }
        }
        Some(Node::Sym(_)) => {}
        Some(&Node::App(left, right)) if left < id && right < id => {
            if !Slots::reserve_children(frontier) {
                return LocalScan::Capacity;
            }
            frontier.push(right);
            frontier.push(left);
        }
        _ => return LocalScan::Invalid,
    }
    LocalScan::Pending
}
