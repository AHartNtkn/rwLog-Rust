pub type TermId = usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Node {
    Var(usize),
    Sym(usize),
    App(TermId, TermId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct View {
    pub term: TermId,
    pub offset: usize,
}

pub type Bindings = Vec<Option<View>>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Head {
    Var(usize),
    Sym(usize),
    App(View, View),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Malformed,
    Limit,
}

/// Inspect the root of a view without substituting its children.
pub fn read(nodes: &[Node], handle: View, width: usize) -> Result<Head, Error> {
    match nodes.get(handle.term) {
        Some(&Node::Var(slot)) => match handle.offset.checked_add(slot) {
            Some(index) if index < width => Ok(Head::Var(index)),
            _ => Err(Error::Malformed),
        },
        Some(&Node::Sym(symbol)) => Ok(Head::Sym(symbol)),
        Some(&Node::App(left, right)) if left < handle.term && right < handle.term => {
            Ok(Head::App(
                View {
                    term: left,
                    offset: handle.offset,
                },
                View {
                    term: right,
                    offset: handle.offset,
                },
            ))
        }
        _ => Err(Error::Malformed),
    }
}

pub(crate) enum Hop {
    Ready(Head),
    Link(View),
}

pub(crate) fn hop(nodes: &[Node], bindings: &[Option<View>], handle: View) -> Result<Hop, Error> {
    match read(nodes, handle, bindings.len())? {
        Head::Var(slot) => match bindings.get(slot) {
            Some(&Some(next)) => Ok(Hop::Link(next)),
            Some(&None) => Ok(Hop::Ready(Head::Var(slot))),
            None => Err(Error::Malformed),
        },
        head => Ok(Hop::Ready(head)),
    }
}

pub(crate) fn charge(work: &mut usize) -> bool {
    if *work == 0 {
        return false;
    }
    *work -= 1;
    true
}

/// Resolve only the root. Charge one credit per inspected node.
pub fn resolve(
    nodes: &[Node],
    bindings: &[Option<View>],
    mut handle: View,
    work: &mut usize,
) -> Result<View, Error> {
    let mut outcome = Err(Error::Limit);
    while charge(work) {
        match hop(nodes, bindings, handle) {
            Ok(Hop::Link(next)) => handle = next,
            Ok(Hop::Ready(_)) => {
                outcome = Ok(handle);
                break;
            }
            Err(reason) => {
                outcome = Err(reason);
                break;
            }
        }
    }
    outcome
}
