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

pub enum Hop {
    Ready(Head),
    Link(View),
}

pub fn hop(nodes: &[Node], bindings: &[Option<View>], handle: View) -> Result<Hop, Error> {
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

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum JoinHead {
    Open,
    Symbol(usize),
    Application,
}

/// Use a binary-search result as a hint only. A rigid key must be read
/// from an actual column at the requested slot in this row.
pub fn checked_join_head(
    nodes: &[Node],
    columns: &[(usize, TermId)],
    slot: usize,
    candidate: Option<usize>,
) -> JoinHead {
    let Some(index) = candidate else {
        return JoinHead::Open;
    };
    let Some(&(found, term)) = columns.get(index) else {
        return JoinHead::Open;
    };
    if found != slot {
        return JoinHead::Open;
    }
    match nodes.get(term) {
        Some(Node::Sym(symbol)) => JoinHead::Symbol(*symbol),
        Some(Node::App(..)) => JoinHead::Application,
        _ => JoinHead::Open,
    }
}

/// Check the node returned by an arena lookup or append. Applications
/// must point to older handles, including when the descriptor exists.
pub fn checks_interned(nodes: &[Node], id: TermId, requested: Node) -> bool {
    match (nodes.get(id), requested) {
        (Some(&Node::Var(found)), Node::Var(slot)) => found == slot,
        (Some(&Node::Sym(found)), Node::Sym(symbol)) => found == symbol,
        (Some(&Node::App(found_left, found_right)), Node::App(left, right)) => {
            found_left == left && found_right == right && left < id && right < id
        }
        _ => false,
    }
}

/// Read the symbol and local slot of a unary constraint.
pub fn unary_local(nodes: &[Node], term: TermId) -> Option<(usize, usize)> {
    let Some(&Node::App(function, argument)) = nodes.get(term) else {
        return None;
    };
    let (Some(&Node::Sym(symbol)), Some(&Node::Var(slot))) =
        (nodes.get(function), nodes.get(argument))
    else {
        return None;
    };
    Some((symbol, slot))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_intern_results_keep_exact_descriptors_and_older_children() {
        let rows = [Node::Var(4), Node::App(0, 0), Node::App(2, 0), Node::Sym(5)];
        assert!(checks_interned(&rows, 0, Node::Var(4)));
        assert!(!checks_interned(&rows, 0, Node::Var(5)));
        assert!(checks_interned(&rows, 1, Node::App(0, 0)));
        assert!(!checks_interned(&rows, 1, Node::App(0, 3)));
        assert!(!checks_interned(&rows, 2, Node::App(2, 0)));
        assert!(checks_interned(&rows, 3, Node::Sym(5)));
        assert!(!checks_interned(&rows, 4, Node::Sym(5)));
    }
}
