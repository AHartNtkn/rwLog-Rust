use rwlog_term::{Node, TermId};

use crate::lowering::emit;

pub(crate) trait NodeIndex {
    fn find_node(&self, node: Node) -> Option<usize>;
    fn record_node(&mut self, node: Node, index: usize);
}

pub(crate) fn intern_node<I: NodeIndex>(
    nodes: &mut Vec<Node>,
    index: &mut I,
    node: Node,
) -> TermId {
    if let Some(existing) = index.find_node(node) {
        return existing;
    }
    if let Node::App(function, argument) = node {
        assert!(
            function < nodes.len() && argument < nodes.len(),
            "application children must already belong to this arena"
        );
    }
    let handle = emit(nodes, node);
    index.record_node(node, handle);
    handle
}

fn scope_width(widths: &[Option<usize>], node: Node) -> Option<usize> {
    match node {
        Node::Var(slot) => slot.checked_add(1),
        Node::Sym(_) => Some(0),
        Node::App(left, right) => match (widths.get(left), widths.get(right)) {
            (Some(&Some(left)), Some(&Some(right))) => {
                Some(if left < right { right } else { left })
            }
            _ => None,
        },
    }
}

pub(crate) fn intern_scoped<I: NodeIndex>(
    nodes: &mut Vec<Node>,
    index: &mut I,
    widths: &mut Vec<Option<usize>>,
    node: Node,
) -> TermId {
    let previous = nodes.len();
    let id = intern_node(nodes, index, node);
    if id == previous {
        let width = scope_width(widths, node);
        widths.push(width);
    }
    id
}

pub(crate) trait SymbolIndex<K> {
    fn find_symbol(&self, name: &str) -> Option<usize>;
    fn allocate_symbol(name: &str) -> K;
    fn share_symbol(key: &K) -> K;
    fn record_symbol(&mut self, key: K, handle: usize);
}

pub(crate) fn intern_name<K, I: SymbolIndex<K>>(
    names: &mut Vec<K>,
    index: &mut I,
    spelling: &str,
) -> usize {
    if let Some(existing) = index.find_symbol(spelling) {
        return existing;
    }
    let name = I::allocate_symbol(spelling);
    let handle = emit(names, I::share_symbol(&name));
    index.record_symbol(name, handle);
    handle
}
