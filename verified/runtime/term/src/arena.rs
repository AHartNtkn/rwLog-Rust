//! Checked growth of a shared term arena.

use crate::{Node, TermId};

pub fn append(nodes: &mut Vec<Node>, node: Node) -> Option<TermId> {
    let id = nodes.len();
    if let Node::App(function, argument) = node {
        if function >= id || argument >= id {
            return None;
        }
    }
    nodes.push(node);
    Some(id)
}
