//! One bounded inspection of the left spine of a constraint term.

use crate::{Node, TermId};

#[derive(Clone, Copy)]
pub enum GuardScan {
    Root(TermId),
    Function(TermId, TermId),
    BinaryHead(TermId, TermId, TermId),
}

pub enum GuardShape {
    Pending(GuardScan),
    Open,
    Atom(usize),
    Unary(usize, TermId),
    Binary(usize, TermId, TermId),
    OverApplied,
    Invalid,
}

/// Inspect one stored descriptor. The scan retains operand handles across
/// pauses and needs at most three inspections to classify a guard head.
pub fn step(nodes: &[Node], symbols: usize, scan: GuardScan) -> GuardShape {
    let id = match scan {
        GuardScan::Root(root)
        | GuardScan::Function(root, _)
        | GuardScan::BinaryHead(root, _, _) => root,
    };
    match nodes.get(id) {
        Some(Node::Var(_)) => GuardShape::Open,
        Some(&Node::Sym(symbol)) if symbol < symbols => match scan {
            GuardScan::Root(_) => GuardShape::Atom(symbol),
            GuardScan::Function(_, right) => GuardShape::Unary(symbol, right),
            GuardScan::BinaryHead(_, left, right) => GuardShape::Binary(symbol, left, right),
        },
        Some(&Node::App(left, right)) if left < id && right < id => match scan {
            GuardScan::Root(_) => GuardShape::Pending(GuardScan::Function(left, right)),
            GuardScan::Function(_, last) => {
                GuardShape::Pending(GuardScan::BinaryHead(left, right, last))
            }
            GuardScan::BinaryHead(..) => GuardShape::OverApplied,
        },
        _ => GuardShape::Invalid,
    }
}
