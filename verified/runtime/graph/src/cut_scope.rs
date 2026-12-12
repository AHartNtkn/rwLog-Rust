//! Scope-preserving graph sharing for completion probes across named calls.

use crate::{
    interning::{intern_scoped, NodeIndex},
    lowering::emit,
    Instruction,
};
use rwlog_term::{Node, TermId};

struct Order {
    parents: Vec<Vec<usize>>,
    pending: Vec<usize>,
    ready: Vec<usize>,
}

impl Order {
    fn new(source: &[Instruction]) -> Self {
        let mut order = Self {
            parents: vec![Vec::new(); source.len()],
            pending: vec![0; source.len()],
            ready: Vec::new(),
        };
        for (node, &instruction) in source.iter().enumerate() {
            match instruction {
                Instruction::Choice { left, right } | Instruction::Both { left, right } => {
                    order.dependency(node, left);
                    order.dependency(node, right);
                }
                Instruction::Hide { body, .. } | Instruction::Call { target: body, .. } => {
                    order.dependency(node, body);
                }
                _ => order.ready.push(node),
            }
        }
        order
    }

    fn dependency(&mut self, parent: usize, child: usize) {
        self.pending[parent] += 1;
        self.parents[child].push(parent);
    }

    fn finish(&mut self, child: usize) {
        for &parent in &self.parents[child] {
            if self.pending[parent] != 0 {
                self.pending[parent] -= 1;
                if self.pending[parent] == 0 {
                    self.ready.push(parent);
                }
            }
        }
    }
}

pub(crate) fn has_cycle(source: &[Instruction]) -> bool {
    let mut order = Order::new(source);
    let mut count = 0;
    while let Some(node) = order.ready.pop() {
        count += 1;
        order.finish(node);
    }
    count != source.len()
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Ports {
    inner_left: TermId,
    outer_left: TermId,
    inner_right: TermId,
    outer_right: TermId,
}

impl Ports {
    pub(crate) fn link(self, nodes: &mut Vec<Instruction>, body: usize) -> usize {
        link(
            nodes,
            self.inner_left,
            self.outer_left,
            self.inner_right,
            self.outer_right,
            body,
        )
    }
}

pub(crate) fn intern_ports<Index: NodeIndex>(
    nodes: &mut Vec<Node>,
    ids: &mut Index,
    widths: &mut Vec<Option<usize>>,
    left: usize,
    right: usize,
) -> Option<Ports> {
    let Some(left) = left.checked_add(2) else {
        return None;
    };
    let Some(right) = right.checked_add(2) else {
        return None;
    };
    Some(Ports {
        inner_left: intern_scoped(nodes, ids, widths, Node::Var(0)),
        outer_left: intern_scoped(nodes, ids, widths, Node::Var(left)),
        inner_right: intern_scoped(nodes, ids, widths, Node::Var(1)),
        outer_right: intern_scoped(nodes, ids, widths, Node::Var(right)),
    })
}

fn prepare_at<Index: NodeIndex>(
    nodes: &mut Vec<Node>,
    ids: &mut Index,
    widths: &mut Vec<Option<usize>>,
    source: Instruction,
) -> Option<Ports> {
    match source {
        Instruction::Call { left, right, .. } => intern_ports(nodes, ids, widths, left, right),
        _ => None,
    }
}

pub(crate) fn prepare_ports<Index: NodeIndex>(
    nodes: &mut Vec<Node>,
    ids: &mut Index,
    widths: &mut Vec<Option<usize>>,
    source: &[Instruction],
) -> Vec<Option<Ports>> {
    let mut ports = Vec::with_capacity(source.len());
    let mut pc = 0;
    while pc < source.len() {
        ports.push(prepare_at(nodes, ids, widths, source[pc]));
        pc += 1;
    }
    ports
}

/// Connect a shared callee to the caller's two slots under a fresh prefix.
fn link(
    nodes: &mut Vec<Instruction>,
    inner_left: TermId,
    outer_left: TermId,
    inner_right: TermId,
    outer_right: TermId,
    body: usize,
) -> usize {
    let left = emit(nodes, Instruction::Equation(inner_left, outer_left));
    let right = emit(nodes, Instruction::Equation(inner_right, outer_right));
    let ports = emit(nodes, Instruction::Both { left, right });
    let body = emit(
        nodes,
        Instruction::Both {
            left: ports,
            right: body,
        },
    );
    emit(nodes, Instruction::Hide { count: 2, body })
}
