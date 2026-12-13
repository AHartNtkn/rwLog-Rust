//! Ground membership for the checked family circuit.

use crate::family::{FamilyClaim, FamilyId, FamilyNode};
use crate::ground::Scope;
use crate::machine::Input;
use crate::recurrence::{self, Arena, Membership, RecurrenceClaim};
use crate::source::{APPLICATION, SYMBOL};
use crate::source_index;
use crate::span_match;
use crate::table::{self, RowValue};
use rwlog_graph::lowering::{stack_pop, stack_push, Stack};
use rwlog_term::{read, Head, Node, View};

#[derive(Clone, Copy)]
pub(crate) enum Port {
    Term(usize),
    Key(usize),
}

#[derive(Clone, Copy)]
struct Demand {
    family: FamilyId,
    left: Port,
    right: Port,
}

#[derive(Clone, Copy)]
struct Branch {
    other: Demand,
    decisive: bool,
}

fn atom(input: &Input, nodes: &[Node], port: Port) -> Option<Option<usize>> {
    match port {
        Port::Key(key) => match source_index::node_at(&input.terms, key) {
            Some(Node::Sym(code)) => Some(Some(code)),
            Some(Node::App(..)) => Some(None),
            _ => None,
        },
        Port::Term(term) => match read(nodes, View { term, offset: 0 }, 0) {
            Ok(Head::Sym(code)) => Some(Some(code)),
            Ok(Head::App(..)) => Some(None),
            _ => None,
        },
    }
}

fn atoms_equal(present: Option<usize>, expected: usize) -> bool {
    match present {
        Some(actual) => actual == expected,
        None => false,
    }
}

fn reserve(fuel: &mut usize, right: usize, reads: usize) -> Option<usize> {
    let Some(doubled) = right.checked_mul(2) else {
        return None;
    };
    let Some(bound) = doubled.checked_add(reads) else {
        return None;
    };
    let Some(remaining) = fuel.checked_sub(bound) else {
        return None;
    };
    *fuel = remaining;
    Some(bound)
}

fn decided(result: Membership) -> Option<bool> {
    match result {
        Membership::Member => Some(true),
        Membership::Outside => Some(false),
        Membership::Malformed | Membership::Limit => None,
    }
}

fn recurrence_member(
    input: &Input,
    nodes: &[Node],
    demand: Demand,
    summary: RecurrenceClaim,
    fuel: &mut usize,
) -> Option<bool> {
    if let (Port::Term(left), Port::Term(right)) = (demand.left, demand.right) {
        let Some(budget) = reserve(fuel, right, 2) else {
            return None;
        };
        return decided(recurrence::contains(nodes, left, right, summary, budget));
    }
    let Some(left) = atom(input, nodes, demand.left) else {
        return None;
    };
    if !atoms_equal(left, summary.zero) {
        return Some(false);
    }
    let term = match demand.right {
        Port::Key(key) => key,
        Port::Term(term) => term,
    };
    let Some(budget) = reserve(fuel, term, 1) else {
        return None;
    };
    match demand.right {
        Port::Key(_) => decided(recurrence::contains_right(
            Arena::Source(&input.terms),
            term,
            summary,
            budget,
        )),
        Port::Term(_) => decided(recurrence::contains_right(
            Arena::External(nodes),
            term,
            summary,
            budget,
        )),
    }
}

#[derive(Clone, Copy)]
enum Resolution {
    Invalid,
    Absent,
    Interned(usize),
}

fn resolve(
    input: &Input,
    cache: &[Resolution],
    node: Node,
    fuel: &mut usize,
) -> Option<Resolution> {
    let descriptor = match node {
        Node::Sym(symbol) => (SYMBOL, symbol, 0),
        Node::Var(_) => return Some(Resolution::Invalid),
        Node::App(left, right) => match (cache.get(left), cache.get(right)) {
            (Some(&Resolution::Interned(a)), Some(&Resolution::Interned(b))) => (APPLICATION, a, b),
            (None | Some(Resolution::Invalid), _) | (_, None | Some(Resolution::Invalid)) => {
                return Some(Resolution::Invalid);
            }
            _ => return Some(Resolution::Absent),
        },
    };
    match source_index::find(&input.terms, &input.term_order, descriptor, fuel) {
        Some(Some(key)) => Some(Resolution::Interned(key)),
        Some(None) => Some(Resolution::Absent),
        None => None,
    }
}

fn resolve_prefix(
    input: &Input,
    nodes: &[Node],
    term: usize,
    cache: &mut Vec<Resolution>,
    fuel: &mut usize,
) -> bool {
    while cache.len() <= term {
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        let Some(resolved) = resolve(input, cache, nodes[cache.len()], fuel) else {
            return false;
        };
        cache.push(resolved);
    }
    true
}

fn ground_key(
    input: &Input,
    nodes: &[Node],
    port: Port,
    cache: &mut Vec<Resolution>,
    fuel: &mut usize,
) -> Option<Option<usize>> {
    let term = match port {
        Port::Key(key) => return Some(Some(key)),
        Port::Term(term) => term,
    };
    if term >= nodes.len() || !resolve_prefix(input, nodes, term, cache, fuel) {
        return None;
    }
    match cache[term] {
        Resolution::Invalid => None,
        Resolution::Absent => Some(None),
        Resolution::Interned(key) => Some(Some(key)),
    }
}

fn ground_table(
    input: &Input,
    claim: &FamilyClaim,
    nodes: &[Node],
    demand: Demand,
    address: usize,
    cache: &mut Vec<Resolution>,
    fuel: &mut usize,
) -> Option<bool> {
    let Some(left) = ground_key(input, nodes, demand.left, cache, fuel) else {
        return None;
    };
    let Some(right) = ground_key(input, nodes, demand.right, cache, fuel) else {
        return None;
    };
    let (Some(left), Some(right)) = (left, right) else {
        return Some(false);
    };
    let Some(snapshot) = &claim.table else {
        return None;
    };
    let Some(rows) = table::rows(snapshot, address) else {
        return None;
    };
    Some(table::contains(rows, (left, right)))
}

fn table_member(
    scope: Scope<'_>,
    claim: &FamilyClaim,
    nodes: &[Node],
    demand: Demand,
    address: usize,
    cache: &mut Vec<Resolution>,
    fuel: &mut usize,
) -> Option<bool> {
    match ground_table(scope.input, claim, nodes, demand, address, cache, fuel) {
        Some(true) => return Some(true),
        Some(false) => (),
        None => return None,
    }
    let Some(snapshot) = &claim.table else {
        return Some(false);
    };
    let Some(rows) = table::rows(snapshot, address) else {
        return Some(false);
    };
    let mut at = table::first_span(rows);
    let mut unknown = false;
    loop {
        let Some(entry) = rows.get(at) else {
            return if unknown { None } else { Some(false) };
        };
        let Some(remaining) = fuel.checked_sub(1) else {
            return None;
        };
        *fuel = remaining;
        let (RowValue::Span(id, reverse), Some(arena)) = (entry.value, &snapshot.arena) else {
            return None;
        };
        let Some(&row) = arena.spans.get(id) else {
            return None;
        };
        let row = row.oriented(reverse);
        match span_match::contains_generated(
            scope,
            nodes,
            &arena.nodes,
            &arena.guards,
            row,
            demand.left,
            demand.right,
            fuel,
        ) {
            Some(true) => return Some(true),
            Some(false) => (),
            None => unknown = true,
        }
        at += 1;
    }
}

fn nested(parent: Demand, child: FamilyId, left: Port, right: Port) -> Option<Demand> {
    if child.0 < parent.family.0 {
        Some(Demand {
            family: child,
            left,
            right,
        })
    } else {
        None
    }
}

enum Step {
    Descend(Demand),
    Test(Demand, Branch),
    Value(bool),
}

fn step(
    scope: Scope<'_>,
    claim: &FamilyClaim,
    nodes: &[Node],
    demand: Demand,
    cache: &mut Vec<Resolution>,
    fuel: &mut usize,
) -> Option<Step> {
    let input = scope.input;
    let Some(entry) = claim.entries.get(demand.family.0) else {
        return None;
    };
    let node = entry.node;
    let left = demand.left;
    let right = demand.right;
    let next = match node {
        FamilyNode::Empty => Step::Value(false),
        FamilyNode::Pair { left: a, right: b } => {
            let Some(found_left) = ground_key(input, nodes, left, cache, fuel) else {
                return None;
            };
            let Some(found_right) = ground_key(input, nodes, right, cache, fuel) else {
                return None;
            };
            Step::Value(atoms_equal(found_left, a) && atoms_equal(found_right, b))
        }
        FamilyNode::Table(address) => {
            let Some(value) = table_member(scope, claim, nodes, demand, address, cache, fuel)
            else {
                return None;
            };
            Step::Value(value)
        }
        FamilyNode::Recurrence(summary, _) => {
            let Some(value) = recurrence_member(input, nodes, demand, summary, fuel) else {
                return None;
            };
            Step::Value(value)
        }
        FamilyNode::Span(instruction) => {
            let Some(value) = span_match::contains(scope, nodes, instruction, left, right, fuel)
            else {
                return None;
            };
            Step::Value(value)
        }
        FamilyNode::Alias(child) => {
            let Some(next) = nested(demand, child, left, right) else {
                return None;
            };
            Step::Descend(next)
        }
        FamilyNode::Converse(child) => {
            let Some(next) = nested(demand, child, right, left) else {
                return None;
            };
            Step::Descend(next)
        }
        FamilyNode::Union(a, b) => return combine(demand, (a, b), (right, left), true),
        FamilyNode::Meet(a, b) => return combine(demand, (a, b), (right, left), false),
        FamilyNode::Join {
            left: a,
            right: b,
            key: Some(key),
        } => return combine(demand, (a, b), (Port::Key(key), Port::Key(key)), false),
        FamilyNode::Join { key: None, .. } => {
            let Some(arena) = &claim.arena else {
                return None;
            };
            let Some(row) = arena.row(demand.family) else {
                return None;
            };
            let Some(value) = span_match::contains_generated(
                scope,
                nodes,
                &arena.nodes,
                &arena.guards,
                row,
                left,
                right,
                fuel,
            ) else {
                return None;
            };
            Step::Value(value)
        }
    };
    Some(next)
}

fn combine(
    parent: Demand,
    operands: (FamilyId, FamilyId),
    inner: (Port, Port),
    decisive: bool,
) -> Option<Step> {
    let Some(first) = nested(parent, operands.0, parent.left, inner.0) else {
        return None;
    };
    let Some(other) = nested(parent, operands.1, inner.1, parent.right) else {
        return None;
    };
    Some(Step::Test(first, Branch { other, decisive }))
}

fn follow(stack: &mut Stack<Branch>, value: bool) -> Option<Demand> {
    while let Some(branch) = stack_pop(stack) {
        if branch.decisive != value {
            return Some(branch.other);
        }
    }
    None
}

pub(crate) fn contains(
    scope: Scope<'_>,
    claim: &FamilyClaim,
    nodes: &[Node],
    root: FamilyId,
    left: usize,
    right: usize,
    mut fuel: usize,
) -> Option<bool> {
    let mut next = Demand {
        family: root,
        left: Port::Term(left),
        right: Port::Term(right),
    };
    let mut stack = Stack {
        slots: Vec::new(),
        used: 0,
    };
    let mut cache = Vec::new();
    loop {
        let Some(remaining) = fuel.checked_sub(1) else {
            return None;
        };
        fuel = remaining;
        let Some(state) = step(scope, claim, nodes, next, &mut cache, &mut fuel) else {
            return None;
        };
        match state {
            Step::Descend(child) => next = child,
            Step::Test(child, branch) => {
                stack_push(&mut stack, branch);
                next = child;
            }
            Step::Value(value) => {
                let Some(child) = follow(&mut stack, value) else {
                    return Some(value);
                };
                next = child;
            }
        }
    }
}
