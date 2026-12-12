//! Check the source of an exact unary recurrence and recognize its members.

use crate::machine::Input;
use crate::source::{Instruction, TermRecord, Window, APPLICATION, SYMBOL, VARIABLE};
use crate::source_index;
use rwlog_term::Node;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecurrenceClaim {
    pub zero: usize,
    pub successor: usize,
}

fn empty_guards(window: Window, limit: usize) -> bool {
    window.first == window.end && window.end <= limit
}

fn atom(terms: &[TermRecord], term: usize, expected_tag: u8, expected_id: usize) -> bool {
    match terms.get(term) {
        Some(&(tag, id, unused)) => tag == expected_tag && id == expected_id && unused == 0,
        None => false,
    }
}

fn seed(input: &Input, instruction: usize, zero: usize) -> bool {
    match input.instructions.get(instruction) {
        Some(&Instruction::Span {
            left,
            right,
            guards,
        }) => {
            empty_guards(guards, input.guards.len())
                && atom(&input.terms, left, SYMBOL, zero)
                && atom(&input.terms, right, SYMBOL, zero)
        }
        _ => false,
    }
}

fn edge(input: &Input, instruction: usize, successor: usize) -> bool {
    let Some(&Instruction::Span {
        left,
        right,
        guards,
    }) = input.instructions.get(instruction)
    else {
        return false;
    };
    let Some(&(left_tag, slot, unused)) = input.terms.get(left) else {
        return false;
    };
    let Some(&(right_tag, function, argument)) = input.terms.get(right) else {
        return false;
    };
    empty_guards(guards, input.guards.len())
        && left_tag == VARIABLE
        && unused == 0
        && right_tag == APPLICATION
        && function < right
        && argument < right
        && atom(&input.terms, function, SYMBOL, successor)
        && atom(&input.terms, argument, VARIABLE, slot)
}

/// Validate a proposed family for an instruction in the checked source.
/// Its definition must be exactly `(zero, zero) | (same_call ; (x, successor x))`.
pub fn check(input: &Input, instruction: usize, claim: RecurrenceClaim) -> bool {
    let Some(&Instruction::Call { definition }) = input.instructions.get(instruction) else {
        return false;
    };
    let Some(&body) = input.bodies.get(definition) else {
        return false;
    };
    let Some(&Instruction::Or { left, right }) = input.instructions.get(body) else {
        return false;
    };
    let Some(&Instruction::Seq {
        left: recursive,
        right: step,
    }) = input.instructions.get(right)
    else {
        return false;
    };
    let Some(&Instruction::Call { definition: called }) = input.instructions.get(recursive) else {
        return false;
    };
    called == definition && seed(input, left, claim.zero) && edge(input, step, claim.successor)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Membership {
    Member,
    Outside,
    Malformed,
    Limit,
}

fn node_at(nodes: &[Node], term: usize) -> Option<Node> {
    match nodes.get(term) {
        Some(&Node::App(function, argument)) if function >= term || argument >= term => None,
        Some(&node) => Some(node),
        None => None,
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Arena<'a> {
    External(&'a [Node]),
    Source(&'a [TermRecord]),
}

fn arena_node_at(arena: Arena<'_>, term: usize) -> Option<Node> {
    match arena {
        Arena::External(nodes) => node_at(nodes, term),
        Arena::Source(terms) => source_index::node_at(terms, term),
    }
}

pub(crate) fn contains_right(
    arena: Arena<'_>,
    mut term: usize,
    claim: RecurrenceClaim,
    mut budget: usize,
) -> Membership {
    while budget > 0 {
        budget -= 1;
        match arena_node_at(arena, term) {
            Some(Node::Sym(symbol)) => {
                return if symbol == claim.zero {
                    Membership::Member
                } else {
                    Membership::Outside
                };
            }
            Some(Node::Var(_)) => return Membership::Outside,
            Some(Node::App(function, argument)) => {
                if budget == 0 {
                    return Membership::Limit;
                }
                budget -= 1;
                match arena_node_at(arena, function) {
                    Some(Node::Sym(symbol)) if symbol == claim.successor => term = argument,
                    Some(_) => return Membership::Outside,
                    None => return Membership::Malformed,
                }
            }
            None => return Membership::Malformed,
        }
    }
    Membership::Limit
}

/// Test a pair against a checked family at one credit per inspected node.
/// Malformed references reached by the inspection and exhausted credits
/// leave membership undecided. An unrelated subtree need not be inspected.
pub fn contains(
    nodes: &[Node],
    left: usize,
    right: usize,
    claim: RecurrenceClaim,
    budget: usize,
) -> Membership {
    if budget == 0 {
        return Membership::Limit;
    }
    match node_at(nodes, left) {
        Some(Node::Sym(symbol)) if symbol == claim.zero => {
            contains_right(Arena::External(nodes), right, claim, budget - 1)
        }
        Some(_) => Membership::Outside,
        None => Membership::Malformed,
    }
}
