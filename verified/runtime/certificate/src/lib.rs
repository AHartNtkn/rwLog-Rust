//! Checks symbolic substitution witnesses over the runtime's immutable term arena.
//!
//! A witness can share intermediate applications. Its references must point
//! backward and every use of a template slot consults the same substitution.

use rwlog_term::{Node, TermId};

pub mod answer;
pub mod family;
pub mod gate;
pub mod generality;
pub mod machine;
pub mod portfolio;
pub mod query;
mod readback;
pub mod recurrence;
pub mod refutation;
pub mod rows;
pub mod source;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ImageReason {
    Slot,
    Symbol,
    Application { function: usize, argument: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Image {
    pub template: TermId,
    pub output: TermId,
    pub reason: ImageReason,
}

fn check_image(nodes: &[Node], slots: &[TermId], images: &[Image], index: usize) -> bool {
    let Some(&image) = images.get(index) else {
        return false;
    };
    let Some(&template) = nodes.get(image.template) else {
        return false;
    };
    let Some(&output) = nodes.get(image.output) else {
        return false;
    };

    match image.reason {
        ImageReason::Slot => match template {
            Node::Var(slot) => match slots.get(slot) {
                Some(&binding) => binding == image.output,
                None => false,
            },
            _ => false,
        },
        ImageReason::Symbol => match (template, output) {
            (Node::Sym(expected), Node::Sym(actual)) => expected == actual,
            _ => false,
        },
        ImageReason::Application { function, argument } => {
            if function >= index || argument >= index {
                return false;
            }
            let Some(&function) = images.get(function) else {
                return false;
            };
            let Some(&argument) = images.get(argument) else {
                return false;
            };
            match (template, output) {
                (Node::App(f, x), Node::App(g, y)) => {
                    function.template == f
                        && function.output == g
                        && argument.template == x
                        && argument.output == y
                }
                _ => false,
            }
        }
    }
}

/// Check a batch with one substitution, including the intermediate images.
/// Callers use the checked image indices to identify the required conclusions.
pub fn check_images(nodes: &[Node], slots: &[TermId], images: &[Image]) -> bool {
    let mut index = 0;
    while index < images.len() {
        if !check_image(nodes, slots, images, index) {
            return false;
        }
        index += 1;
    }
    true
}

/// Check the appended records of an arena whose prefix has already been checked.
/// Backward application references keep the interpretation finite.
pub fn check_arena_suffix(nodes: &[Node], symbols: usize, mut first: usize) -> bool {
    if first > nodes.len() {
        return false;
    }
    while first < nodes.len() {
        let Some(&node) = nodes.get(first) else {
            return false;
        };
        let valid = match node {
            Node::Var(_) => true,
            Node::Sym(symbol) => symbol < symbols,
            Node::App(left, right) => left < first && right < first,
        };
        if !valid {
            return false;
        }
        first += 1;
    }
    true
}

fn source_term_record_matches(node: Node, record: source::TermRecord) -> bool {
    let (tag, first, second) = record;
    match node {
        Node::Var(slot) => tag == source::VARIABLE && first == slot && second == 0,
        Node::Sym(symbol) => tag == source::SYMBOL && first == symbol && second == 0,
        Node::App(function, argument) => {
            tag == source::APPLICATION && first == function && second == argument
        }
    }
}

/// Tie the source tape to a witness arena prefix with raw source slot numbers.
pub fn check_source_term_records(nodes: &[Node], records: &[source::TermRecord]) -> bool {
    if records.len() > nodes.len() {
        return false;
    }
    let mut index = 0;
    while index < records.len() {
        if !source_term_record_matches(nodes[index], records[index]) {
            return false;
        }
        index += 1;
    }
    true
}
