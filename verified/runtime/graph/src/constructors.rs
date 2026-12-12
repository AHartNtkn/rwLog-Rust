//! Required constructor heads for graph nodes.

use rwlog_term::Node;

use crate::demand::{common, narrow, out_of_call, out_of_hidden_body};
use crate::native_storage::Index;
use crate::{GroundKey, Instruction, SymbolId};

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub(crate) struct Constructor {
    symbol: SymbolId,
    arity: usize,
}

#[derive(Clone, Copy)]
enum PatternHead {
    Variable(usize),
    Rigid(usize),
    Unknown,
}

/// The key cells store constructor IDs in this pass. They describe
/// necessary heads and never enter a ground demand key.
#[derive(Clone, Copy)]
struct Bounds(GroundKey);

impl Bounds {
    const UNKNOWN: Self = Self(GroundKey::EMPTY);

    fn equation(left: PatternHead, right: PatternHead) -> Option<Self> {
        match (left, right) {
            (PatternHead::Variable(slot), PatternHead::Rigid(head))
            | (PatternHead::Rigid(head), PatternHead::Variable(slot)) => {
                Some(Self(GroundKey::one(slot, head)))
            }
            (PatternHead::Rigid(first), PatternHead::Rigid(second)) if first != second => None,
            _ => Some(Self::UNKNOWN),
        }
    }
}

fn rigid_constructor(term: Node, function: Option<Constructor>) -> Option<Constructor> {
    match term {
        Node::Sym(symbol) => Some(Constructor { symbol, arity: 0 }),
        Node::App(..) => match function {
            Some(head) => Some(Constructor {
                symbol: head.symbol,
                arity: head.arity + 1,
            }),
            None => None,
        },
        Node::Var(_) => None,
    }
}

trait ConstructorIndex {
    fn get(&self, id: usize) -> Constructor;
    fn intern(&mut self, constructor: Constructor) -> usize;
}

struct ConstructorMap {
    by_constructor: Index<Constructor, usize>,
    constructors: Vec<Constructor>,
}

impl ConstructorIndex for ConstructorMap {
    fn get(&self, id: usize) -> Constructor {
        self.constructors[id]
    }

    fn intern(&mut self, constructor: Constructor) -> usize {
        if let Some(id) = self.by_constructor.get(&constructor) {
            return id;
        }
        let id = self.constructors.len();
        self.constructors.push(constructor);
        self.by_constructor.insert(constructor, id);
        id
    }
}

fn read_term(terms: &[Node], id: usize) -> Node {
    terms[id]
}

fn classify<I: ConstructorIndex>(
    term: Node,
    heads: &[PatternHead],
    catalog: &mut I,
) -> PatternHead {
    let function = match term {
        Node::Var(slot) => return PatternHead::Variable(slot),
        Node::Sym(_) => None,
        Node::App(left, _) => match read_head(heads, left) {
            PatternHead::Rigid(id) => Some(catalog.get(id)),
            PatternHead::Variable(_) | PatternHead::Unknown => None,
        },
    };
    match rigid_constructor(term, function) {
        Some(constructor) => PatternHead::Rigid(catalog.intern(constructor)),
        None => PatternHead::Unknown,
    }
}

fn pattern_heads<I: ConstructorIndex>(terms: &[Node], index: &mut I) -> Vec<PatternHead> {
    let mut heads = Vec::with_capacity(terms.len());
    let mut pc = 0;
    while pc < terms.len() {
        let head = classify(read_term(terms, pc), &heads, index);
        heads.push(head);
        pc += 1;
    }
    heads
}

fn read_bounds(bounds: &[Option<Bounds>], index: usize) -> Option<Bounds> {
    bounds[index]
}

fn read_instruction(instructions: &[Instruction], index: usize) -> Instruction {
    instructions[index]
}

fn read_head(terms: &[PatternHead], index: usize) -> PatternHead {
    terms[index]
}

fn pass(
    instructions: &[Instruction],
    terms: &[PatternHead],
    previous: Option<&[Option<Bounds>]>,
) -> Vec<Option<Bounds>> {
    let mut bounds: Vec<Option<Bounds>> = Vec::with_capacity(instructions.len());
    let mut index = 0;
    while index < instructions.len() {
        let summary = match read_instruction(instructions, index) {
            Instruction::Empty => None,
            Instruction::Unit | Instruction::Domain(_) => Some(Bounds::UNKNOWN),
            Instruction::Equation(left, right) => {
                Bounds::equation(read_head(terms, left), read_head(terms, right))
            }
            Instruction::Choice { left, right } => {
                match (read_bounds(&bounds, left), read_bounds(&bounds, right)) {
                    (Some(left), Some(right)) => Some(Bounds(common(left.0, right.0))),
                    (Some(left), None) => Some(left),
                    (None, right) => right,
                }
            }
            Instruction::Both { left, right } => {
                match (read_bounds(&bounds, left), read_bounds(&bounds, right)) {
                    (Some(left), Some(right)) => match narrow(left.0, right.0) {
                        Some(combined) => Some(Bounds(combined)),
                        None => None,
                    },
                    _ => None,
                }
            }
            Instruction::Hide { count, body } => match read_bounds(&bounds, body) {
                Some(body) => Some(Bounds(out_of_hidden_body(body.0, count))),
                None => None,
            },
            Instruction::Call {
                target,
                left,
                right,
            } => match previous {
                None => Some(Bounds::UNKNOWN),
                Some(previous) => match read_bounds(previous, target) {
                    Some(body) => match out_of_call(body.0, left, right) {
                        Some(caller) => Some(Bounds(caller)),
                        None => None,
                    },
                    None => None,
                },
            },
        };
        bounds.push(summary);
        index += 1;
    }
    bounds
}

fn empty_from_heads(terms: &[PatternHead], instructions: &[Instruction]) -> Vec<bool> {
    let without_calls = pass(instructions, terms, None);
    let with_calls = pass(instructions, terms, Some(&without_calls));
    let mut empty = Vec::with_capacity(with_calls.len());
    let mut index = 0;
    while index < with_calls.len() {
        let refuted = match read_bounds(&with_calls, index) {
            Some(_) => false,
            None => true,
        };
        empty.push(refuted);
        index += 1;
    }
    empty
}

fn empty_indexed<I: ConstructorIndex>(
    terms: &[Node],
    instructions: &[Instruction],
    catalog: &mut I,
) -> Vec<bool> {
    let heads = pattern_heads(terms, catalog);
    empty_from_heads(&heads, instructions)
}

pub(crate) fn empty_nodes(terms: &[Node], instructions: &[Instruction]) -> Vec<bool> {
    let mut catalog = ConstructorMap {
        by_constructor: Index::new(),
        constructors: Vec::new(),
    };
    empty_indexed(terms, instructions, &mut catalog)
}

pub(crate) fn refutes(empty: &[bool], instructions: usize, node: usize) -> bool {
    if empty.len() != instructions {
        return false;
    }
    match empty.get(node) {
        Some(&refuted) => refuted,
        None => false,
    }
}
