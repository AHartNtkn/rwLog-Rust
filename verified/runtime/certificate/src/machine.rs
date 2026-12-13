//! One native cursor for the ordered rounds and their Cartesian products.

use crate::readback::{take_last, GuardRange, ReadStep, Readback, Scope};
use crate::source::{Instruction, TermRecord};
use rwlog_term::direct::{Status, Unifier};
use rwlog_term::{Node, View};

/// Owned integer records of the checked source, retaining definition order
/// and source symbol IDs.
pub struct Input {
    pub terms: Vec<TermRecord>,
    pub instructions: Vec<Instruction>,
    pub guards: Vec<usize>,
    pub bodies: Vec<usize>,
    pub root: usize,
    pub term_order: Vec<usize>,
    pub term_ground: Vec<bool>,
    pub disequality: Option<usize>,
}

#[derive(Clone, Copy)]
pub struct Row {
    pub left: usize,
    pub right: usize,
    pub width: usize,
    pub visible_width: usize,
    pub first_guard: usize,
    pub end_guard: usize,
}

impl Row {
    pub(crate) fn oriented(self, reverse: bool) -> Self {
        if reverse {
            Self {
                left: self.right,
                right: self.left,
                ..self
            }
        } else {
            self
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    Pending,
    Emit(usize),
    Complete,
    Malformed,
}

/// Only a singleton span emits. A call-containing product retains any span
/// at its first and last factors, for a neighboring composition.
#[derive(Clone, Copy)]
enum Product {
    Closed(usize),
    Open(Option<usize>, Option<usize>),
}

impl Product {
    fn first(self) -> Option<usize> {
        match self {
            Self::Closed(row) => Some(row),
            Self::Open(first, _) => first,
        }
    }

    fn last(self) -> Option<usize> {
        match self {
            Self::Closed(row) => Some(row),
            Self::Open(_, last) => last,
        }
    }
}

#[derive(Clone, Copy)]
struct Range {
    first: usize,
    end: usize,
}

#[derive(Clone, Copy)]
struct Visit {
    instruction: usize,
    depth: usize,
    converse: bool,
}

#[derive(Clone, Copy)]
pub(super) enum Binary {
    Union,
    Compose,
    Meet,
}

#[derive(Clone, Copy)]
struct Cross {
    operation: Binary,
    left: usize,
    left_end: usize,
    right: usize,
    right_start: usize,
    right_end: usize,
    output: usize,
}

#[derive(Clone, Copy)]
enum Frame {
    Visit(Visit),
    Combine(Binary),
    Union(Range, Range, usize),
    Cross(Cross),
}

#[derive(Clone, Copy)]
struct MatchInput {
    first: Row,
    second: Row,
    pair: Cross,
}

#[derive(Clone, Copy)]
enum ReadFor {
    Leaf(Visit),
    Fuse(Cross),
}

enum Phase {
    Normalize,
    Matching(Unifier, MatchInput),
    Reading(Readback, ReadFor),
    Emitting(Range, bool),
    Complete,
    Malformed,
}

pub struct Reference {
    input: Input,
    nodes: Vec<Node>,
    guards: Vec<usize>,
    rows: Vec<Row>,
    cached_leaves: Vec<(Option<usize>, Option<usize>)>,
    frames: Vec<Frame>,
    products: Vec<Product>,
    values: Vec<Range>,
    depth: usize,
    phase: Phase,
}

fn port(term: usize, offset: usize) -> View {
    View { term, offset }
}

pub(super) fn begin_fusion(operation: Binary, first: Row, second: Row) -> Option<Unifier> {
    let offset = first.width;
    let Some(width) = offset.checked_add(second.width) else {
        return None;
    };
    let mut equations = Vec::new();
    match operation {
        Binary::Compose => equations.push((port(first.right, 0), port(second.left, offset))),
        Binary::Meet => {
            equations.push((port(first.left, 0), port(second.left, offset)));
            equations.push((port(first.right, 0), port(second.right, offset)));
        }
        Binary::Union => return None,
    }
    Some(Unifier::new(width, equations))
}

pub(super) fn fused_readback(
    operation: Binary,
    first: Row,
    second: Row,
    bindings: Vec<Option<View>>,
    output_guard_offset: usize,
) -> Option<Readback> {
    let end = match operation {
        Binary::Compose => port(second.right, first.width),
        Binary::Meet => port(first.right, 0),
        Binary::Union => return None,
    };
    Some(Readback::new(
        Scope::Solved(bindings),
        port(first.left, 0),
        end,
        GuardRange {
            first: first.first_guard,
            end: first.end_guard,
            offset: 0,
        },
        GuardRange {
            first: second.first_guard,
            end: second.end_guard,
            offset: first.width,
        },
        output_guard_offset,
    ))
}

impl Reference {
    pub fn input(&self) -> &Input {
        &self.input
    }
    pub fn new(input: Input) -> Self {
        let mut cached_leaves = Vec::new();
        cached_leaves.resize(input.instructions.len(), (None, None));
        let mut frames = Vec::new();
        frames.push(Frame::Visit(Visit {
            instruction: input.root,
            depth: 0,
            converse: false,
        }));
        Self {
            input,
            nodes: Vec::new(),
            guards: Vec::new(),
            rows: Vec::new(),
            cached_leaves,
            frames,
            products: Vec::new(),
            values: Vec::new(),
            depth: 0,
            phase: Phase::Normalize,
        }
    }

    pub fn nodes(&self) -> &[Node] {
        &self.nodes
    }
    pub fn guards(&self) -> &[usize] {
        &self.guards
    }
    pub fn row(&self, id: usize) -> Option<Row> {
        match self.rows.get(id) {
            Some(&row) => Some(row),
            None => None,
        }
    }

    fn replace_frame(&mut self, frame: Frame) {
        let top = self.frames.len() - 1;
        self.frames[top] = frame;
    }

    fn finish(&mut self, first: usize) -> Step {
        self.values.push(Range {
            first,
            end: self.products.len(),
        });
        take_last(&mut self.frames);
        Step::Pending
    }

    fn singleton(&mut self, product: Product) -> Step {
        let first = self.products.len();
        self.products.push(product);
        self.finish(first)
    }

    fn binary(&mut self, visit: Visit, operation: Binary, left: usize, right: usize) -> Step {
        self.replace_frame(Frame::Combine(operation));
        self.frames.push(Frame::Visit(Visit {
            instruction: right,
            ..visit
        }));
        self.frames.push(Frame::Visit(Visit {
            instruction: left,
            ..visit
        }));
        Step::Pending
    }

    fn span(&mut self, visit: Visit, left: usize, right: usize, first: usize, end: usize) -> Step {
        let (forward, backward) = self.cached_leaves[visit.instruction];
        let existing = if visit.converse { backward } else { forward };
        if let Some(row) = existing {
            return self.singleton(Product::Closed(row));
        }
        if first > end || end > self.input.guards.len() {
            return Step::Malformed;
        }
        let (left, right) = if visit.converse {
            (right, left)
        } else {
            (left, right)
        };
        self.phase = Phase::Reading(
            Readback::new(
                Scope::Source,
                port(left, 0),
                port(right, 0),
                GuardRange {
                    first,
                    end,
                    offset: 0,
                },
                GuardRange::empty(),
                self.guards.len(),
            ),
            ReadFor::Leaf(visit),
        );
        Step::Pending
    }

    fn visit(&mut self, visit: Visit) -> Step {
        let Some(&instruction) = self.input.instructions.get(visit.instruction) else {
            return Step::Malformed;
        };
        match instruction {
            Instruction::Zero => self.finish(self.products.len()),
            Instruction::Span {
                left,
                right,
                guards,
            } => self.span(visit, left, right, guards.first, guards.end),
            Instruction::Or { left, right } => self.binary(visit, Binary::Union, left, right),
            Instruction::And { left, right } => self.binary(visit, Binary::Meet, left, right),
            Instruction::Seq { left, right } => {
                let (left, right) = if visit.converse {
                    (right, left)
                } else {
                    (left, right)
                };
                self.binary(visit, Binary::Compose, left, right)
            }
            Instruction::Conv { body } => {
                self.replace_frame(Frame::Visit(Visit {
                    instruction: body,
                    converse: !visit.converse,
                    ..visit
                }));
                Step::Pending
            }
            Instruction::Call { definition } => {
                if visit.depth == 0 {
                    return self.singleton(Product::Open(None, None));
                }
                let Some(&body) = self.input.bodies.get(definition) else {
                    return Step::Malformed;
                };
                self.replace_frame(Frame::Visit(Visit {
                    instruction: body,
                    depth: visit.depth - 1,
                    ..visit
                }));
                Step::Pending
            }
        }
    }

    fn combine(&mut self, operation: Binary) -> Step {
        let Some(right) = take_last(&mut self.values) else {
            return Step::Malformed;
        };
        let Some(left) = take_last(&mut self.values) else {
            return Step::Malformed;
        };
        let output = self.products.len();
        let frame = match operation {
            Binary::Union => Frame::Union(left, right, output),
            _ => Frame::Cross(Cross {
                operation,
                left: left.first,
                left_end: left.end,
                right: right.first,
                right_start: right.first,
                right_end: right.end,
                output,
            }),
        };
        self.replace_frame(frame);
        Step::Pending
    }

    fn union(&mut self, left: Range, right: Range, output: usize) -> Step {
        if left.first < left.end {
            let product = self.products[left.first];
            self.products.push(product);
            self.replace_frame(Frame::Union(
                Range {
                    first: left.first + 1,
                    ..left
                },
                right,
                output,
            ));
        } else if right.first < right.end {
            let product = self.products[right.first];
            self.products.push(product);
            self.replace_frame(Frame::Union(
                left,
                Range {
                    first: right.first + 1,
                    ..right
                },
                output,
            ));
        } else {
            return self.finish(output);
        }
        Step::Pending
    }

    fn commit(&mut self, pair: Cross, product: Option<Product>) -> Step {
        if let Some(product) = product {
            self.products.push(product);
        }
        let right = pair.right + 1;
        let next = if right == pair.right_end {
            Cross {
                left: pair.left + 1,
                right: pair.right_start,
                ..pair
            }
        } else {
            Cross { right, ..pair }
        };
        self.replace_frame(Frame::Cross(next));
        Step::Pending
    }

    fn cross(&mut self, pair: Cross) -> Step {
        if pair.left == pair.left_end || pair.right_start == pair.right_end {
            return self.finish(pair.output);
        }
        let left = self.products[pair.left];
        let right = self.products[pair.right];
        let (a, b) = match pair.operation {
            Binary::Meet => match (left, right) {
                (Product::Closed(a), Product::Closed(b)) => (Some(a), Some(b)),
                _ => return self.commit(pair, Some(Product::Open(None, None))),
            },
            Binary::Compose => (left.last(), right.first()),
            Binary::Union => return Step::Malformed,
        };
        let (Some(a), Some(b)) = (a, b) else {
            return self.commit(pair, Some(Product::Open(left.first(), right.last())));
        };
        let (Some(first), Some(second)) = (self.row(a), self.row(b)) else {
            return Step::Malformed;
        };
        let Some(job) = begin_fusion(pair.operation, first, second) else {
            return Step::Malformed;
        };
        self.phase = Phase::Matching(
            job,
            MatchInput {
                first,
                second,
                pair,
            },
        );
        Step::Pending
    }

    fn match_step(&mut self, mut job: Unifier, input: MatchInput) -> Step {
        match job.step(&self.nodes) {
            Status::Pending => {
                self.phase = Phase::Matching(job, input);
                Step::Pending
            }
            Status::NoSolution => self.commit(input.pair, None),
            Status::Malformed => Step::Malformed,
            Status::Solved => {
                let Some(reader) = fused_readback(
                    input.pair.operation,
                    input.first,
                    input.second,
                    job.into_bindings(),
                    self.guards.len(),
                ) else {
                    return Step::Malformed;
                };
                self.phase = Phase::Reading(reader, ReadFor::Fuse(input.pair));
                Step::Pending
            }
        }
    }

    fn append_row(&mut self, how: ReadFor, row: Row) -> Step {
        let id = self.rows.len();
        self.rows.push(row);
        match how {
            ReadFor::Leaf(visit) => {
                let (forward, backward) = self.cached_leaves[visit.instruction];
                self.cached_leaves[visit.instruction] = if visit.converse {
                    (forward, Some(id))
                } else {
                    (Some(id), backward)
                };
                self.singleton(Product::Closed(id))
            }
            ReadFor::Fuse(pair) => {
                let left = self.products[pair.left];
                let right = self.products[pair.right];
                let product = match (left, right) {
                    (Product::Closed(_), Product::Closed(_)) => Product::Closed(id),
                    (Product::Closed(_), _) => Product::Open(Some(id), right.last()),
                    (_, Product::Closed(_)) => Product::Open(left.first(), Some(id)),
                    _ => Product::Open(left.first(), right.last()),
                };
                self.commit(pair, Some(product))
            }
        }
    }

    fn read_step(&mut self, mut reader: Readback, how: ReadFor) -> Step {
        match reader.step(&self.input, &mut self.nodes, &mut self.guards) {
            ReadStep::Pending => {
                self.phase = Phase::Reading(reader, how);
                Step::Pending
            }
            ReadStep::Ready(row) => self.append_row(how, row),
            ReadStep::Malformed => Step::Malformed,
        }
    }

    fn normalize(&mut self) -> Step {
        if self.frames.is_empty() {
            let Some(products) = take_last(&mut self.values) else {
                return Step::Malformed;
            };
            self.phase = Phase::Emitting(products, true);
            return Step::Pending;
        }
        match self.frames[self.frames.len() - 1] {
            Frame::Visit(visit) => self.visit(visit),
            Frame::Combine(operation) => self.combine(operation),
            Frame::Union(left, right, output) => self.union(left, right, output),
            Frame::Cross(pair) => self.cross(pair),
        }
    }

    fn emit(&mut self, products: Range, closed: bool) -> Step {
        if products.first < products.end {
            let after = Range {
                first: products.first + 1,
                ..products
            };
            return match self.products[products.first] {
                Product::Closed(row) => {
                    self.phase = Phase::Emitting(after, closed);
                    Step::Emit(row)
                }
                Product::Open(..) => {
                    self.phase = Phase::Emitting(after, false);
                    Step::Pending
                }
            };
        }
        if closed {
            self.phase = Phase::Complete;
            return Step::Complete;
        }
        let Some(depth) = self.depth.checked_add(1) else {
            return Step::Malformed;
        };
        self.depth = depth;
        self.products.resize(0, Product::Open(None, None));
        self.frames.push(Frame::Visit(Visit {
            instruction: self.input.root,
            depth,
            converse: false,
        }));
        Step::Pending
    }

    /// Service one descent, pair, matching, readback or observation transition.
    /// A blocked pair retains its exact inputs until its span algebra finishes.
    pub fn step(&mut self) -> Step {
        let phase = std::mem::replace(&mut self.phase, Phase::Normalize);
        let result = match phase {
            Phase::Normalize => self.normalize(),
            Phase::Matching(job, input) => self.match_step(job, input),
            Phase::Reading(reader, how) => self.read_step(reader, how),
            Phase::Emitting(products, closed) => self.emit(products, closed),
            Phase::Complete => {
                self.phase = Phase::Complete;
                Step::Complete
            }
            Phase::Malformed => Step::Malformed,
        };
        if matches!(result, Step::Malformed) {
            self.phase = Phase::Malformed;
        }
        result
    }
}
