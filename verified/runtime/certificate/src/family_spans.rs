//! Compile span-valued circuit entries into a shared dynamic term arena.

use crate::family::{ClaimEntry, FamilyId, FamilyNode};
use crate::machine::{begin_fusion, fused_readback, Binary, Input, Row};
use crate::readback::{GuardRange, ReadStep, Readback, Scope};
use crate::source::Instruction;
use rwlog_term::direct::{Status, Unifier};
use rwlog_term::{Node, View};

pub(crate) struct SpanArena {
    pub(crate) nodes: Vec<Node>,
    pub(crate) guards: Vec<usize>,
    rows: Vec<Option<Row>>,
}

impl SpanArena {
    pub(crate) fn new() -> Self {
        Self {
            nodes: Vec::new(),
            guards: Vec::new(),
            rows: Vec::new(),
        }
    }

    pub(crate) fn row(&self, id: FamilyId) -> Option<Row> {
        match self.rows.get(id.0) {
            Some(&row) => row,
            None => None,
        }
    }
}

enum Job {
    Match {
        unifier: Unifier,
        operation: Binary,
        first: Row,
        second: Row,
    },
    Read(Readback),
    ReadOperand {
        reader: Readback,
        operation: Binary,
        next: NextOperand,
    },
}

#[derive(Clone, Copy)]
pub enum Operand {
    Ground(usize, usize),
    Scoped(Row),
}

enum NextOperand {
    Right(Operand),
    Fuse(Row),
}

/// The same scoped work item is used for circuit entries and table inferences.
pub struct SpanWork {
    job: Job,
}

pub enum SpanWorkStep {
    Pending(SpanWork),
    Ready(Row),
    Empty,
    Unavailable,
    DiscardReadback,
}

/// Read the two operands of the checked builtin in a normalized row.
pub fn residual_disequality(input: &Input, nodes: &[Node], guard: usize) -> Option<(usize, usize)> {
    let Some(builtin) = input.disequality else {
        return None;
    };
    let Some(&Node::App(head, right)) = nodes.get(guard) else {
        return None;
    };
    let Some(&Node::App(operator, left)) = nodes.get(head) else {
        return None;
    };
    match nodes.get(operator) {
        Some(&Node::Sym(code)) if code == builtin => Some((left, right)),
        _ => None,
    }
}

/// Recognize a residual disequality already refuted by the shared row scope.
pub fn residual_refutes(input: &Input, nodes: &[Node], guard: usize) -> bool {
    let Some((left, right)) = residual_disequality(input, nodes, guard) else {
        return false;
    };
    match (nodes.get(left), nodes.get(right)) {
        (Some(&Node::Var(a)), Some(&Node::Var(b))) | (Some(&Node::Sym(a)), Some(&Node::Sym(b))) => {
            a == b
        }
        (Some(&Node::App(f, a)), Some(&Node::App(g, b))) => f == g && a == b,
        _ => false,
    }
}

impl SpanWork {
    fn ground_reader(left: usize, right: usize, first_guard: usize) -> Readback {
        Readback::new(
            Scope::Source,
            View {
                term: left,
                offset: 0,
            },
            View {
                term: right,
                offset: 0,
            },
            GuardRange::empty(),
            GuardRange::empty(),
            first_guard,
        )
    }

    pub fn source(input: &Input, instruction: usize, first_guard: usize) -> Option<Self> {
        let Some(&Instruction::Span {
            left,
            right,
            guards,
        }) = input.instructions.get(instruction)
        else {
            return None;
        };
        Some(Self {
            job: Job::Read(Readback::new(
                Scope::Source,
                View {
                    term: left,
                    offset: 0,
                },
                View {
                    term: right,
                    offset: 0,
                },
                GuardRange {
                    first: guards.first,
                    end: guards.end,
                    offset: 0,
                },
                GuardRange::empty(),
                first_guard,
            )),
        })
    }

    fn fusion(operation: Binary, first: Row, second: Row) -> Option<Self> {
        let Some(unifier) = begin_fusion(operation, first, second) else {
            return None;
        };
        Some(Self {
            job: Job::Match {
                unifier,
                operation,
                first,
                second,
            },
        })
    }

    pub fn operands(
        operation: Binary,
        first: Operand,
        second: Operand,
        first_guard: usize,
    ) -> Option<Self> {
        match first {
            Operand::Scoped(first) => Self::second(operation, first, second, first_guard),
            Operand::Ground(left, right) => Some(Self {
                job: Job::ReadOperand {
                    reader: Self::ground_reader(left, right, first_guard),
                    operation,
                    next: NextOperand::Right(second),
                },
            }),
        }
    }

    fn second(operation: Binary, first: Row, second: Operand, first_guard: usize) -> Option<Self> {
        match second {
            Operand::Scoped(second) => Self::fusion(operation, first, second),
            Operand::Ground(left, right) => Some(Self {
                job: Job::ReadOperand {
                    reader: Self::ground_reader(left, right, first_guard),
                    operation,
                    next: NextOperand::Fuse(first),
                },
            }),
        }
    }

    /// Run one unification or readback transition, writing only new arena entries.
    pub fn step(
        self,
        input: &Input,
        nodes: &mut Vec<Node>,
        guards: &mut Vec<usize>,
    ) -> SpanWorkStep {
        match self.job {
            Job::Match {
                mut unifier,
                operation,
                first,
                second,
            } => {
                if !unifier.has_room() {
                    return SpanWorkStep::Unavailable;
                }
                match unifier.step(nodes) {
                    Status::Pending => SpanWorkStep::Pending(Self {
                        job: Job::Match {
                            unifier,
                            operation,
                            first,
                            second,
                        },
                    }),
                    Status::Solved => match fused_readback(
                        operation,
                        first,
                        second,
                        unifier.into_bindings(),
                        guards.len(),
                    ) {
                        Some(reader) => SpanWorkStep::Pending(Self {
                            job: Job::Read(reader),
                        }),
                        None => SpanWorkStep::Unavailable,
                    },
                    Status::NoSolution => SpanWorkStep::Empty,
                    Status::Malformed => SpanWorkStep::Unavailable,
                }
            }
            Job::Read(mut reader) => {
                if !reader.has_room(nodes, guards) {
                    return SpanWorkStep::DiscardReadback;
                }
                match reader.step(input, nodes, guards) {
                    ReadStep::Pending => SpanWorkStep::Pending(Self {
                        job: Job::Read(reader),
                    }),
                    ReadStep::Ready(row) => SpanWorkStep::Ready(row),
                    ReadStep::Malformed => SpanWorkStep::DiscardReadback,
                }
            }
            Job::ReadOperand {
                mut reader,
                operation,
                next,
            } => {
                if !reader.has_room(nodes, guards) {
                    return SpanWorkStep::DiscardReadback;
                }
                match reader.step(input, nodes, guards) {
                    ReadStep::Pending => SpanWorkStep::Pending(Self {
                        job: Job::ReadOperand {
                            reader,
                            operation,
                            next,
                        },
                    }),
                    ReadStep::Ready(row) => {
                        let next = match next {
                            NextOperand::Right(second) => {
                                Self::second(operation, row, second, guards.len())
                            }
                            NextOperand::Fuse(first) => Self::fusion(operation, first, row),
                        };
                        match next {
                            Some(work) => SpanWorkStep::Pending(work),
                            None => SpanWorkStep::Unavailable,
                        }
                    }
                    ReadStep::Malformed => SpanWorkStep::DiscardReadback,
                }
            }
        }
    }
}

pub(crate) struct SpanCompiler {
    pub(crate) arena: SpanArena,
    job: Option<SpanWork>,
}

impl SpanCompiler {
    pub(crate) fn new() -> Self {
        Self {
            arena: SpanArena::new(),
            job: None,
        }
    }

    fn source(&self, input: &Input, instruction: usize) -> Option<SpanWork> {
        SpanWork::source(input, instruction, self.arena.guards.len())
    }

    fn fusion(&self, operation: Binary, left: FamilyId, right: FamilyId) -> Option<SpanWork> {
        let Some(first) = self.arena.row(left) else {
            return None;
        };
        let Some(second) = self.arena.row(right) else {
            return None;
        };
        SpanWork::fusion(operation, first, second)
    }

    /// Service one circuit position or one unification/readback transition.
    /// Unsupported entries retain their checked circuit representation.
    fn step(&mut self, input: &Input, entries: &[ClaimEntry]) -> bool {
        let Some(&entry) = entries.get(self.arena.rows.len()) else {
            return true;
        };
        match self.job.take() {
            None => {
                let row = match entry.node {
                    FamilyNode::Pair { .. } | FamilyNode::Span(_) => {
                        self.job = self.source(input, entry.instruction);
                        None
                    }
                    FamilyNode::Join { left, right, .. } => {
                        self.job = self.fusion(Binary::Compose, left, right);
                        None
                    }
                    FamilyNode::Meet(left, right) => {
                        self.job = self.fusion(Binary::Meet, left, right);
                        None
                    }
                    FamilyNode::Alias(child) => self.arena.row(child),
                    FamilyNode::Converse(child) => match self.arena.row(child) {
                        Some(row) => Some(Row {
                            left: row.right,
                            right: row.left,
                            ..row
                        }),
                        None => None,
                    },
                    _ => None,
                };
                if self.job.is_none() {
                    self.arena.rows.push(row);
                }
            }
            Some(work) => match work.step(input, &mut self.arena.nodes, &mut self.arena.guards) {
                SpanWorkStep::Pending(next) => self.job = Some(next),
                SpanWorkStep::Ready(row) => self.arena.rows.push(Some(row)),
                SpanWorkStep::Empty | SpanWorkStep::Unavailable => self.arena.rows.push(None),
                SpanWorkStep::DiscardReadback => {
                    self.arena = SpanArena::new();
                    return true;
                }
            },
        }
        false
    }

    pub(crate) fn advance(
        &mut self,
        input: &Input,
        entries: &[ClaimEntry],
        mut slots: usize,
    ) -> bool {
        while slots > 0 {
            slots -= 1;
            if self.step(input, entries) {
                return true;
            }
        }
        false
    }
}
