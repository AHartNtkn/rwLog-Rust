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
}

pub(crate) struct SpanCompiler {
    pub(crate) arena: SpanArena,
    job: Option<Job>,
}

impl SpanCompiler {
    pub(crate) fn new() -> Self {
        Self {
            arena: SpanArena::new(),
            job: None,
        }
    }

    fn source(&self, input: &Input, instruction: usize) -> Option<Job> {
        let Some(&Instruction::Span {
            left,
            right,
            guards,
        }) = input.instructions.get(instruction)
        else {
            return None;
        };
        Some(Job::Read(Readback::new(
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
            self.arena.guards.len(),
        )))
    }

    fn fusion(&self, operation: Binary, left: FamilyId, right: FamilyId) -> Option<Job> {
        let Some(first) = self.arena.row(left) else {
            return None;
        };
        let Some(second) = self.arena.row(right) else {
            return None;
        };
        let Some(unifier) = begin_fusion(operation, first, second) else {
            return None;
        };
        Some(Job::Match {
            unifier,
            operation,
            first,
            second,
        })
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
            Some(Job::Match {
                mut unifier,
                operation,
                first,
                second,
            }) => {
                if !unifier.has_room() {
                    self.arena.rows.push(None);
                    return false;
                }
                match unifier.step(&self.arena.nodes) {
                    Status::Pending => {
                        self.job = Some(Job::Match {
                            unifier,
                            operation,
                            first,
                            second,
                        });
                    }
                    Status::Solved => {
                        match fused_readback(
                            operation,
                            first,
                            second,
                            unifier.into_bindings(),
                            self.arena.guards.len(),
                        ) {
                            Some(reader) => self.job = Some(Job::Read(reader)),
                            None => self.arena.rows.push(None),
                        }
                    }
                    Status::NoSolution | Status::Malformed => self.arena.rows.push(None),
                }
            }
            Some(Job::Read(mut reader)) => {
                if !reader.has_room(&self.arena.nodes, &self.arena.guards) {
                    self.arena = SpanArena::new();
                    return true;
                }
                match reader.step(input, &mut self.arena.nodes, &mut self.arena.guards) {
                    ReadStep::Pending => self.job = Some(Job::Read(reader)),
                    ReadStep::Ready(row) => self.arena.rows.push(Some(row)),
                    ReadStep::Malformed => {
                        self.arena = SpanArena::new();
                        return true;
                    }
                }
            }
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
