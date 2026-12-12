//! Owns required service and the public answer prefix.

use crate::machine::{Input, Reference, Row, Step};
use crate::portfolio::{Lane, Reservation};
use crate::source::{check_source, Bindings, Sort, SortCase, SourceTape};
use rwlog_graph::{Expr, SourceProgram};
use rwlog_term::Node;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Pending,
    Complete,
    Malformed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Advance {
    pub status: Status,
    pub spent: usize,
    pub first: usize,
    pub end: usize,
    pub graph_slots: usize,
}

pub struct Query {
    reference: Reference,
    reservation: Reservation,
    published: Vec<usize>,
    status: Status,
}

/// Source correspondence claims that are needed only during startup.
pub struct SourceClaims<'a> {
    pub symbols: &'a [String],
    pub sorted_symbols: &'a [usize],
    pub definitions: Bindings<'a>,
    pub sort_names: Bindings<'a>,
    pub sorts: &'a [Sort],
    pub cases: &'a [SortCase],
    pub arguments: &'a [Option<usize>],
    pub exclusions: &'a [(usize, usize)],
}

impl Query {
    /// Check the same owned tape that the protected lane will execute.
    pub fn start(
        program: &SourceProgram,
        query: &Expr,
        input: Input,
        claims: SourceClaims<'_>,
    ) -> Option<Self> {
        let tape = SourceTape {
            symbols: claims.symbols,
            sorted_symbols: claims.sorted_symbols,
            terms: &input.terms,
            expressions: &input.instructions,
            guards: &input.guards,
            definitions: claims.definitions,
            bodies: &input.bodies,
            sort_names: claims.sort_names,
            sorts: claims.sorts,
            cases: claims.cases,
            arguments: claims.arguments,
            exclusions: claims.exclusions,
            root: input.root,
        };
        if !check_source(program, query, tape) {
            return None;
        }
        Some(Self {
            reference: Reference::new(input),
            reservation: Reservation::graph_first(),
            published: Vec::new(),
            status: Status::Pending,
        })
    }

    /// Service the protected policy and reserve graph work as separate data.
    /// The emitted range indexes the prefix returned by answer().
    pub fn advance(&mut self, work: usize, graph_available: bool) -> Advance {
        let first = self.published.len();
        let mut spent = 0;
        let mut graph_slots = 0;
        while spent < work && matches!(self.status, Status::Pending) {
            match self.reservation.take(graph_available) {
                Lane::Graph => graph_slots += 1,
                Lane::Reference => match self.reference.step() {
                    Step::Pending => {}
                    Step::Emit(row) => self.published.push(row),
                    Step::Complete => self.status = Status::Complete,
                    Step::Malformed => self.status = Status::Malformed,
                },
            }
            spent += 1;
        }
        Advance {
            status: self.status,
            spent,
            first,
            end: self.published.len(),
            graph_slots,
        }
    }

    pub fn status(&self) -> Status {
        self.status
    }

    pub fn answer(&self, index: usize) -> Option<Row> {
        if index < self.published.len() {
            self.reference.row(self.published[index])
        } else {
            None
        }
    }

    pub fn nodes(&self) -> &[Node] {
        self.reference.nodes()
    }

    pub fn guards(&self) -> &[usize] {
        self.reference.guards()
    }
}
