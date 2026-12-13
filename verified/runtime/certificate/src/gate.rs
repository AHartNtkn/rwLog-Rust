//! Owns required service and the public answer prefix.

use crate::answer::SpanReadout;
use crate::ground::{self, Automaton, Declarations, Scope};
use crate::machine::{Input, Reference, Row, Step};
use crate::portfolio::{Lane, Reservation};
use crate::source::{
    check_source_with_names, Bindings, Instruction, NameBytes, Sort, SortCase, SourceTape,
    Utf8Bytes, Window,
};
use crate::source_index;
use rwlog_graph::source_structure::{self, DefinitionNames, StructureError};
use rwlog_graph::{Expr, SortDef, SourceProgram};
use rwlog_sorts::{sort_input, sort_wellformed};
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

/// Checked source awaiting admissibility of its own encoded declarations.
pub struct PendingStartup {
    query: Query,
    encoded: sort_input::Input,
    declarations: Declarations,
    symbol_count: usize,
}

/// A source whose own structure, tape, and declaration order were checked.
pub struct AdmittedSource {
    pub(crate) protected: Query,
    pub(crate) automaton: Automaton,
}

impl AdmittedSource {
    pub fn scope(&self) -> Scope<'_> {
        Scope {
            input: self.protected.input(),
            automaton: &self.automaton,
        }
    }

    pub fn protected(&self) -> &Query {
        &self.protected
    }

    pub fn protected_mut(&mut self) -> &mut Query {
        &mut self.protected
    }
}

pub enum SortStartupError {
    MissingCertificate,
    IllFormed,
    Certificate(sort_wellformed::Failure),
}

impl PendingStartup {
    pub fn sorts(&self) -> &sort_input::Input {
        &self.encoded
    }

    pub fn finish(
        self,
        witness: Option<(sort_wellformed::OwnedCertificate, sort_wellformed::Limits)>,
    ) -> Result<AdmittedSource, SortStartupError> {
        if self.encoded.declarations.is_empty() {
            let automaton = ground::empty(self.query.input());
            return Ok(AdmittedSource {
                protected: self.query,
                automaton,
            });
        }
        let Some((certificate, limits)) = witness else {
            return Err(SortStartupError::MissingCertificate);
        };
        let Some(anchor) = certificate.columns.get(0) else {
            return Err(SortStartupError::Certificate(
                sort_wellformed::Failure::SortCertificate(
                    rwlog_sorts::sort_automata::CheckError::InvalidTable,
                ),
            ));
        };
        match sort_wellformed::check_prepared(
            &self.encoded.declarations,
            certificate.view(&anchor.member),
            limits,
        ) {
            Ok(true) => {
                let automaton = ground::prepare(
                    self.query.input(),
                    &self.declarations,
                    self.symbol_count,
                    certificate,
                );
                Ok(AdmittedSource {
                    protected: self.query,
                    automaton,
                })
            }
            Ok(false) => Err(SortStartupError::IllFormed),
            Err(error) => Err(SortStartupError::Certificate(error)),
        }
    }
}

/// Source correspondence claims that are needed only during startup.
pub struct SourceClaims<'a> {
    pub symbols: &'a [String],
    pub sorted_symbols: &'a [usize],
    pub definitions: Bindings<'a>,
    pub sort_names: &'a [usize],
    pub sorts: &'a [Sort],
    pub cases: &'a [SortCase],
    pub arguments: &'a [Option<usize>],
    pub exclusions: &'a [(usize, usize)],
}

/// Borrow the exact source accepted by structural validation.
pub struct CheckedStructure<'source> {
    program: &'source SourceProgram,
    query: &'source Expr,
}

pub fn check_structure<'source, Names: DefinitionNames<'source>>(
    program: &'source SourceProgram,
    query: &'source Expr,
    names: &mut Names,
) -> Result<CheckedStructure<'source>, StructureError<'source>> {
    match validate_structure(&program.defs, query, names) {
        Ok(()) => Ok(CheckedStructure { program, query }),
        Err(error) => Err(error),
    }
}

fn validate_structure<'source, Names: DefinitionNames<'source>>(
    definitions: &'source [(String, Expr)],
    query: &'source Expr,
    names: &mut Names,
) -> Result<(), StructureError<'source>> {
    source_structure::check(definitions, query, names)
}

fn sort_arguments(values: &[Option<usize>], window: Window) -> Option<Vec<Option<usize>>> {
    if window.first > window.end || window.end > values.len() {
        return None;
    }
    let mut copied = Vec::new();
    let mut i = window.first;
    while i < window.end {
        copied.push(values[i]);
        i += 1;
    }
    Some(copied)
}

fn sort_exclusions(values: &[(usize, usize)], window: Window) -> Option<Vec<(usize, usize)>> {
    if window.first > window.end || window.end > values.len() {
        return None;
    }
    let mut copied = Vec::new();
    let mut i = window.first;
    while i < window.end {
        copied.push(values[i]);
        i += 1;
    }
    Some(copied)
}

fn sort_cases(
    records: &[SortCase],
    arguments: &[Option<usize>],
    window: Window,
) -> Option<Vec<rwlog_graph::SortCase>> {
    if window.first > window.end || window.end > records.len() {
        return None;
    }
    let mut cases = Vec::new();
    let mut index = window.first;
    while index < window.end {
        let case = records[index];
        let Some(children) = sort_arguments(arguments, case.arguments) else {
            return None;
        };
        cases.push((case.head, children));
        index += 1;
    }
    Some(cases)
}

fn sort_declarations(
    names: &[usize],
    sorts: &[Sort],
    cases: &[SortCase],
    arguments: &[Option<usize>],
    exclusions: &[(usize, usize)],
) -> Option<Vec<(usize, SortDef)>> {
    if names.len() != sorts.len() {
        return None;
    }
    let mut declarations = Vec::new();
    let mut index = 0;
    while index < sorts.len() {
        let row = sorts[index];
        let Some(cases) = sort_cases(cases, arguments, row.cases) else {
            return None;
        };
        let rest = match row.rest {
            Some(rest) => {
                let Some(excluded) = sort_exclusions(exclusions, rest.excluded) else {
                    return None;
                };
                Some((excluded, rest.argument))
            }
            None => None,
        };
        declarations.push((names[index], SortDef { cases, rest }));
        index += 1;
    }
    Some(declarations)
}

impl Query {
    pub(crate) fn input(&self) -> &Input {
        self.reference.input()
    }

    /// Check the exact owned source tape and stage its sorts for admissibility.
    pub fn start(
        structure: CheckedStructure<'_>,
        input: Input,
        claims: SourceClaims<'_>,
        work: &mut usize,
    ) -> Result<Option<PendingStartup>, sort_input::InputError> {
        Self::start_with_names(&Utf8Bytes, structure, input, claims, work)
    }

    pub(crate) fn start_with_names<Names: NameBytes>(
        names: &Names,
        structure: CheckedStructure<'_>,
        input: Input,
        claims: SourceClaims<'_>,
        work: &mut usize,
    ) -> Result<Option<PendingStartup>, sort_input::InputError> {
        let symbol_count = claims.symbols.len();
        let Some((checked, sorts)) =
            Self::checked_source(names, structure.program, structure.query, input, claims)
        else {
            return Ok(None);
        };
        match sort_input::encode(&sorts, symbol_count, work) {
            Ok(encoded) => Ok(Some(PendingStartup {
                query: checked,
                encoded,
                declarations: sorts,
                symbol_count,
            })),
            Err(error) => Err(error),
        }
    }

    fn checked_source<Names: NameBytes>(
        names: &Names,
        program: &SourceProgram,
        query: &Expr,
        input: Input,
        claims: SourceClaims<'_>,
    ) -> Option<(Self, Vec<(usize, SortDef)>)> {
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
            disequality: input.disequality,
        };
        if !check_source_with_names(names, program, query, tape) {
            return None;
        }
        if !source_index::check_order(&input.terms, &input.term_order) {
            return None;
        }
        if !source_index::check_ground(&input.terms, &input.term_ground, claims.symbols.len()) {
            return None;
        }
        let Some(sorts) = sort_declarations(
            claims.sort_names,
            claims.sorts,
            claims.cases,
            claims.arguments,
            claims.exclusions,
        ) else {
            return None;
        };
        Some((
            Self {
                reference: Reference::new(input),
                reservation: Reservation::graph_first(),
                published: Vec::new(),
                status: Status::Pending,
            },
            sorts,
        ))
    }

    /// Read one lowering record for the relational planner.
    pub fn plan_record(&self, index: usize) -> Option<(u8, usize, usize, usize, usize)> {
        let input = self.input();
        let Some(&instruction) = input.instructions.get(index) else {
            return None;
        };
        let record = match instruction {
            Instruction::Zero => (0, 0, 0, 0, 0),
            Instruction::Span {
                left,
                right,
                guards,
            } => (1, left, right, guards.first, guards.end),
            Instruction::Or { left, right } => (2, left, right, 0, 0),
            Instruction::And { left, right } => (3, left, right, 0, 0),
            Instruction::Seq { left, right } => (4, left, right, 0, 0),
            Instruction::Conv { body } => (5, body, 0, 0, 0),
            Instruction::Call { definition } => {
                let Some(&body) = input.bodies.get(definition) else {
                    return None;
                };
                (6, body, 0, 0, 0)
            }
        };
        Some(record)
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

    pub fn published_len(&self) -> usize {
        self.published.len()
    }

    /// Materialize an authorized row with the exact public constraint slice.
    pub fn read_answer(&self, index: usize) -> Option<SpanReadout> {
        let Some(row) = self.answer(index) else {
            return None;
        };
        let guards = self.guards();
        if row.first_guard > row.end_guard || row.end_guard > guards.len() {
            return None;
        }
        let mut constraints = Vec::new();
        let mut cursor = row.first_guard;
        while cursor < row.end_guard {
            constraints.push(guards[cursor]);
            cursor += 1;
        }
        let mut columns = Vec::new();
        columns.push((0, row.left));
        columns.push((1, row.right));
        Some(SpanReadout {
            width: row.width,
            visible_width: row.visible_width,
            columns,
            constraints,
        })
    }
}
