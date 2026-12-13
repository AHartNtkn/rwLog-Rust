//! Build and validate the raw tape retained by the protected reference lane.

use crate::validation::{self, ValidationBudget, ValidationError};
use rwlog_certificate::gate::{CheckedStructure, Query as Protected, SourceClaims};
use rwlog_certificate::machine::Input;
use rwlog_certificate::query::Query;
use rwlog_certificate::source::{
    Bindings, Instruction, Sort, SortCase, SortDefault, TermRecord, Window, APPLICATION, SYMBOL,
    VARIABLE,
};
use rwlog_graph::{Expr, SourceProgram, SourceSortDef, SourceTerm, Span};
use std::collections::HashMap;

#[derive(Default)]
pub(crate) struct Tape {
    pub symbols: Vec<String>,
    pub terms: Vec<TermRecord>,
    pub term_ground: Vec<bool>,
    pub expressions: Vec<Instruction>,
    pub guards: Vec<usize>,
}

struct Encoder<'a> {
    tape: Tape,
    symbols: HashMap<&'a str, usize>,
    term_ids: HashMap<TermRecord, usize>,
    definitions: HashMap<&'a str, usize>,
    cases: Vec<SortCase>,
    arguments: Vec<Option<usize>>,
    exclusions: Vec<(usize, usize)>,
}

#[derive(Clone, Copy)]
enum Binary {
    Or,
    And,
    Seq,
}

enum ExpressionWork<'a> {
    Visit(&'a Expr),
    Conv,
    Binary(Binary),
}

enum TermWork<'a> {
    Visit(&'a SourceTerm),
    App,
}

impl<'a> Encoder<'a> {
    fn symbol(&mut self, spelling: &'a str) -> usize {
        if let Some(&id) = self.symbols.get(spelling) {
            return id;
        }
        let id = self.tape.symbols.len();
        self.tape.symbols.push(spelling.to_owned());
        self.symbols.insert(spelling, id);
        id
    }

    fn term(&mut self, root: &'a SourceTerm) -> usize {
        let mut work = vec![TermWork::Visit(root)];
        let mut results = Vec::new();
        while let Some(step) = work.pop() {
            let record = match step {
                TermWork::Visit(SourceTerm::Var(slot)) => (VARIABLE, *slot, 0),
                TermWork::Visit(SourceTerm::Sym(spelling)) => (SYMBOL, self.symbol(spelling), 0),
                TermWork::Visit(SourceTerm::App(left, right)) => {
                    work.push(TermWork::App);
                    work.push(TermWork::Visit(right));
                    work.push(TermWork::Visit(left));
                    continue;
                }
                TermWork::App => {
                    let right = results.pop().expect("encoded term argument");
                    let left = results.pop().expect("encoded term function");
                    (APPLICATION, left, right)
                }
            };
            let id = *self.term_ids.entry(record).or_insert_with(|| {
                let id = self.tape.terms.len();
                let ground = match record {
                    (SYMBOL, ..) => true,
                    (APPLICATION, left, right) => {
                        self.tape.term_ground[left] && self.tape.term_ground[right]
                    }
                    _ => false,
                };
                self.tape.terms.push(record);
                self.tape.term_ground.push(ground);
                id
            });
            results.push(id);
        }
        results.pop().expect("encoded term root")
    }

    fn span(&mut self, span: &'a Span) -> Instruction {
        let left = self.term(&span.l);
        let right = self.term(&span.r);
        let first = self.tape.guards.len();
        for guard in &span.c {
            let term = self.term(guard);
            self.tape.guards.push(term);
        }
        Instruction::Span {
            left,
            right,
            guards: Window {
                first,
                end: self.tape.guards.len(),
            },
        }
    }

    fn expression(&mut self, root: &'a Expr) -> Option<usize> {
        let mut work = vec![ExpressionWork::Visit(root)];
        let mut results = Vec::new();
        while let Some(step) = work.pop() {
            let instruction = match step {
                ExpressionWork::Visit(Expr::Zero) => Instruction::Zero,
                ExpressionWork::Visit(Expr::Span(span)) => self.span(span),
                ExpressionWork::Visit(Expr::Call(name)) => Instruction::Call {
                    definition: *self.definitions.get(name.as_str())?,
                },
                ExpressionWork::Visit(Expr::Conv(body)) => {
                    work.push(ExpressionWork::Conv);
                    work.push(ExpressionWork::Visit(body));
                    continue;
                }
                ExpressionWork::Visit(input) => {
                    let (operation, left, right) = match input {
                        Expr::Or(left, right) => (Binary::Or, left, right),
                        Expr::And(left, right) => (Binary::And, left, right),
                        Expr::Seq(left, right) => (Binary::Seq, left, right),
                        _ => unreachable!("binary expression"),
                    };
                    work.push(ExpressionWork::Binary(operation));
                    work.push(ExpressionWork::Visit(right));
                    work.push(ExpressionWork::Visit(left));
                    continue;
                }
                ExpressionWork::Conv => Instruction::Conv {
                    body: results.pop()?,
                },
                ExpressionWork::Binary(operation) => {
                    let right = results.pop()?;
                    let left = results.pop()?;
                    match operation {
                        Binary::Or => Instruction::Or { left, right },
                        Binary::And => Instruction::And { left, right },
                        Binary::Seq => Instruction::Seq { left, right },
                    }
                }
            };
            results.push(self.tape.expressions.len());
            self.tape.expressions.push(instruction);
        }
        results.pop()
    }

    fn sort(&mut self, source: &'a SourceSortDef) -> Sort {
        let first = self.cases.len();
        for (head, arguments) in &source.cases {
            let head = self.symbol(head);
            let first = self.arguments.len();
            for argument in arguments {
                let id = argument.as_deref().map(|name| self.symbol(name));
                self.arguments.push(id);
            }
            self.cases.push(SortCase {
                head,
                arguments: Window {
                    first,
                    end: self.arguments.len(),
                },
            });
        }
        let cases = Window {
            first,
            end: self.cases.len(),
        };
        let rest = source.rest.as_ref().map(|(exclusions, argument)| {
            let first = self.exclusions.len();
            for (head, arity) in exclusions {
                let head = self.symbol(head);
                self.exclusions.push((head, *arity));
            }
            SortDefault {
                excluded: Window {
                    first,
                    end: self.exclusions.len(),
                },
                argument: argument.as_deref().map(|name| self.symbol(name)),
            }
        });
        Sort { cases, rest }
    }
}

fn declaration_order(names: &[usize]) -> Vec<usize> {
    let mut positions: Vec<_> = (0..names.len()).collect();
    positions.sort_unstable_by_key(|&position| names[position]);
    positions
}

/// Release the boxed source with bounded call-stack use after startup.
pub(crate) fn release(program: SourceProgram, query: Expr) {
    let mut expressions: Vec<_> = program.defs.into_iter().map(|(_, body)| body).collect();
    expressions.push(query);
    let mut terms = Vec::new();
    while let Some(expr) = expressions.pop() {
        match expr {
            Expr::Or(left, right) | Expr::And(left, right) | Expr::Seq(left, right) => {
                expressions.push(*right);
                expressions.push(*left);
            }
            Expr::Conv(body) => expressions.push(*body),
            Expr::Span(span) => {
                terms.extend(span.c);
                terms.push(span.r);
                terms.push(span.l);
                while let Some(term) = terms.pop() {
                    if let SourceTerm::App(left, right) = term {
                        terms.push(*right);
                        terms.push(*left);
                    }
                }
            }
            Expr::Zero | Expr::Call(_) => {}
        }
    }
}

pub(crate) fn start(
    program: &SourceProgram,
    query: &Expr,
    structure: CheckedStructure<'_>,
    budget: ValidationBudget,
) -> Result<(Query, Vec<String>), ValidationError> {
    let mut encoder = Encoder {
        tape: Tape::default(),
        symbols: HashMap::new(),
        term_ids: HashMap::new(),
        definitions: program
            .defs
            .iter()
            .enumerate()
            .map(|(index, (name, _))| (name.as_str(), index))
            .collect(),
        cases: Vec::new(),
        arguments: Vec::new(),
        exclusions: Vec::new(),
    };

    let mut definitions = Vec::with_capacity(program.defs.len());
    let mut bodies = Vec::with_capacity(program.defs.len());
    for (name, body) in &program.defs {
        definitions.push(encoder.symbol(name));
        bodies.push(
            encoder
                .expression(body)
                .ok_or(ValidationError::SourceCertificateRejected)?,
        );
    }
    let root = encoder
        .expression(query)
        .ok_or(ValidationError::SourceCertificateRejected)?;

    let mut sort_names = Vec::with_capacity(program.sorts.len());
    let mut sorts = Vec::with_capacity(program.sorts.len());
    for (name, sort) in &program.sorts {
        sort_names.push(encoder.symbol(name));
        sorts.push(encoder.sort(sort));
    }

    let disequality = encoder.symbols.get("!=").copied();
    let Tape {
        symbols,
        terms,
        term_ground,
        expressions,
        guards,
    } = encoder.tape;
    let mut sorted_symbols: Vec<_> = (0..symbols.len()).collect();
    sorted_symbols.sort_unstable_by(|&left, &right| symbols[left].cmp(&symbols[right]));
    let definition_order = declaration_order(&definitions);
    let mut term_order: Vec<_> = (0..terms.len()).collect();
    term_order.sort_unstable_by_key(|&handle| terms[handle]);
    let input = Input {
        terms,
        instructions: expressions,
        guards,
        bodies,
        root,
        term_order,
        term_ground,
        disequality,
    };
    let mut work = budget.max_sort_work;
    let pending = Protected::start(
        structure,
        input,
        SourceClaims {
            symbols: &symbols,
            sorted_symbols: &sorted_symbols,
            definitions: Bindings {
                names: &definitions,
                sorted: &definition_order,
            },
            sort_names: &sort_names,
            sorts: &sorts,
            cases: &encoder.cases,
            arguments: &encoder.arguments,
            exclusions: &encoder.exclusions,
        },
        &mut work,
    )
    .map_err(validation::sort_input_error)?
    .ok_or(ValidationError::SourceCertificateRejected)?;
    let checked = validation::validate_sorts(pending, budget, work)?;
    Ok((Query::new(checked), symbols))
}
