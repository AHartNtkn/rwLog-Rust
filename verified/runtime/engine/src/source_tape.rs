//! Build and validate the raw tape retained by the protected reference lane.

use rwlog_certificate::source::{
    check_source, Bindings, Instruction, Sort, SortCase, SortDefault, SourceTape, TermRecord,
    Window, APPLICATION, SYMBOL, VARIABLE,
};
use rwlog_graph::{Expr, SourceProgram, SourceSortDef, SourceTerm, Span};
use std::collections::HashMap;

#[derive(Default)]
pub(crate) struct Tape {
    pub symbols: Vec<String>,
    pub terms: Vec<TermRecord>,
    pub expressions: Vec<Instruction>,
    pub guards: Vec<usize>,
}

pub(crate) struct CheckedSource {
    tape: Tape,
    bodies: Vec<usize>,
    root: usize,
}

struct Encoder<'a> {
    tape: Tape,
    symbols: HashMap<&'a str, usize>,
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
            results.push(self.tape.terms.len());
            self.tape.terms.push(record);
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

impl CheckedSource {
    pub(crate) fn tape(&self) -> &Tape {
        &self.tape
    }

    pub(crate) fn body(&self, definition: usize) -> Option<usize> {
        self.bodies.get(definition).copied()
    }

    pub(crate) fn root(&self) -> usize {
        self.root
    }

    pub(crate) fn build(program: &SourceProgram, query: &Expr) -> Option<Self> {
        let mut encoder = Encoder {
            tape: Tape::default(),
            symbols: HashMap::new(),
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
            bodies.push(encoder.expression(body)?);
        }
        let root = encoder.expression(query)?;

        let mut sort_names = Vec::with_capacity(program.sorts.len());
        let mut sorts = Vec::with_capacity(program.sorts.len());
        for (name, sort) in &program.sorts {
            sort_names.push(encoder.symbol(name));
            sorts.push(encoder.sort(sort));
        }

        let symbols = &encoder.tape.symbols;
        let mut sorted_symbols: Vec<_> = (0..symbols.len()).collect();
        sorted_symbols.sort_unstable_by(|&left, &right| symbols[left].cmp(&symbols[right]));
        let definition_order = declaration_order(&definitions);
        let sort_order = declaration_order(&sort_names);
        if !check_source(
            program,
            query,
            SourceTape {
                symbols,
                sorted_symbols: &sorted_symbols,
                terms: &encoder.tape.terms,
                expressions: &encoder.tape.expressions,
                guards: &encoder.tape.guards,
                definitions: Bindings {
                    names: &definitions,
                    sorted: &definition_order,
                },
                bodies: &bodies,
                sort_names: Bindings {
                    names: &sort_names,
                    sorted: &sort_order,
                },
                sorts: &sorts,
                cases: &encoder.cases,
                arguments: &encoder.arguments,
                exclusions: &encoder.exclusions,
                root,
            },
        ) {
            return None;
        }
        Some(Self {
            tape: encoder.tape,
            bodies,
            root,
        })
    }
}
