use std::collections::HashMap;

use rwlog_term::{Node, TermId};

use crate::lowering::{
    emit, emit_span, patch_call, schedule_expr, span_slots, ExprJob, Visit, EMPTY,
};
use crate::{Arena, Expr, SourceProgram, SourceSortDef, SourceTerm, Span, SymbolId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Instruction {
    Empty,
    Unit,
    Equation(TermId, TermId),
    Domain(TermId),
    Call {
        target: usize,
        left: usize,
        right: usize,
    },
    Choice {
        left: usize,
        right: usize,
    },
    Both {
        left: usize,
        right: usize,
    },
    Hide {
        count: usize,
        body: usize,
    },
}

pub type SortCase = (SymbolId, Vec<Option<SymbolId>>);
pub type SortDefault = (Vec<(SymbolId, usize)>, Option<SymbolId>);

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SortDef {
    pub cases: Vec<SortCase>,
    pub rest: Option<SortDefault>,
}

#[derive(Debug)]
pub struct Plan {
    pub nodes: Vec<Instruction>,
    pub root: usize,
    pub arena: Arena,
    pub sorts: Vec<(SymbolId, SortDef)>,
    join_slots: HashMap<usize, usize>,
}

impl Plan {
    /// Choose a source boundary slot for indexing a conjunction's candidates.
    pub fn join_slot(&self, node: usize) -> Option<usize> {
        self.join_slots.get(&node).copied()
    }

    /// Lower all definitions and the query once. Named calls are resolved
    /// after emission so recursive targets require no unfolding.
    pub fn compile(program: SourceProgram, query: Expr) -> Self {
        let SourceProgram { defs, sorts } = program;
        let mut compiler = Compiler {
            arena: Arena::new(),
            nodes: vec![Instruction::Empty],
            calls: Vec::new(),
            join_slots: HashMap::new(),
        };
        let sorts = sorts
            .into_iter()
            .map(|(name, body)| {
                let id = compiler.arena.intern_symbol(&name);
                (id, compiler.sort(body))
            })
            .collect();
        let mut definitions = HashMap::with_capacity(defs.len());
        for (name, body) in defs {
            let target = compiler.expression(body);
            definitions.entry(name).or_insert(target);
        }
        let root = compiler.expression(query);
        for (index, name) in compiler.calls {
            assert!(
                patch_call(&mut compiler.nodes, index, definitions.get(&name).copied()),
                "only call instructions record a fixup"
            );
        }
        Self {
            nodes: compiler.nodes,
            root,
            arena: compiler.arena,
            sorts,
            join_slots: compiler.join_slots,
        }
    }
}

struct Compiler {
    arena: Arena,
    nodes: Vec<Instruction>,
    calls: Vec<(usize, String)>,
    join_slots: HashMap<usize, usize>,
}

enum TermJob {
    Visit(SourceTerm),
    App,
}

impl Compiler {
    fn emit(&mut self, instruction: Instruction) -> usize {
        emit(&mut self.nodes, instruction)
    }

    fn expression(&mut self, expr: Expr) -> usize {
        let mut jobs = vec![ExprJob::Visit(expr, 0, 1)];
        let mut results = Vec::new();
        while let Some(job) = jobs.pop() {
            match job {
                ExprJob::Visit(expr, left, right) => {
                    match schedule_expr(&mut jobs, expr, left, right) {
                        Visit::Empty => results.push(EMPTY),
                        Visit::Span(span) => results.push(self.span(span, left, right)),
                        Visit::Descend => (),
                        Visit::Call(name) => {
                            let index = self.emit(Instruction::Call {
                                target: EMPTY,
                                left,
                                right,
                            });
                            self.calls.push((index, name));
                            results.push(index);
                        }
                    }
                }
                ExprJob::Choice | ExprJob::Both(_) => {
                    let right = results.pop().expect("compiled right child");
                    let left = results.pop().expect("compiled left child");
                    let instruction = match job {
                        ExprJob::Choice => Instruction::Choice { left, right },
                        _ => Instruction::Both { left, right },
                    };
                    let node = self.emit(instruction);
                    if let ExprJob::Both(slot) = job {
                        self.join_slots.insert(node, slot);
                    }
                    results.push(node);
                }
                ExprJob::Hide => {
                    let body = results.pop().expect("compiled composition");
                    results.push(self.emit(Instruction::Hide { count: 1, body }));
                }
            }
        }
        results.pop().expect("compiled expression")
    }

    fn span(&mut self, span: Span, left: usize, right: usize) -> usize {
        let mut locals = HashMap::new();
        let left_pattern = self.term(span.l, &mut locals);
        let right_pattern = self.term(span.r, &mut locals);
        let constraints: Vec<_> = span
            .c
            .into_iter()
            .map(|term| self.term(term, &mut locals))
            .collect();
        let count = locals.len();

        let (left, right) = span_slots(left, right, count);
        let left_slot = self.arena.intern(Node::Var(left));
        let right_slot = self.arena.intern(Node::Var(right));
        emit_span(
            &mut self.nodes,
            (left_slot, left_pattern),
            (right_slot, right_pattern),
            &constraints,
            count,
        )
    }

    fn term(&mut self, term: SourceTerm, locals: &mut HashMap<usize, usize>) -> TermId {
        let mut jobs = vec![TermJob::Visit(term)];
        let mut results = Vec::new();
        while let Some(job) = jobs.pop() {
            let node = match job {
                TermJob::Visit(SourceTerm::Var(index)) => {
                    let next = locals.len();
                    Node::Var(*locals.entry(index).or_insert(next))
                }
                TermJob::Visit(SourceTerm::Sym(name)) => Node::Sym(self.arena.intern_symbol(&name)),
                TermJob::Visit(SourceTerm::App(function, argument)) => {
                    jobs.extend([
                        TermJob::App,
                        TermJob::Visit(*argument),
                        TermJob::Visit(*function),
                    ]);
                    continue;
                }
                TermJob::App => {
                    let argument = results.pop().expect("compiled argument");
                    let function = results.pop().expect("compiled function");
                    Node::App(function, argument)
                }
            };
            results.push(self.arena.intern(node));
        }
        results.pop().expect("compiled term")
    }

    fn sort(&mut self, sort: SourceSortDef) -> SortDef {
        let cases = sort
            .cases
            .into_iter()
            .map(|(name, arguments)| {
                let head = self.arena.intern_symbol(&name);
                let arguments = arguments
                    .into_iter()
                    .map(|name| name.map(|name| self.arena.intern_symbol(&name)))
                    .collect();
                (head, arguments)
            })
            .collect();
        let rest = sort.rest.map(|(excluded, child)| {
            let excluded = excluded
                .into_iter()
                .map(|(name, arity)| (self.arena.intern_symbol(&name), arity))
                .collect();
            let child = child.map(|name| self.arena.intern_symbol(&name));
            (excluded, child)
        });
        SortDef { cases, rest }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn recursive_calls_resolve_to_ordered_definition_roots() {
        let program = SourceProgram {
            defs: vec![
                ("a".into(), Expr::Call("b".into())),
                ("b".into(), Expr::Call("a".into())),
                ("a".into(), Expr::Zero),
            ],
            sorts: Vec::new(),
        };
        let query = Expr::Or(
            Box::new(Expr::Call("a".into())),
            Box::new(Expr::Call("missing".into())),
        );
        let plan = Plan::compile(program, query);

        assert_eq!(plan.root, 5);
        assert_eq!(
            plan.nodes,
            [
                Instruction::Empty,
                Instruction::Call {
                    target: 2,
                    left: 0,
                    right: 1
                },
                Instruction::Call {
                    target: 1,
                    left: 0,
                    right: 1
                },
                Instruction::Call {
                    target: 1,
                    left: 0,
                    right: 1
                },
                Instruction::Call {
                    target: 0,
                    left: 0,
                    right: 1
                },
                Instruction::Choice { left: 3, right: 4 },
            ]
        );
    }

    #[test]
    fn composition_scopes_dense_span_variables_and_keeps_constraint_order() {
        let span = Span {
            l: SourceTerm::Var(73),
            r: SourceTerm::Sym("a".into()),
            c: vec![SourceTerm::Var(129), SourceTerm::Var(73)],
        };
        let query = Expr::Seq(
            Box::new(Expr::Conv(Box::new(Expr::Span(span)))),
            Box::new(Expr::Call("missing".into())),
        );
        let plan = Plan::compile(SourceProgram::default(), query);
        let nodes = &plan.nodes;
        let terms = plan.arena.nodes();
        let Instruction::Hide { count: 1, body } = nodes[plan.root] else {
            panic!("composition should bind its middle slot");
        };
        let Instruction::Both { left, right } = nodes[body] else {
            panic!("composition should lower to a conjunction");
        };
        assert_eq!(
            nodes[right],
            Instruction::Call {
                target: 0,
                left: 0,
                right: 2
            }
        );
        let Instruction::Hide { count: 2, body } = nodes[left] else {
            panic!("the span should bind its two distinct local variables");
        };
        let Instruction::Both { left, right } = nodes[body] else {
            panic!("the span should start with its left endpoint equation");
        };
        let Instruction::Equation(slot, pattern) = nodes[left] else {
            panic!("expected the left endpoint equation");
        };
        assert_eq!((terms[slot], terms[pattern]), (Node::Var(2), Node::Var(0)));
        let Instruction::Both { left, right } = nodes[right] else {
            panic!("expected the right endpoint equation before constraints");
        };
        let Instruction::Equation(slot, pattern) = nodes[left] else {
            panic!("expected the right endpoint equation");
        };
        assert_eq!(terms[slot], Node::Var(3));
        assert_eq!(
            terms[pattern],
            Node::Sym(plan.arena.symbol_id("a").unwrap())
        );

        let mut tail = right;
        for expected in [Node::Var(1), Node::Var(0)] {
            let Instruction::Both { left, right } = nodes[tail] else {
                panic!("expected a constraint in source order");
            };
            let Instruction::Domain(term) = nodes[left] else {
                panic!("expected a domain instruction");
            };
            assert_eq!(terms[term], expected);
            tail = right;
        }
        assert_eq!(nodes[tail], Instruction::Unit);

        for (index, instruction) in nodes.iter().enumerate() {
            match instruction {
                Instruction::Both { left, right } | Instruction::Choice { left, right } => {
                    assert!(*left < index && *right < index);
                }
                Instruction::Hide { body, .. } => assert!(*body < index),
                _ => (),
            }
        }
    }

    #[test]
    fn ranked_sort_cases_and_defaults_keep_their_order() {
        let sort = SourceSortDef {
            cases: vec![
                ("f".into(), vec![Some("s".into())]),
                ("f".into(), vec![None]),
                ("f".into(), vec![]),
            ],
            rest: Some((vec![("f".into(), 2), ("g".into(), 0)], Some("s".into()))),
        };
        let program = SourceProgram {
            defs: Vec::new(),
            sorts: vec![("s".into(), sort), ("s".into(), SourceSortDef::default())],
        };
        let plan = Plan::compile(program, Expr::Zero);
        let s = plan.arena.symbol_id("s").unwrap();
        let f = plan.arena.symbol_id("f").unwrap();
        let g = plan.arena.symbol_id("g").unwrap();
        assert_eq!(
            plan.sorts,
            [
                (
                    s,
                    SortDef {
                        cases: vec![(f, vec![Some(s)]), (f, vec![None]), (f, vec![])],
                        rest: Some((vec![(f, 2), (g, 0)], Some(s))),
                    },
                ),
                (s, SortDef::default()),
            ]
        );
    }
}
