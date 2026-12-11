use std::collections::HashMap;

use rwlog_term::{Node, TermId};

use crate::demand::{common, narrow, out_of_call, out_of_hidden_body, Slots};
use crate::lowering::{
    compile_term, emit, emit_span, patch_call, schedule_expr, span_slots, ExprJob, TermSink, Visit,
    EMPTY,
};
use crate::{Arena, Expr, GroundKey, SourceProgram, SourceSortDef, Span, SymbolId};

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
    mandatory: Vec<Option<GroundKey>>,
    slots: Vec<Slots>,
}

impl Plan {
    /// Choose a source boundary slot for indexing a conjunction's candidates.
    pub fn join_slot(&self, node: usize) -> Option<usize> {
        self.join_slots.get(&node).copied()
    }

    /// Ground bindings implied by every answer. None certifies emptiness.
    pub fn mandatory(&self, node: usize) -> Option<GroundKey> {
        if self.nodes.len() == self.mandatory.len() {
            self.mandatory.get(node).copied().flatten()
        } else {
            Some(GroundKey::default())
        }
    }

    pub fn relevant_facts(&self, node: usize, facts: GroundKey) -> GroundKey {
        self.slots
            .get(node)
            .map_or(facts, |slots| slots.filter_facts(facts))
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
            span_ports: HashMap::new(),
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
        let (term_slots, mandatory) = source_metadata(compiler.arena.nodes(), &compiler.nodes);
        let slots = node_slots(&compiler.nodes, &term_slots, &compiler.span_ports);
        Self {
            nodes: compiler.nodes,
            root,
            arena: compiler.arena,
            sorts,
            join_slots: compiler.join_slots,
            mandatory,
            slots,
        }
    }
}

fn source_metadata(terms: &[Node], nodes: &[Instruction]) -> (Vec<Slots>, Vec<Option<GroundKey>>) {
    let slots = term_slots(terms);
    let mandatory = mandatory_metadata(terms, nodes, &slots);
    (slots, mandatory)
}

fn mandatory_metadata(
    terms: &[Node],
    nodes: &[Instruction],
    term_slots: &[Slots],
) -> Vec<Option<GroundKey>> {
    let call_blind = mandatory_pass(terms, nodes, term_slots, None);
    mandatory_pass(terms, nodes, term_slots, Some(&call_blind))
}

/// A structural pass may consult the previous call-blind pass. This yields
/// ground facts from named bodies without doing a recursive static analysis.
fn mandatory_pass(
    terms: &[Node],
    nodes: &[Instruction],
    term_slots: &[Slots],
    call_blind: Option<&[Option<GroundKey>]>,
) -> Vec<Option<GroundKey>> {
    let mut facts = Vec::with_capacity(nodes.len());
    let mut pc = 0;
    while pc < nodes.len() {
        let inferred = mandatory_instruction(nodes[pc], terms, term_slots, &facts, call_blind);
        facts.push(inferred);
        pc += 1;
    }
    facts
}

fn mandatory_instruction(
    instruction: Instruction,
    terms: &[Node],
    term_slots: &[Slots],
    facts: &[Option<GroundKey>],
    call_blind: Option<&[Option<GroundKey>]>,
) -> Option<GroundKey> {
    match instruction {
        Instruction::Empty => None,
        Instruction::Unit | Instruction::Domain(_) => Some(GroundKey::EMPTY),
        Instruction::Equation(left, right) => equation_summary(
            left,
            right,
            variable_slot(terms[left]),
            variable_slot(terms[right]),
            term_slots[left].is_ground(),
            term_slots[right].is_ground(),
        ),
        Instruction::Choice { left, right } => match (facts[left], facts[right]) {
            (Some(first), Some(second)) => Some(common(first, second)),
            (Some(key), None) | (None, Some(key)) => Some(key),
            (None, None) => None,
        },
        Instruction::Both { left, right } => match (facts[left], facts[right]) {
            (Some(first), Some(second)) => narrow(first, second),
            _ => None,
        },
        Instruction::Hide { count, body } => match read_summary(facts, body) {
            Some(key) => Some(out_of_hidden_body(key, count)),
            None => None,
        },
        Instruction::Call {
            target,
            left,
            right,
        } => match call_blind {
            Some(previous) => match read_summary(previous, target) {
                Some(body) => out_of_call(body, left, right),
                None => None,
            },
            None => Some(GroundKey::EMPTY),
        },
    }
}

fn read_summary(facts: &[Option<GroundKey>], pc: usize) -> Option<GroundKey> {
    facts[pc]
}

fn variable_slot(term: Node) -> Option<usize> {
    match term {
        Node::Var(slot) => Some(slot),
        _ => None,
    }
}

fn equation_summary(
    left: TermId,
    right: TermId,
    left_slot: Option<usize>,
    right_slot: Option<usize>,
    left_ground: bool,
    right_ground: bool,
) -> Option<GroundKey> {
    if let (Some(slot), true) = (left_slot, right_ground) {
        return Some(GroundKey::one(slot, right));
    }
    if let (Some(slot), true) = (right_slot, left_ground) {
        return Some(GroundKey::one(slot, left));
    }
    if left_ground && right_ground && left != right {
        None
    } else {
        Some(GroundKey::EMPTY)
    }
}

fn term_slots(terms: &[Node]) -> Vec<Slots> {
    let mut slots: Vec<Slots> = Vec::with_capacity(terms.len());
    let mut index = 0;
    while index < terms.len() {
        let used = match read_term(terms, index) {
            Node::Var(slot) => Slots::one(slot),
            Node::Sym(_) => Slots::EMPTY,
            Node::App(left, right) => read_slots(&slots, left).union(read_slots(&slots, right)),
        };
        slots.push(used);
        index += 1;
    }
    slots
}

fn read_term(terms: &[Node], index: usize) -> Node {
    terms[index]
}

fn read_slots(slots: &[Slots], index: usize) -> Slots {
    slots[index]
}

fn node_slots(
    nodes: &[Instruction],
    term_slots: &[Slots],
    span_ports: &HashMap<usize, (usize, usize)>,
) -> Vec<Slots> {
    let mut slots: Vec<Slots> = Vec::with_capacity(nodes.len());
    for (pc, &instruction) in nodes.iter().enumerate() {
        let used = match instruction {
            Instruction::Empty | Instruction::Unit => Slots::EMPTY,
            Instruction::Equation(left, right) => term_slots[left].union(term_slots[right]),
            Instruction::Domain(term) => term_slots[term],
            Instruction::Call { left, right, .. } => Slots::one(left).union(Slots::one(right)),
            Instruction::Choice { left, right } | Instruction::Both { left, right } => {
                slots[left].union(slots[right])
            }
            Instruction::Hide { count, body } => match span_ports.get(&pc) {
                Some(&(left, right)) => Slots::one(left).union(Slots::one(right)),
                None => slots[body].out_of_hidden_body(count),
            },
        };
        slots.push(used);
    }
    slots
}

struct Compiler {
    arena: Arena,
    nodes: Vec<Instruction>,
    calls: Vec<(usize, String)>,
    join_slots: HashMap<usize, usize>,
    span_ports: HashMap<usize, (usize, usize)>,
}

struct TermScope<'a> {
    arena: &'a mut Arena,
    locals: HashMap<usize, usize>,
}

impl TermSink for TermScope<'_> {
    fn variable(&mut self, index: usize) -> TermId {
        let next = self.locals.len();
        let slot = *self.locals.entry(index).or_insert(next);
        self.arena.intern(Node::Var(slot))
    }

    fn symbol(&mut self, name: String) -> TermId {
        let symbol = self.arena.intern_symbol(&name);
        self.arena.intern(Node::Sym(symbol))
    }

    fn application(&mut self, function: TermId, argument: TermId) -> TermId {
        self.arena.intern(Node::App(function, argument))
    }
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
        let mut scope = TermScope {
            arena: &mut self.arena,
            locals: HashMap::new(),
        };
        let left_pattern = compile_term(&mut scope, span.l);
        let right_pattern = compile_term(&mut scope, span.r);
        let constraints: Vec<_> = span
            .c
            .into_iter()
            .map(|term| compile_term(&mut scope, term))
            .collect();
        let count = scope.locals.len();

        let (scoped_left, scoped_right) = span_slots(left, right, count);
        let left_slot = self.arena.intern(Node::Var(scoped_left));
        let right_slot = self.arena.intern(Node::Var(scoped_right));
        let root = emit_span(
            &mut self.nodes,
            (left_slot, left_pattern),
            (right_slot, right_pattern),
            &constraints,
            count,
        );
        self.span_ports.insert(root, (left, right));
        root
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
    use crate::SourceTerm;

    #[test]
    fn deeply_nested_terms_are_compiled_without_recursive_ownership() {
        let depth = 8192;
        let mut pattern = SourceTerm::Var(usize::MAX);
        for _ in 0..depth {
            pattern = SourceTerm::App(Box::new(SourceTerm::Sym("f".into())), Box::new(pattern));
        }
        let plan = Plan::compile(
            SourceProgram::default(),
            Expr::Span(Span {
                l: pattern,
                r: SourceTerm::Var(usize::MAX),
                c: vec![],
            }),
        );
        let Instruction::Hide { count: 1, body } = plan.nodes[plan.root] else {
            panic!("the shared source variable should occupy one dense slot");
        };
        let Instruction::Both { left, .. } = plan.nodes[body] else {
            panic!("expected the endpoint equations");
        };
        let Instruction::Equation(_, mut term) = plan.nodes[left] else {
            panic!("expected the left endpoint pattern");
        };
        let nodes = plan.arena.nodes();
        let symbol = plan.arena.symbol_id("f").unwrap();
        for _ in 0..depth {
            let Node::App(function, argument) = nodes[term] else {
                panic!("expected another application");
            };
            assert_eq!(nodes[function], Node::Sym(symbol));
            term = argument;
        }
        assert_eq!(nodes[term], Node::Var(0));
    }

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
