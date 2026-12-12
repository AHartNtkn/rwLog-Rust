use std::collections::HashMap;
use std::ops::Range;

use rwlog_term::{Node, TermId};

use crate::activation::{activation_at, Activation, ActivationError};
use crate::adapter::{compile_with_storage, Adapter, Storage};
use crate::cut_scope::Ports;
use crate::demand::{common, narrow, out_of_call, out_of_hidden_body, Slots};
use crate::sort_lowering::lower_sorts;
use crate::{
    Arena, CompletionLayers, CompletionProbe, Expr, GroundKey, LayerProgress, SortDef,
    SourceProgram, SymbolId,
};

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

#[derive(Debug)]
pub struct Plan {
    pub nodes: Vec<Instruction>,
    pub root: usize,
    pub arena: Arena,
    pub sorts: Vec<(SymbolId, SortDef)>,
    join_slots: HashMap<usize, usize>,
    mandatory: Vec<Option<GroundKey>>,
    constructor_empty: Vec<bool>,
    slots: Vec<Slots>,
    probe_ranges: Vec<Range<usize>>,
    completion_probes: Vec<CompletionProbe>,
    completion_ports: Vec<Option<Ports>>,
}

impl Plan {
    /// Choose a source boundary slot for indexing a conjunction's candidates.
    pub fn join_slot(&self, node: usize) -> Option<usize> {
        self.join_slots.get(&node).copied()
    }

    pub fn activation(&self, node: usize, key: GroundKey) -> Result<Activation, ActivationError> {
        activation_at(
            &self.nodes,
            &self.constructor_empty,
            &self.mandatory,
            &self.slots,
            node,
            key,
        )
    }

    pub fn completion_probe(&self, node: usize, position: usize) -> Option<CompletionProbe> {
        let range = self.probe_ranges.get(node)?.clone();
        self.completion_probes[range].get(position).copied()
    }

    pub fn completion_layers(&self) -> Option<CompletionLayers> {
        (!self.completion_ports.is_empty()).then(CompletionLayers::default)
    }

    /// Append a bounded cut step to the production tape. Derived instructions
    /// may use conservative metadata without changing activation semantics.
    pub fn extend_completion(&mut self, layers: &mut CompletionLayers) -> Option<LayerProgress> {
        let layer = layers.step(&mut self.nodes, &self.completion_ports, self.root);
        self.mandatory
            .resize(self.nodes.len(), Some(GroundKey::EMPTY));
        self.constructor_empty.resize(self.nodes.len(), false);
        self.slots.resize(self.nodes.len(), Slots::Unknown);
        let layer = layer?;
        for (new, original) in layer.joins {
            if let Some(slot) = self.join_slots.get(&original).copied() {
                self.join_slots.insert(new, slot);
            }
        }
        Some(layer.progress)
    }

    /// Lower all definitions and the query once. Named calls are resolved
    /// after emission so recursive targets require no unfolding.
    pub fn compile(program: SourceProgram, query: Expr) -> Self {
        let SourceProgram { defs, sorts } = program;
        let mut compiler = Compiler {
            arena: Arena::new(),
            definitions: HashMap::with_capacity(defs.len()),
            locals: HashMap::new(),
            join_slots: HashMap::new(),
            span_ports: HashMap::new(),
        };
        let interned_sorts = lower_sorts(&mut compiler.arena, &sorts);
        drop(sorts);
        let mut definitions: Vec<_> = defs.into_iter().map(Some).collect();
        let mut adapter = Adapter { store: compiler };
        let (mut nodes, root) = compile_with_storage(&mut adapter, &mut definitions, query);
        let mut compiler = adapter.store;
        let source_count = nodes.len();
        let source_has_calls = nodes
            .iter()
            .any(|node| matches!(node, Instruction::Call { .. }));
        let scoped_cut = if nodes
            .iter()
            .any(|node| matches!(node, Instruction::Choice { .. }))
            && source_has_calls
        {
            Some(crate::cut_scope::expose(&mut nodes, &mut compiler.arena))
        } else {
            None
        };
        let source_has_cycle = source_has_calls
            && scoped_cut
                .as_ref()
                .map_or_else(|| crate::cut_scope::has_cycle(&nodes), |cut| cut.has_cycle);
        let completion_ports = if source_has_cycle {
            nodes[..source_count]
                .iter()
                .map(|&instruction| match instruction {
                    Instruction::Call { left, right, .. } => {
                        Ports::encode(&mut compiler.arena, left, right)
                    }
                    _ => None,
                })
                .collect()
        } else {
            Vec::new()
        };
        let mut completion_probes = Vec::new();
        let mut probe_ranges = Vec::new();
        match crate::open_calls::build(&nodes) {
            Some(cut) => {
                if let Some(scoped_cut) = &scoped_cut {
                    for &(new, original) in &scoped_cut.joins {
                        if let Some(slot) = compiler.join_slots.get(&original).copied() {
                            compiler.join_slots.insert(new, slot);
                        }
                    }
                }
                for (original, &direct) in cut.probes[..source_count].iter().enumerate() {
                    let start = completion_probes.len();
                    completion_probes.extend(direct);
                    let scoped = scoped_cut
                        .as_ref()
                        .and_then(|cut| cut.source[original])
                        .and_then(|address| cut.probes[address]);
                    if let Some(scoped) = scoped {
                        if direct.is_none_or(|direct| direct.with_call != scoped.with_call) {
                            completion_probes.push(scoped);
                        }
                    }
                    probe_ranges.push(start..completion_probes.len());
                }
                for (new, original) in cut.join_origins {
                    if let Some(slot) = compiler.join_slots.get(&original).copied() {
                        compiler.join_slots.insert(new, slot);
                    }
                }
                nodes.extend(cut.instructions);
            }
            None => nodes.truncate(source_count),
        }
        let (term_slots, mandatory) = source_metadata(compiler.arena.nodes(), &nodes);
        let constructor_empty = crate::constructors::empty_nodes(compiler.arena.nodes(), &nodes);
        let slots = node_slots(&nodes, &term_slots, &compiler.span_ports);
        Self {
            nodes,
            root,
            arena: compiler.arena,
            sorts: interned_sorts,
            join_slots: compiler.join_slots,
            mandatory,
            constructor_empty,
            slots,
            probe_ranges,
            completion_probes,
            completion_ports,
        }
    }
}

fn read_mandatory(nodes: usize, facts: &[Option<GroundKey>], pc: usize) -> Option<GroundKey> {
    if nodes != facts.len() {
        return Some(GroundKey::EMPTY);
    }
    if pc < facts.len() {
        read_summary(facts, pc)
    } else {
        None
    }
}

fn permits_activation(mandatory: Option<GroundKey>, key: GroundKey) -> bool {
    match mandatory {
        Some(facts) => narrow(key, facts).is_some(),
        None => false,
    }
}

fn narrow_input(
    key: GroundKey,
    opposite: Option<GroundKey>,
    slots: Option<Slots>,
) -> Option<GroundKey> {
    match opposite {
        None => None,
        Some(facts) => {
            let relevant = match slots {
                None => facts,
                Some(slots) => slots.filter_facts(facts),
            };
            narrow(key, relevant)
        }
    }
}

fn narrow_pair(
    key: GroundKey,
    left: Option<GroundKey>,
    right: Option<GroundKey>,
    left_slots: Option<Slots>,
    right_slots: Option<Slots>,
) -> Option<(GroundKey, GroundKey)> {
    let left_key = narrow_input(key, right, left_slots);
    let right_key = narrow_input(key, left, right_slots);
    match (left_key, right_key) {
        (Some(left), Some(right)) => Some((left, right)),
        _ => None,
    }
}

pub(crate) fn activation_from(
    nodes: usize,
    facts: &[Option<GroundKey>],
    pc: usize,
    key: GroundKey,
) -> bool {
    permits_activation(read_mandatory(nodes, facts, pc), key)
}

pub(crate) fn pair_from(
    nodes: usize,
    facts: &[Option<GroundKey>],
    key: GroundKey,
    left: usize,
    right: usize,
    left_slots: Option<Slots>,
    right_slots: Option<Slots>,
) -> Option<(GroundKey, GroundKey)> {
    narrow_pair(
        key,
        read_mandatory(nodes, facts, left),
        read_mandatory(nodes, facts, right),
        left_slots,
        right_slots,
    )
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
    definitions: HashMap<String, usize>,
    locals: HashMap<usize, usize>,
    join_slots: HashMap<usize, usize>,
    span_ports: HashMap<usize, (usize, usize)>,
}

impl Storage for Compiler {
    fn local_size(&self) -> usize {
        self.locals.len()
    }

    fn local_entry(&mut self, key: usize, next: usize) -> usize {
        *self.locals.entry(key).or_insert(next)
    }

    fn new_locals(&mut self) {
        self.locals = HashMap::new();
    }

    fn named_root(&self, relation: &String) -> Option<usize> {
        self.definitions.get(relation).copied()
    }

    fn record_first(&mut self, relation: String, root: usize) {
        self.definitions.entry(relation).or_insert(root);
    }

    fn intern_node(&mut self, node: Node) -> TermId {
        self.arena.intern(node)
    }

    fn intern_name(&mut self, spelling: String) -> usize {
        self.arena.intern_symbol(&spelling)
    }

    fn note_ports(&mut self, root: usize, left: usize, right: usize) {
        self.span_ports.insert(root, (left, right));
    }

    fn note_boundary(&mut self, node: usize, slot: usize) {
        self.join_slots.insert(node, slot);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{SourceSortDef, SourceTerm, Span};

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
