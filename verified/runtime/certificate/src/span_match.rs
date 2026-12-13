//! Ground observation of checked source spans over borrowed term views.

use crate::family_membership::Port;
use crate::ground::{self, Scope};
use crate::machine::Input;
use crate::source::{Instruction, TermRecord, Window};
use crate::source_index;
use rwlog_graph::lowering::{stack_pop, stack_push, Stack};
use rwlog_term::{read, Head, Node, View};

fn spend(fuel: &mut usize) -> bool {
    if *fuel == 0 {
        return false;
    }
    *fuel -= 1;
    true
}

fn port_node(input: &Input, nodes: &[Node], port: Port) -> Option<Node> {
    match port {
        Port::Key(term) => source_index::node_at(&input.terms, term),
        Port::Term(term) => match read(nodes, View { term, offset: 0 }, 0) {
            Ok(Head::Sym(code)) => Some(Node::Sym(code)),
            Ok(Head::App(left, right)) => Some(Node::App(left.term, right.term)),
            _ => None,
        },
    }
}

fn child(parent: Port, term: usize) -> Port {
    match parent {
        Port::Key(_) => Port::Key(term),
        Port::Term(_) => Port::Term(term),
    }
}

fn same_port(left: Port, right: Port) -> bool {
    match (left, right) {
        (Port::Key(a), Port::Key(b)) | (Port::Term(a), Port::Term(b)) => a == b,
        _ => false,
    }
}

struct Binding {
    even: usize,
    odd: usize,
    value: Option<Port>,
}

impl Binding {
    fn empty() -> Self {
        Self {
            even: 0,
            odd: 0,
            value: None,
        }
    }
}

/// Follow the slot's binary digits. A nonzero child index addresses an occupied trie node.
/// Supplying a value introduces a binding only if the slot is unbound.
fn lookup_binding(
    bindings: &mut Vec<Binding>,
    mut slot: usize,
    value: Option<Port>,
    fuel: &mut usize,
) -> Option<Option<Port>> {
    let mut index = 0;
    loop {
        if !spend(fuel) {
            return None;
        }
        if slot == 0 {
            let previous = bindings[index].value;
            if previous.is_none() {
                bindings[index].value = value;
            }
            return Some(previous);
        }
        let odd = slot % 2 == 1;
        let next = if odd {
            bindings[index].odd
        } else {
            bindings[index].even
        };
        if next == 0 {
            if value.is_none() {
                return Some(None);
            }
            let next = bindings.len();
            if odd {
                bindings[index].odd = next;
            } else {
                bindings[index].even = next;
            }
            bindings.push(Binding::empty());
            index = next;
        } else {
            index = next;
        }
        slot /= 2;
    }
}

#[derive(Clone, Copy)]
enum Task {
    Match(usize, Port),
    Equal(Port, Port),
}

enum Comparison {
    Equal,
    Different,
    Children((Port, Port), (Port, Port)),
}

#[derive(Clone, Copy)]
enum PatternArena<'a> {
    Source(&'a [TermRecord]),
    Generated(&'a [Node]),
}

fn pattern_node(arena: PatternArena<'_>, handle: usize) -> Option<Node> {
    match arena {
        PatternArena::Source(terms) => source_index::node_at(terms, handle),
        PatternArena::Generated(terms) => match terms.get(handle) {
            Some(&node) => Some(node),
            None => None,
        },
    }
}

fn compare_heads(left: Port, right: Port, a: Node, b: Node) -> Option<Comparison> {
    match (a, b) {
        (Node::Var(_), _) | (_, Node::Var(_)) => None,
        (Node::Sym(a), Node::Sym(b)) if a == b => Some(Comparison::Equal),
        (Node::App(f, a), Node::App(g, b)) => Some(Comparison::Children(
            (child(left, f), child(right, g)),
            (child(left, a), child(right, b)),
        )),
        _ => Some(Comparison::Different),
    }
}

fn match_ports(
    input: &Input,
    nodes: &[Node],
    patterns: PatternArena<'_>,
    left: (usize, Port),
    right: (usize, Port),
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<bool> {
    let mut stack = Stack {
        slots: Vec::new(),
        used: 0,
    };
    stack_push(&mut stack, Task::Match(right.0, right.1));
    stack_push(&mut stack, Task::Match(left.0, left.1));
    while let Some(task) = stack_pop(&mut stack) {
        if !spend(fuel) {
            return None;
        }
        match task {
            Task::Match(pattern, value) => {
                let Some(pattern) = pattern_node(patterns, pattern) else {
                    return None;
                };
                let Some(actual) = port_node(input, nodes, value) else {
                    return None;
                };
                match (pattern, actual) {
                    (_, Node::Var(_)) => return None,
                    (Node::Var(slot), _) => {
                        let Some(previous) = lookup_binding(bindings, slot, Some(value), fuel)
                        else {
                            return None;
                        };
                        if let Some(previous) = previous {
                            stack_push(&mut stack, Task::Equal(previous, value));
                        }
                    }
                    (Node::Sym(a), Node::Sym(b)) if a == b => (),
                    (Node::App(function, argument), Node::App(a, b)) => {
                        stack_push(&mut stack, Task::Match(argument, child(value, b)));
                        stack_push(&mut stack, Task::Match(function, child(value, a)));
                    }
                    _ => return Some(false),
                }
            }
            Task::Equal(left, right) => {
                if same_port(left, right) {
                    continue;
                }
                let Some(a) = port_node(input, nodes, left) else {
                    return None;
                };
                let Some(b) = port_node(input, nodes, right) else {
                    return None;
                };
                match compare_heads(left, right, a, b) {
                    None => return None,
                    Some(Comparison::Equal) => (),
                    Some(Comparison::Different) => return Some(false),
                    Some(Comparison::Children(functions, arguments)) => {
                        stack_push(&mut stack, Task::Equal(arguments.0, arguments.1));
                        stack_push(&mut stack, Task::Equal(functions.0, functions.1));
                    }
                }
            }
        }
    }
    Some(true)
}

fn bound_head(
    input: &Input,
    nodes: &[Node],
    port: Port,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<(Port, Node)> {
    match port_node(input, nodes, port) {
        Some(Node::Var(slot)) => {
            let Some(Some(bound)) = lookup_binding(bindings, slot, None, fuel) else {
                return None;
            };
            let Some(head) = port_node(input, nodes, bound) else {
                return None;
            };
            Some((bound, head))
        }
        Some(head) => Some((port, head)),
        None => None,
    }
}

fn bound_equal(
    input: &Input,
    nodes: &[Node],
    left: Port,
    right: Port,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<bool> {
    let mut stack = Stack {
        slots: Vec::new(),
        used: 0,
    };
    stack_push(&mut stack, (left, right));
    while let Some((left, right)) = stack_pop(&mut stack) {
        if !spend(fuel) {
            return None;
        }
        if same_port(left, right) {
            continue;
        }
        let Some((left, a)) = bound_head(input, nodes, left, bindings, fuel) else {
            return None;
        };
        let Some((right, b)) = bound_head(input, nodes, right, bindings, fuel) else {
            return None;
        };
        match compare_heads(left, right, a, b) {
            None => return None,
            Some(Comparison::Equal) => (),
            Some(Comparison::Different) => return Some(false),
            Some(Comparison::Children(functions, arguments)) => {
                stack_push(&mut stack, arguments);
                stack_push(&mut stack, functions);
            }
        }
    }
    Some(true)
}

#[derive(Clone, Copy)]
enum StateTask {
    Argument(Port),
    Apply(usize),
}

fn bound_state(
    scope: Scope<'_>,
    nodes: &[Node],
    bindings: &mut Vec<Binding>,
    mut term: Port,
    fuel: &mut usize,
) -> Option<usize> {
    let automaton = scope.automaton;
    let mut stack = Stack {
        slots: Vec::new(),
        used: 0,
    };
    let mut ready = None;
    while spend(fuel) {
        if let Some(state) = ready {
            match stack_pop(&mut stack) {
                None => return Some(state),
                Some(StateTask::Argument(argument)) => {
                    stack_push(&mut stack, StateTask::Apply(state));
                    term = argument;
                    ready = None;
                }
                Some(StateTask::Apply(left)) => {
                    let Some(state) = ground::application_state(automaton, left, state) else {
                        return None;
                    };
                    ready = Some(state);
                }
            }
            continue;
        }
        if let Port::Key(handle) = term {
            if let Some(state) = ground::source_state(automaton, handle) {
                ready = Some(state);
                continue;
            }
        }
        match port_node(scope.input, nodes, term) {
            Some(Node::Sym(symbol)) => {
                let Some(state) = ground::atom_state(automaton, symbol) else {
                    return None;
                };
                ready = Some(state);
            }
            Some(Node::App(function, argument)) => {
                stack_push(&mut stack, StateTask::Argument(child(term, argument)));
                term = child(term, function);
            }
            Some(Node::Var(slot)) => {
                let Some(Some(bound)) = lookup_binding(bindings, slot, None, fuel) else {
                    return None;
                };
                term = bound;
            }
            None => return None,
        }
    }
    None
}

fn bound_guard(
    scope: Scope<'_>,
    nodes: &[Node],
    guard: usize,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<bool> {
    let Some(Node::App(function, argument)) = source_index::node_at(&scope.input.terms, guard)
    else {
        return None;
    };
    let Some(name) = ground::symbol(scope.input, function) else {
        let Some((left, right)) = ground::disequality_arguments(scope.input, function, argument)
        else {
            return None;
        };
        let Some(equal) = bound_equal(
            scope.input,
            nodes,
            Port::Key(left),
            Port::Key(right),
            bindings,
            fuel,
        ) else {
            return None;
        };
        return Some(!equal);
    };
    let Some(column) = ground::sort_column(scope.automaton, name) else {
        return Some(false);
    };
    let Some(state) = bound_state(scope, nodes, bindings, Port::Key(argument), fuel) else {
        return None;
    };
    ground::column_member(scope.automaton, column, state)
}

fn bound_guards(
    scope: Scope<'_>,
    nodes: &[Node],
    window: Window,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<bool> {
    if window.first > window.end || window.end > scope.input.guards.len() {
        return None;
    }
    if let Some(result) = ground::guards_hold(scope, window) {
        return Some(result);
    }
    let mut index = window.first;
    let mut unresolved = false;
    while index < window.end {
        if !spend(fuel) {
            return None;
        }
        match bound_guard(scope, nodes, scope.input.guards[index], bindings, fuel) {
            Some(false) => return Some(false),
            Some(true) => (),
            None => unresolved = true,
        }
        index += 1;
    }
    if unresolved {
        None
    } else {
        Some(true)
    }
}

pub(crate) fn contains(
    scope: Scope<'_>,
    nodes: &[Node],
    instruction: usize,
    left: Port,
    right: Port,
    fuel: &mut usize,
) -> Option<bool> {
    let Some(&Instruction::Span {
        left: lhs,
        right: rhs,
        guards,
    }) = scope.input.instructions.get(instruction)
    else {
        return None;
    };
    let mut bindings = Vec::new();
    bindings.push(Binding::empty());
    match match_ports(
        scope.input,
        nodes,
        PatternArena::Source(&scope.input.terms),
        (lhs, left),
        (rhs, right),
        &mut bindings,
        fuel,
    ) {
        Some(true) => bound_guards(scope, nodes, guards, &mut bindings, fuel),
        other => other,
    }
}

pub(crate) fn contains_generated(
    input: &Input,
    nodes: &[Node],
    arena: &crate::family_spans::SpanArena,
    row: crate::machine::Row,
    left: Port,
    right: Port,
    fuel: &mut usize,
) -> Option<bool> {
    if row.first_guard != row.end_guard {
        return None;
    }
    let mut bindings = Vec::new();
    bindings.push(Binding::empty());
    match_ports(
        input,
        nodes,
        PatternArena::Generated(&arena.nodes),
        (row.left, left),
        (row.right, right),
        &mut bindings,
        fuel,
    )
}
