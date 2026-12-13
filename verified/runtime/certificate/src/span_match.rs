//! Ground observation of checked source spans over borrowed term views.

use crate::family_membership::Port;
use crate::ground::{self, Automaton, Scope};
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

pub(crate) struct Binding {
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

pub(crate) fn new_memo() -> Vec<Binding> {
    let mut memo = Vec::new();
    memo.push(Binding::empty());
    memo
}

/// Record a node pair in the same sparse integer trie as scoped bindings.
pub(crate) fn memo_pair(
    memo: &mut Vec<Binding>,
    left: usize,
    right: usize,
    width: usize,
) -> Option<bool> {
    let Some(base) = left.checked_mul(width) else {
        return None;
    };
    let Some(key) = base.checked_add(right) else {
        return None;
    };
    let mut fuel = usize::BITS as usize + 1;
    match lookup_binding(memo, key, Some(Port::Term(right)), &mut fuel) {
        Some(previous) => Some(previous.is_some()),
        None => None,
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
    Children((usize, usize), (usize, usize)),
}

#[derive(Clone, Copy)]
pub(crate) enum PatternArena<'a> {
    Source(&'a [TermRecord]),
    Generated(&'a [Node]),
}

pub(crate) fn pattern_node(arena: PatternArena<'_>, handle: usize) -> Option<Node> {
    match arena {
        PatternArena::Source(terms) => source_index::node_at(terms, handle),
        PatternArena::Generated(terms) => match terms.get(handle) {
            Some(&node) => Some(node),
            None => None,
        },
    }
}

fn compare_heads(a: Node, b: Node) -> Option<Comparison> {
    match (a, b) {
        (Node::Var(a), Node::Var(b)) if a == b => Some(Comparison::Equal),
        (Node::Var(_), _) | (_, Node::Var(_)) => None,
        (Node::Sym(a), Node::Sym(b)) if a == b => Some(Comparison::Equal),
        (Node::App(f, a), Node::App(g, b)) => Some(Comparison::Children((f, g), (a, b))),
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
                match compare_heads(a, b) {
                    None => return None,
                    Some(Comparison::Equal) => (),
                    Some(Comparison::Different) => return Some(false),
                    Some(Comparison::Children(functions, arguments)) => {
                        stack_push(
                            &mut stack,
                            Task::Equal(child(left, arguments.0), child(right, arguments.1)),
                        );
                        stack_push(
                            &mut stack,
                            Task::Equal(child(left, functions.0), child(right, functions.1)),
                        );
                    }
                }
            }
        }
    }
    Some(true)
}

#[derive(Clone, Copy)]
enum GuardPort {
    Pattern(usize),
    Bound(Port),
}

impl GuardPort {
    fn child(self, address: usize) -> Self {
        match self {
            Self::Pattern(_) => Self::Pattern(address),
            Self::Bound(port) => Self::Bound(child(port, address)),
        }
    }

    fn same(self, other: Self) -> bool {
        match (self, other) {
            (Self::Pattern(a), Self::Pattern(b)) => a == b,
            (Self::Bound(a), Self::Bound(b)) => same_port(a, b),
            _ => false,
        }
    }
}

fn guard_node(
    input: &Input,
    nodes: &[Node],
    pattern: PatternArena<'_>,
    port: GuardPort,
) -> Option<Node> {
    match port {
        GuardPort::Pattern(id) => pattern_node(pattern, id),
        GuardPort::Bound(port) => port_node(input, nodes, port),
    }
}

fn bound_head(
    input: &Input,
    nodes: &[Node],
    pattern: PatternArena<'_>,
    port: GuardPort,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<(GuardPort, Node)> {
    match guard_node(input, nodes, pattern, port) {
        Some(Node::Var(slot)) => match lookup_binding(bindings, slot, None, fuel) {
            Some(Some(bound)) => {
                let bound = GuardPort::Bound(bound);
                let Some(head) = guard_node(input, nodes, pattern, bound) else {
                    return None;
                };
                Some((bound, head))
            }
            Some(None) => Some((port, Node::Var(slot))),
            None => None,
        },
        Some(head) => Some((port, head)),
        None => None,
    }
}

fn bound_equal(
    input: &Input,
    nodes: &[Node],
    pattern: PatternArena<'_>,
    left: GuardPort,
    right: GuardPort,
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
        if left.same(right) {
            continue;
        }
        let Some((left, a)) = bound_head(input, nodes, pattern, left, bindings, fuel) else {
            return None;
        };
        let Some((right, b)) = bound_head(input, nodes, pattern, right, bindings, fuel) else {
            return None;
        };
        match compare_heads(a, b) {
            None => return None,
            Some(Comparison::Equal) => (),
            Some(Comparison::Different) => return Some(false),
            Some(Comparison::Children(functions, arguments)) => {
                stack_push(
                    &mut stack,
                    (left.child(arguments.0), right.child(arguments.1)),
                );
                stack_push(
                    &mut stack,
                    (left.child(functions.0), right.child(functions.1)),
                );
            }
        }
    }
    Some(true)
}

#[derive(Clone, Copy)]
enum StateTask {
    Argument(GuardPort),
    Apply(usize),
}

fn cached_state(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    port: GuardPort,
) -> Option<usize> {
    let handle = match (port, pattern) {
        (GuardPort::Bound(Port::Key(handle)), _)
        | (GuardPort::Pattern(handle), PatternArena::Source(_)) => handle,
        _ => return None,
    };
    ground::source_state(automaton, handle)
}

struct StateAssignment {
    slots: Vec<Binding>,
    states: Vec<usize>,
}

#[derive(Clone, Copy)]
struct HiddenSorts<'guards, 'assignment> {
    guards: &'guards [usize],
    window: Window,
    assignment: Option<&'assignment StateAssignment>,
}

fn bound_state(
    input: &Input,
    automaton: &Automaton,
    nodes: &[Node],
    pattern: PatternArena<'_>,
    hidden: Option<HiddenSorts<'_, '_>>,
    bindings: &mut Vec<Binding>,
    mut term: GuardPort,
    fuel: &mut usize,
) -> Option<usize> {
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
        if let Some(state) = cached_state(automaton, pattern, term) {
            ready = Some(state);
            continue;
        }
        match guard_node(input, nodes, pattern, term) {
            Some(Node::Sym(symbol)) => {
                let Some(state) = ground::atom_state(automaton, symbol) else {
                    return None;
                };
                ready = Some(state);
            }
            Some(Node::App(function, argument)) => {
                stack_push(&mut stack, StateTask::Argument(term.child(argument)));
                term = term.child(function);
            }
            Some(Node::Var(slot)) => match lookup_binding(bindings, slot, None, fuel) {
                Some(Some(bound)) => term = GuardPort::Bound(bound),
                Some(None) => {
                    let Some(hidden) = hidden else {
                        return None;
                    };
                    let Some(state) = selected_state(automaton, pattern, hidden, slot, fuel) else {
                        return None;
                    };
                    ready = Some(state);
                }
                None => return None,
            },
            None => return None,
        }
    }
    None
}

fn bound_guard(
    input: &Input,
    automaton: &Automaton,
    nodes: &[Node],
    pattern: PatternArena<'_>,
    guard: usize,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<bool> {
    let Some(Node::App(function, argument)) = pattern_node(pattern, guard) else {
        return None;
    };
    match pattern_node(pattern, function) {
        Some(Node::Sym(name)) => {
            if !ground::knows_symbol(automaton, name) {
                return None;
            }
            let Some(column) = ground::sort_column(automaton, name) else {
                return Some(false);
            };
            let Some(state) = bound_state(
                input,
                automaton,
                nodes,
                pattern,
                None,
                bindings,
                GuardPort::Pattern(argument),
                fuel,
            ) else {
                return ground::uniform_member(automaton, column, fuel);
            };
            ground::column_member(automaton, column, state)
        }
        Some(Node::App(operator, left)) => {
            let Some(builtin) = input.disequality else {
                return None;
            };
            let Some(Node::Sym(name)) = pattern_node(pattern, operator) else {
                return None;
            };
            if name != builtin {
                return None;
            }
            let Some(equal) = bound_equal(
                input,
                nodes,
                pattern,
                GuardPort::Pattern(left),
                GuardPort::Pattern(argument),
                bindings,
                fuel,
            ) else {
                return None;
            };
            Some(!equal)
        }
        _ => None,
    }
}

fn bound_guards(
    input: &Input,
    automaton: &Automaton,
    nodes: &[Node],
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<bool> {
    if window.first > window.end || window.end > guards.len() {
        return None;
    }
    let mut index = window.first;
    let mut unresolved = false;
    while index < window.end {
        if !spend(fuel) {
            return None;
        }
        match bound_guard(
            input,
            automaton,
            nodes,
            pattern,
            guards[index],
            bindings,
            fuel,
        ) {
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

pub(crate) fn sort_requirement(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    guard: usize,
) -> Option<(usize, usize)> {
    let Some(Node::App(function, argument)) = pattern_node(pattern, guard) else {
        return None;
    };
    let Some(Node::Sym(name)) = pattern_node(pattern, function) else {
        return None;
    };
    if !ground::knows_symbol(automaton, name) {
        return None;
    }
    match ground::sort_column(automaton, name) {
        Some(column) => Some((argument, column)),
        None => None,
    }
}

fn rejected_state(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    argument: usize,
    state: usize,
    fuel: &mut usize,
) -> Option<bool> {
    let mut index = window.first;
    let mut verdict = Some(false);
    while index < window.end {
        if !spend(fuel) {
            verdict = None;
            break;
        }
        if let Some((guarded, column)) = sort_requirement(automaton, pattern, guards[index]) {
            if guarded == argument
                && matches!(ground::column_member(automaton, column, state), Some(false))
            {
                verdict = Some(true);
                break;
            }
        }
        index += 1;
    }
    verdict
}

fn rejected_argument(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    argument: usize,
    column: usize,
    fuel: &mut usize,
) -> Option<bool> {
    let Some(limit) = ground::column_size(automaton, column) else {
        return None;
    };
    let mut state = 0;
    let mut verdict = Some(true);
    while state < limit {
        if !spend(fuel) {
            verdict = None;
            break;
        }
        match rejected_state(automaton, pattern, guards, window, argument, state, fuel) {
            Some(true) => state += 1,
            other => {
                verdict = other;
                break;
            }
        }
    }
    verdict
}

/// A shared residual term must have one state that satisfies all of its sorts.
fn contradictory_sorts(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    fuel: &mut usize,
) -> Option<()> {
    if window.first > window.end || window.end > guards.len() {
        return None;
    }
    let mut index = window.first;
    let mut contradiction = None;
    while index < window.end {
        if !spend(fuel) {
            break;
        }
        if let Some((argument, column)) = sort_requirement(automaton, pattern, guards[index]) {
            match rejected_argument(automaton, pattern, guards, window, argument, column, fuel) {
                Some(true) => {
                    contradiction = Some(());
                    break;
                }
                Some(false) => (),
                None => break,
            }
        }
        index += 1;
    }
    contradiction
}

fn observe_guards(
    scope: Scope<'_>,
    nodes: &[Node],
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<bool> {
    match bound_guards(
        scope.input,
        scope.automaton,
        nodes,
        pattern,
        guards,
        window,
        bindings,
        fuel,
    ) {
        Some(answer) => Some(answer),
        None => match contradictory_sorts(scope.automaton, pattern, guards, window, fuel) {
            Some(()) => Some(false),
            None => None,
        },
    }
}

fn hidden_requirement(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    guard: usize,
) -> Option<(usize, usize)> {
    let Some((argument, column)) = sort_requirement(automaton, pattern, guard) else {
        return None;
    };
    match pattern_node(pattern, argument) {
        Some(Node::Var(slot)) => Some((slot, column)),
        _ => None,
    }
}

fn supports_hidden_state(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    slot: usize,
    state: usize,
    fuel: &mut usize,
) -> Option<bool> {
    let mut index = window.first;
    while index < window.end {
        if !spend(fuel) {
            return None;
        }
        if let Some((variable, column)) = hidden_requirement(automaton, pattern, guards[index]) {
            if variable == slot {
                match ground::column_member(automaton, column, state) {
                    Some(true) => (),
                    other => return other,
                }
            }
        }
        index += 1;
    }
    Some(true)
}

fn hidden_state_from(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    slot: usize,
    mut state: usize,
    fuel: &mut usize,
) -> Option<usize> {
    while state < automaton.width {
        if !spend(fuel) {
            return None;
        }
        match supports_hidden_state(automaton, pattern, guards, window, slot, state, fuel) {
            Some(true) => return Some(state),
            Some(false) => state += 1,
            None => return None,
        }
    }
    None
}

fn hidden_state(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    slot: usize,
    fuel: &mut usize,
) -> Option<usize> {
    hidden_state_from(automaton, pattern, guards, window, slot, 0, fuel)
}

fn read_binding(cells: &[Binding], mut slot: usize, fuel: &mut usize) -> Option<Option<Port>> {
    let mut index = 0;
    loop {
        if !spend(fuel) {
            return None;
        }
        let Some(cell) = cells.get(index) else {
            return None;
        };
        if slot == 0 {
            return Some(cell.value);
        }
        index = if slot % 2 == 1 { cell.odd } else { cell.even };
        if index == 0 {
            return Some(None);
        }
        slot /= 2;
    }
}

fn selected_state(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    hidden: HiddenSorts<'_, '_>,
    slot: usize,
    fuel: &mut usize,
) -> Option<usize> {
    let Some(assignment) = hidden.assignment else {
        return hidden_state(automaton, pattern, hidden.guards, hidden.window, slot, fuel);
    };
    let Some(Some(Port::Term(index))) = read_binding(&assignment.slots, slot, fuel) else {
        return None;
    };
    match assignment.states.get(index) {
        Some(&state) if state < automaton.width => Some(state),
        _ => None,
    }
}

fn disequality_requirement(
    input: &Input,
    pattern: PatternArena<'_>,
    guard: usize,
) -> Option<(usize, usize)> {
    let Some(builtin) = input.disequality else {
        return None;
    };
    let Some(Node::App(head, right)) = pattern_node(pattern, guard) else {
        return None;
    };
    let Some(Node::App(operator, left)) = pattern_node(pattern, head) else {
        return None;
    };
    match pattern_node(pattern, operator) {
        Some(Node::Sym(code)) if code == builtin => Some((left, right)),
        _ => None,
    }
}

fn witness_guard(
    scope: Scope<'_>,
    nodes: &[Node],
    pattern: PatternArena<'_>,
    guard: usize,
    hidden: HiddenSorts<'_, '_>,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<()> {
    if let Some((argument, column)) = sort_requirement(scope.automaton, pattern, guard) {
        let Some(state) = bound_state(
            scope.input,
            scope.automaton,
            nodes,
            pattern,
            Some(hidden),
            bindings,
            GuardPort::Pattern(argument),
            fuel,
        ) else {
            return None;
        };
        return match ground::column_member(scope.automaton, column, state) {
            Some(true) => Some(()),
            _ => None,
        };
    }
    let Some((left, right)) = disequality_requirement(scope.input, pattern, guard) else {
        return None;
    };
    let Some(left) = bound_state(
        scope.input,
        scope.automaton,
        nodes,
        pattern,
        Some(hidden),
        bindings,
        GuardPort::Pattern(left),
        fuel,
    ) else {
        return None;
    };
    let Some(right) = bound_state(
        scope.input,
        scope.automaton,
        nodes,
        pattern,
        Some(hidden),
        bindings,
        GuardPort::Pattern(right),
        fuel,
    ) else {
        return None;
    };
    if left != right {
        Some(())
    } else {
        None
    }
}

fn existential_guards(
    scope: Scope<'_>,
    nodes: &[Node],
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    assignment: Option<&StateAssignment>,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<()> {
    if window.first > window.end || window.end > guards.len() {
        return None;
    }
    let mut index = window.first;
    loop {
        if index == window.end {
            break Some(());
        }
        if !spend(fuel) {
            break None;
        }
        let guard = guards[index];
        match bound_guard(
            scope.input,
            scope.automaton,
            nodes,
            pattern,
            guard,
            bindings,
            fuel,
        ) {
            Some(true) => (),
            Some(false) => break None,
            None => {
                let hidden = HiddenSorts {
                    guards,
                    window,
                    assignment,
                };
                if witness_guard(scope, nodes, pattern, guard, hidden, bindings, fuel).is_none() {
                    break None;
                }
            }
        }
        index += 1;
    }
}

fn collect_hidden_slots(
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    bindings: &[Binding],
    fuel: &mut usize,
) -> Option<(Vec<Binding>, Vec<usize>)> {
    if window.first > window.end || window.end > guards.len() {
        return None;
    }
    let mut indices = new_memo();
    let mut seen = new_memo();
    let mut slots = Vec::new();
    let mut stack = Stack {
        slots: Vec::new(),
        used: 0,
    };
    let mut guard = window.first;
    let complete = loop {
        if !spend(fuel) {
            break false;
        }
        let Some(term) = stack_pop(&mut stack) else {
            if guard == window.end {
                break true;
            }
            stack_push(&mut stack, guards[guard]);
            guard += 1;
            continue;
        };
        let Some(previous) = lookup_binding(&mut seen, term, Some(Port::Term(0)), fuel) else {
            break false;
        };
        if previous.is_some() {
            continue;
        }
        match pattern_node(pattern, term) {
            Some(Node::Var(slot)) => {
                let Some(bound) = read_binding(bindings, slot, fuel) else {
                    break false;
                };
                if bound.is_none() {
                    let Some(previous) =
                        lookup_binding(&mut indices, slot, Some(Port::Term(slots.len())), fuel)
                    else {
                        break false;
                    };
                    if previous.is_none() {
                        slots.push(slot);
                    }
                }
            }
            Some(Node::App(function, argument)) => {
                stack_push(&mut stack, argument);
                stack_push(&mut stack, function);
            }
            Some(Node::Sym(_)) => (),
            None => break false,
        }
    };
    if complete {
        Some((indices, slots))
    } else {
        None
    }
}

fn initial_states(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    slots: &[usize],
    fuel: &mut usize,
) -> Option<Vec<usize>> {
    let mut states = Vec::new();
    let complete = loop {
        if states.len() == slots.len() {
            break true;
        }
        if !spend(fuel) {
            break false;
        }
        let Some(state) = hidden_state(
            automaton,
            pattern,
            guards,
            window,
            slots[states.len()],
            fuel,
        ) else {
            break false;
        };
        states.push(state);
    };
    if complete {
        Some(states)
    } else {
        None
    }
}

fn advance_states(
    automaton: &Automaton,
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    slots: &[usize],
    states: &mut Vec<usize>,
    fuel: &mut usize,
) -> bool {
    let mut left = states.len();
    loop {
        if left == 0 {
            break false;
        }
        if !spend(fuel) {
            break false;
        }
        left -= 1;
        let Some(&slot) = slots.get(left) else {
            break false;
        };
        let Some(start) = states[left].checked_add(1) else {
            break false;
        };
        if let Some(next) = hidden_state_from(automaton, pattern, guards, window, slot, start, fuel)
        {
            states[left] = next;
            break true;
        }
        let Some(first) = hidden_state(automaton, pattern, guards, window, slot, fuel) else {
            break false;
        };
        states[left] = first;
    }
}

fn alternative_guards(
    scope: Scope<'_>,
    nodes: &[Node],
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<()> {
    let Some((indices, slots)) = collect_hidden_slots(pattern, guards, window, bindings, fuel)
    else {
        return None;
    };
    let Some(states) = initial_states(scope.automaton, pattern, guards, window, &slots, fuel)
    else {
        return None;
    };
    let mut assignment = StateAssignment {
        slots: indices,
        states,
    };
    loop {
        if !spend(fuel) {
            break None;
        }
        if existential_guards(
            scope,
            nodes,
            pattern,
            guards,
            window,
            Some(&assignment),
            bindings,
            fuel,
        )
        .is_some()
        {
            break Some(());
        }
        if !advance_states(
            scope.automaton,
            pattern,
            guards,
            window,
            &slots,
            &mut assignment.states,
            fuel,
        ) {
            break None;
        }
    }
}

fn membership_guards(
    scope: Scope<'_>,
    nodes: &[Node],
    pattern: PatternArena<'_>,
    guards: &[usize],
    window: Window,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<bool> {
    match observe_guards(scope, nodes, pattern, guards, window, bindings, fuel) {
        Some(answer) => Some(answer),
        None => {
            match existential_guards(scope, nodes, pattern, guards, window, None, bindings, fuel) {
                Some(()) => Some(true),
                None => {
                    match alternative_guards(scope, nodes, pattern, guards, window, bindings, fuel)
                    {
                        Some(()) => Some(true),
                        None => None,
                    }
                }
            }
        }
    }
}

fn source_guards(
    scope: Scope<'_>,
    nodes: &[Node],
    window: Window,
    bindings: &mut Vec<Binding>,
    fuel: &mut usize,
) -> Option<bool> {
    match ground::guards_hold(scope, window) {
        Some(result) => Some(result),
        None => membership_guards(
            scope,
            nodes,
            PatternArena::Source(&scope.input.terms),
            &scope.input.guards,
            window,
            bindings,
            fuel,
        ),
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
    let pattern = PatternArena::Source(&scope.input.terms);
    match match_ports(
        scope.input,
        nodes,
        pattern,
        (lhs, left),
        (rhs, right),
        &mut bindings,
        fuel,
    ) {
        Some(true) => source_guards(scope, nodes, guards, &mut bindings, fuel),
        other => other,
    }
}

pub(crate) fn contains_generated(
    scope: Scope<'_>,
    nodes: &[Node],
    patterns: &[Node],
    guards: &[usize],
    row: crate::machine::Row,
    left: Port,
    right: Port,
    fuel: &mut usize,
) -> Option<bool> {
    let mut bindings = Vec::new();
    bindings.push(Binding::empty());
    let pattern = PatternArena::Generated(patterns);
    match match_ports(
        scope.input,
        nodes,
        pattern,
        (row.left, left),
        (row.right, right),
        &mut bindings,
        fuel,
    ) {
        Some(true) => membership_guards(
            scope,
            nodes,
            pattern,
            guards,
            Window {
                first: row.first_guard,
                end: row.end_guard,
            },
            &mut bindings,
            fuel,
        ),
        other => other,
    }
}
