//! Ground sort states over the checked source term DAG.

use crate::machine::Input;
use crate::source::{Instruction, TermRecord, Window, APPLICATION, SYMBOL};
use rwlog_graph::SortDef;
use rwlog_sorts::{
    sort_mutual_automata::DeclarationColumn,
    sort_wellformed::OwnedCertificate,
    tree_automata::SymbolRow,
    tree_cardinality::{Grade, StateWitness},
};

pub type Declarations = Vec<(usize, SortDef)>;

#[derive(Clone, Copy)]
pub struct Scope<'a> {
    pub input: &'a Input,
    pub automaton: &'a Automaton,
}

pub struct Automaton {
    atoms: Vec<usize>,
    applications: Vec<usize>,
    pub(crate) width: usize,
    names: Vec<Option<usize>>,
    members: Vec<Vec<bool>>,
    states: Vec<Option<usize>>,
    singletons: Vec<bool>,
    guard_prefix: Vec<(usize, usize)>,
}

pub(crate) fn empty(input: &Input) -> Automaton {
    let mut automaton = Automaton {
        atoms: Vec::new(),
        applications: Vec::new(),
        width: 0,
        names: Vec::new(),
        members: Vec::new(),
        states: Vec::new(),
        singletons: Vec::new(),
        guard_prefix: Vec::new(),
    };
    automaton.guard_prefix = guard_prefix(Scope {
        input,
        automaton: &automaton,
    });
    automaton
}

fn term_state(
    automaton: &Automaton,
    states: &[Option<usize>],
    record: TermRecord,
) -> Option<usize> {
    match record {
        (SYMBOL, symbol, 0) => atom_state(automaton, symbol),
        (APPLICATION, left, right) => {
            let Some(&Some(left)) = states.get(left) else {
                return None;
            };
            let Some(&Some(right)) = states.get(right) else {
                return None;
            };
            application_state(automaton, left, right)
        }
        _ => None,
    }
}

pub(crate) fn source_state(automaton: &Automaton, term: usize) -> Option<usize> {
    match automaton.states.get(term) {
        Some(&state) => state,
        None => None,
    }
}

pub(crate) fn atom_state(automaton: &Automaton, symbol: usize) -> Option<usize> {
    match automaton.atoms.get(symbol) {
        Some(&state) => Some(state),
        None => None,
    }
}

pub(crate) fn application_state(automaton: &Automaton, left: usize, right: usize) -> Option<usize> {
    let Some(row) = left.checked_mul(automaton.width) else {
        return None;
    };
    let Some(position) = row.checked_add(right) else {
        return None;
    };
    match automaton.applications.get(position) {
        Some(&state) => Some(state),
        None => None,
    }
}

pub(crate) fn singleton_state(automaton: &Automaton, state: usize) -> bool {
    matches!(automaton.singletons.get(state), Some(&true))
}

fn singleton_states(witnesses: &[StateWitness]) -> Vec<bool> {
    let mut states = Vec::new();
    let mut state = 0;
    while state < witnesses.len() {
        states.push(matches!(witnesses[state].grade, Grade::One));
        state += 1;
    }
    states
}

fn atom_index(symbols: &[SymbolRow], count: usize) -> Vec<usize> {
    let mut atoms = Vec::new();
    let mut index = 0;
    while index < count {
        atoms.push(0);
        index += 1;
    }
    index = 0;
    while index < symbols.len() {
        let row = &symbols[index];
        let symbol = row.symbol as usize;
        if symbol < atoms.len() {
            atoms[symbol] = row.destination;
        }
        index += 1;
    }
    atoms
}

fn declaration_index(declarations: &[(usize, SortDef)], count: usize) -> Vec<Option<usize>> {
    let mut names = Vec::new();
    let mut index = 0;
    while index < count {
        names.push(None);
        index += 1;
    }
    index = 0;
    while index < declarations.len() {
        let (name, _) = &declarations[index];
        if *name < names.len() && names[*name].is_none() {
            names[*name] = Some(index);
        }
        index += 1;
    }
    names
}

fn member_columns(mut columns: Vec<DeclarationColumn>) -> Vec<Vec<bool>> {
    let mut members = Vec::new();
    let mut index = 0;
    while index < columns.len() {
        members.push(std::mem::replace(&mut columns[index].member, Vec::new()));
        index += 1;
    }
    members
}

fn source_states(terms: &[TermRecord], automaton: &Automaton) -> Vec<Option<usize>> {
    let mut states = Vec::new();
    let mut index = 0;
    while index < terms.len() {
        let state = term_state(automaton, &states, terms[index]);
        states.push(state);
        index += 1;
    }
    states
}

pub(crate) fn prepare(
    input: &Input,
    declarations: &[(usize, SortDef)],
    symbol_count: usize,
    certificate: OwnedCertificate,
) -> Automaton {
    let mut automaton = Automaton {
        atoms: atom_index(&certificate.symbols, symbol_count),
        applications: certificate.applications,
        width: certificate.shapes.len(),
        names: declaration_index(declarations, symbol_count),
        members: member_columns(certificate.columns),
        states: Vec::new(),
        singletons: singleton_states(&certificate.witnesses),
        guard_prefix: Vec::new(),
    };
    automaton.states = source_states(&input.terms, &automaton);
    automaton.guard_prefix = guard_prefix(Scope {
        input,
        automaton: &automaton,
    });
    automaton
}

#[derive(Clone, Copy)]
pub enum Seed {
    Unsupported,
    Empty,
    Pair(usize, usize),
}

pub(crate) fn symbol(input: &Input, term: usize) -> Option<usize> {
    match input.terms.get(term) {
        Some(&(tag, id, tail)) if tag == SYMBOL && tail == 0 => Some(id),
        _ => None,
    }
}

pub(crate) fn disequality_arguments(
    input: &Input,
    head: usize,
    right: usize,
) -> Option<(usize, usize)> {
    let Some(name) = input.disequality else {
        return None;
    };
    let Some(&(APPLICATION, operator, left)) = input.terms.get(head) else {
        return None;
    };
    match symbol(input, operator) {
        Some(code) if code == name => Some((left, right)),
        _ => None,
    }
}

fn disequality(input: &Input, head: usize, right: usize) -> Option<bool> {
    let Some((left, right)) = disequality_arguments(input, head, right) else {
        return None;
    };
    // A shared source term has the same value under every substitution.
    if left == right {
        return Some(false);
    }
    let Some(&true) = input.term_ground.get(left) else {
        return None;
    };
    let Some(&true) = input.term_ground.get(right) else {
        return None;
    };
    // Ground source handles are canonical, so inequality needs no tree walk.
    Some(true)
}

fn guard(scope: Scope<'_>, handle: usize) -> Option<bool> {
    let Some(&(APPLICATION, head, argument)) = scope.input.terms.get(handle) else {
        return None;
    };
    match symbol(scope.input, head) {
        Some(name) => member(scope.automaton, name, argument),
        None => disequality(scope.input, head, argument),
    }
}

fn member(automaton: &Automaton, name: usize, argument: usize) -> Option<bool> {
    let Some(column) = sort_column(automaton, name) else {
        return Some(false);
    };
    let Some(state) = source_state(automaton, argument) else {
        return None;
    };
    column_member(automaton, column, state)
}

pub(crate) fn knows_symbol(automaton: &Automaton, name: usize) -> bool {
    name < automaton.names.len()
}

pub(crate) fn sort_column(automaton: &Automaton, name: usize) -> Option<usize> {
    match automaton.names.get(name) {
        Some(&column) => column,
        None => None,
    }
}

pub(crate) fn column_member(automaton: &Automaton, column: usize, state: usize) -> Option<bool> {
    let Some(members) = automaton.members.get(column) else {
        return None;
    };
    match members.get(state) {
        Some(&decision) => Some(decision),
        None => None,
    }
}

pub(crate) fn column_size(automaton: &Automaton, column: usize) -> Option<usize> {
    match automaton.members.get(column) {
        Some(members) => Some(members.len()),
        None => None,
    }
}

/// Decide a guard independent of its argument when every state agrees.
pub(crate) fn uniform_member(
    automaton: &Automaton,
    column: usize,
    fuel: &mut usize,
) -> Option<bool> {
    let Some(members) = automaton.members.get(column) else {
        return None;
    };
    if *fuel == 0 {
        return None;
    }
    *fuel -= 1;
    let Some(&answer) = members.get(0) else {
        return None;
    };
    let mut index = 1;
    let mut uniform = true;
    while index < members.len() && *fuel > 0 && uniform {
        *fuel -= 1;
        uniform = members[index] == answer;
        index += 1;
    }
    if index == members.len() && uniform {
        Some(answer)
    } else {
        None
    }
}

/// Retain one-based positions so zero denotes no such guard in the prefix.
fn guard_prefix(scope: Scope<'_>) -> Vec<(usize, usize)> {
    let mut prefix = Vec::new();
    let mut last_false = 0;
    let mut last_unresolved = 0;
    let mut index = 0;
    while index < scope.input.guards.len() {
        let handle = scope.input.guards[index];
        index += 1;
        match guard(scope, handle) {
            Some(true) => (),
            Some(false) => last_false = index,
            None => last_unresolved = index,
        }
        prefix.push((last_false, last_unresolved));
    }
    prefix
}

pub(crate) fn guards_hold(scope: Scope<'_>, window: Window) -> Option<bool> {
    if window.first > window.end || window.end > scope.input.guards.len() {
        return None;
    }
    if window.first == window.end {
        return Some(true);
    }
    let Some(&(last_false, last_unresolved)) = scope.automaton.guard_prefix.get(window.end - 1)
    else {
        return None;
    };
    if window.first < last_false {
        Some(false)
    } else if window.first < last_unresolved {
        None
    } else {
        Some(true)
    }
}

pub fn seed(scope: Scope<'_>, demand: usize) -> Seed {
    let Some(&Instruction::Span {
        left,
        right,
        guards,
    }) = scope.input.instructions.get(demand)
    else {
        return Seed::Unsupported;
    };
    match guards_hold(scope, guards) {
        Some(true) => match (
            scope.input.term_ground.get(left),
            scope.input.term_ground.get(right),
        ) {
            (Some(&true), Some(&true)) => Seed::Pair(left, right),
            _ => Seed::Unsupported,
        },
        Some(false) => Seed::Empty,
        None => Seed::Unsupported,
    }
}
