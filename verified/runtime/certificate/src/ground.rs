//! Ground sort states over the checked source term DAG.

use crate::machine::Input;
use crate::source::{Instruction, TermRecord, Window, APPLICATION, SYMBOL};
use rwlog_graph::SortDef;
use rwlog_sorts::{
    sort_mutual_automata::DeclarationColumn, sort_wellformed::OwnedCertificate,
    tree_automata::SymbolRow,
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
    width: usize,
    names: Vec<Option<usize>>,
    members: Vec<Vec<bool>>,
    states: Vec<Option<usize>>,
}

pub(crate) fn empty() -> Automaton {
    Automaton {
        atoms: Vec::new(),
        applications: Vec::new(),
        width: 0,
        names: Vec::new(),
        members: Vec::new(),
        states: Vec::new(),
    }
}

fn term_state(
    automaton: &Automaton,
    states: &[Option<usize>],
    record: TermRecord,
) -> Option<usize> {
    match record {
        (SYMBOL, symbol, 0) => match automaton.atoms.get(symbol) {
            Some(&state) => Some(state),
            None => None,
        },
        (APPLICATION, left, right) => {
            let Some(&Some(left)) = states.get(left) else {
                return None;
            };
            let Some(&Some(right)) = states.get(right) else {
                return None;
            };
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
        _ => None,
    }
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
    };
    automaton.states = source_states(&input.terms, &automaton);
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

fn guard(scope: Scope<'_>, handle: usize) -> Option<bool> {
    let Some(&(APPLICATION, head, argument)) = scope.input.terms.get(handle) else {
        return None;
    };
    let Some(name) = symbol(scope.input, head) else {
        return None;
    };
    member(scope.automaton, name, argument)
}

fn member(automaton: &Automaton, name: usize, argument: usize) -> Option<bool> {
    let Some(&Some(column)) = automaton.names.get(name) else {
        return Some(false);
    };
    let Some(&Some(state)) = automaton.states.get(argument) else {
        return None;
    };
    let Some(members) = automaton.members.get(column) else {
        return None;
    };
    match members.get(state) {
        Some(&decision) => Some(decision),
        None => None,
    }
}

fn guards_hold(scope: Scope<'_>, window: Window) -> Option<bool> {
    if window.first > window.end || window.end > scope.input.guards.len() {
        return None;
    }
    let mut index = window.first;
    let mut unresolved = false;
    while index < window.end {
        match guard(scope, scope.input.guards[index]) {
            Some(true) => (),
            Some(false) => return Some(false),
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
