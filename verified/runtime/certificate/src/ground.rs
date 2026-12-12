//! Exact decisions for ground atomic sort guards on the checked source.

use crate::machine::Input;
use crate::source::{Instruction, Window, APPLICATION, SYMBOL};
use rwlog_graph::SortDef;

pub type Declarations = Vec<(usize, SortDef)>;

#[derive(Clone, Copy)]
pub struct Scope<'a> {
    pub input: &'a Input,
    pub sorts: &'a [(usize, SortDef)],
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

fn case_accepts(definition: &SortDef, atom: usize) -> bool {
    let mut index = 0;
    while index < definition.cases.len() {
        let (head, children) = &definition.cases[index];
        if *head == atom && children.is_empty() {
            return true;
        }
        index += 1;
    }
    false
}

fn default_accepts(definition: &SortDef, atom: usize) -> bool {
    let Some((excluded, _)) = &definition.rest else {
        return false;
    };
    !excludes_atom(excluded, atom)
}

fn excludes_atom(excluded: &[(usize, usize)], atom: usize) -> bool {
    let mut index = 0;
    while index < excluded.len() {
        let (head, arity) = excluded[index];
        if head == atom && arity == 0 {
            return true;
        }
        index += 1;
    }
    false
}

fn sort_contains(sorts: &[(usize, SortDef)], name: usize, atom: usize) -> bool {
    let mut index = 0;
    while index < sorts.len() {
        let (label, definition) = &sorts[index];
        if *label == name {
            return case_accepts(definition, atom) || default_accepts(definition, atom);
        }
        index += 1;
    }
    false
}

fn guard(scope: Scope<'_>, handle: usize) -> Option<bool> {
    let Some(&(APPLICATION, head, argument)) = scope.input.terms.get(handle) else {
        return None;
    };
    let Some(name) = symbol(scope.input, head) else {
        return None;
    };
    let Some(atom) = symbol(scope.input, argument) else {
        return None;
    };
    Some(sort_contains(scope.sorts, name, atom))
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
        Some(true) => match (symbol(scope.input, left), symbol(scope.input, right)) {
            (Some(a), Some(b)) => Seed::Pair(a, b),
            _ => Seed::Unsupported,
        },
        Some(false) => Seed::Empty,
        None => Seed::Unsupported,
    }
}
