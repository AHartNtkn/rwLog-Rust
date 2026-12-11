//! Check a finite tree automaton against one explicit recursive source sort.

use crate::{
    sort_decision::{Case, Declaration},
    tree_automata::{self, Machine, SymbolRow, TableError},
};

#[derive(Clone, Copy)]
pub struct Shape {
    /// A symbol row index, with symbols.len() denoting the other class.
    pub root: usize,
    pub arity: usize,
}

pub struct Candidate<'a> {
    pub symbols: &'a [SymbolRow],
    pub default: usize,
    pub applications: &'a [usize],
    pub accepting: &'a [bool],
    pub shapes: &'a [Shape],
    /// For each state, one prefix-validity bit per case in declaration order.
    pub passed: &'a [bool],
}

pub struct Limits {
    pub states: usize,
    pub cases: usize,
    pub pairs: usize,
    pub arity: usize,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum CheckError {
    UnsupportedSource,
    InvalidTable,
    Capacity,
}

pub(crate) fn symbol_position(symbols: &[SymbolRow], code: u32) -> usize {
    let mut index = 0;
    while index < symbols.len() {
        if symbols[index].symbol == code {
            break;
        }
        index += 1;
    }
    index
}

fn case_matches(case: &Case, code: u32, arity: usize) -> bool {
    case.constructor == code && case.children.len() == arity
}

pub(crate) fn case_position(cases: &[Case], code: u32, arity: usize) -> usize {
    let mut index = 0;
    while index < cases.len() {
        if case_matches(&cases[index], code, arity) {
            break;
        }
        index += 1;
    }
    index
}

pub(crate) fn max_arity(left: usize, right: usize) -> usize {
    if left < right {
        right
    } else {
        left
    }
}

pub(crate) fn arity_bound(cases: &[Case], symbols: &[SymbolRow], limit: usize) -> Option<usize> {
    let mut largest = 0;
    let mut index = 0;
    while index < cases.len() {
        let code = cases[index].constructor;
        let arity = cases[index].children.len();
        if arity >= limit || symbol_position(symbols, code) == symbols.len() {
            return None;
        }
        largest = max_arity(largest, arity);
        index += 1;
    }
    Some(largest)
}

pub(crate) fn bit(passed: &[bool], width: usize, state: usize, case: usize) -> bool {
    passed[state * width + case]
}

pub(crate) fn root_code(symbols: &[SymbolRow], root: usize) -> Option<u32> {
    if root < symbols.len() {
        Some(symbols[root].symbol)
    } else {
        None
    }
}

fn member(
    cases: &[Case],
    symbols: &[SymbolRow],
    shapes: &[Shape],
    passed: &[bool],
    state: usize,
) -> bool {
    let shape = shapes[state];
    let Some(code) = root_code(symbols, shape.root) else {
        return false;
    };
    let selected = case_position(cases, code, shape.arity);
    selected < cases.len() && bit(passed, cases.len(), state, selected)
}

fn check_atom(shapes: &[Shape], passed: &[bool], width: usize, state: usize, root: usize) -> bool {
    if shapes[state].root != root || shapes[state].arity != 0 {
        return false;
    }
    let mut case = 0;
    while case < width {
        if !bit(passed, width, state, case) {
            return false;
        }
        case += 1;
    }
    true
}

pub(crate) fn check_atoms(
    cases: &[Case],
    symbols: &[SymbolRow],
    shapes: &[Shape],
    passed: &[bool],
    default: usize,
) -> bool {
    if !check_atom(shapes, passed, cases.len(), default, symbols.len()) {
        return false;
    }
    let mut index = 0;
    while index < symbols.len() {
        let row = &symbols[index];
        if !check_atom(shapes, passed, cases.len(), row.destination, index) {
            return false;
        }
        index += 1;
    }
    true
}

fn requires(case: &Case, argument: usize, own_sort: u32, right_member: bool) -> bool {
    if argument >= case.children.len() {
        return true;
    }
    match case.children[argument] {
        None => true,
        Some(sort) => sort == own_sort && right_member,
    }
}

fn check_transition(
    cases: &[Case],
    symbols: &[SymbolRow],
    shapes: &[Shape],
    passed: &[bool],
    own_sort: u32,
    overflow: usize,
    left: usize,
    right: usize,
    result: usize,
) -> bool {
    let old = shapes[left];
    let new = shapes[result];
    if new.root != old.root {
        return false;
    }
    let arity = if old.arity < overflow {
        old.arity + 1
    } else {
        overflow
    };
    if new.arity != arity {
        return false;
    }
    let right_member = member(cases, symbols, shapes, passed, right);
    let mut case = 0;
    while case < cases.len() {
        let expected = bit(passed, cases.len(), left, case)
            && requires(&cases[case], old.arity, own_sort, right_member);
        if bit(passed, cases.len(), result, case) != expected {
            return false;
        }
        case += 1;
    }
    true
}

pub(crate) fn check_states(
    cases: &[Case],
    symbols: &[SymbolRow],
    shapes: &[Shape],
    passed: &[bool],
    accepting: &[bool],
    accepts_own_sort: bool,
) -> bool {
    let mut state = 0;
    while state < shapes.len() {
        let expected = accepts_own_sort && member(cases, symbols, shapes, passed, state);
        if accepting[state] != expected {
            return false;
        }
        state += 1;
    }
    true
}

fn check_pairs(
    cases: &[Case],
    symbols: &[SymbolRow],
    shapes: &[Shape],
    passed: &[bool],
    applications: &[usize],
    own_sort: u32,
    overflow: usize,
) -> bool {
    let states = shapes.len();
    let mut pair = 0;
    while pair < applications.len() {
        if !check_transition(
            cases,
            symbols,
            shapes,
            passed,
            own_sort,
            overflow,
            pair / states,
            pair % states,
            applications[pair],
        ) {
            return false;
        }
        pair += 1;
    }
    true
}

/// Check a table supplied with prefix-validity bits for one explicit
/// declaration. The table may contain only its reachable states.
pub fn check<'a>(
    sorts: &[Declaration],
    query: u32,
    candidate: Candidate<'a>,
    limits: Limits,
) -> Result<Machine<'a>, CheckError> {
    if sorts.len() != 1 || sorts[0].default.is_some() {
        return Err(CheckError::UnsupportedSource);
    }
    let declaration = &sorts[0];
    let cases = &*declaration.cases;
    if cases.len() > limits.cases || candidate.applications.len() > limits.pairs {
        return Err(CheckError::Capacity);
    }
    let states = candidate.accepting.len();
    let machine = match tree_automata::validate(
        candidate.symbols,
        candidate.default,
        candidate.applications,
        candidate.accepting,
        limits.cases,
        limits.states,
    ) {
        Ok(machine) => machine,
        Err(TableError::Capacity) => return Err(CheckError::Capacity),
        Err(TableError::Invalid) => return Err(CheckError::InvalidTable),
    };
    let Some(mask_size) = states.checked_mul(cases.len()) else {
        return Err(CheckError::Capacity);
    };
    if candidate.shapes.len() != states || candidate.passed.len() != mask_size {
        return Err(CheckError::InvalidTable);
    }
    let Some(max_arity) = arity_bound(cases, candidate.symbols, limits.arity) else {
        return Err(CheckError::UnsupportedSource);
    };
    let overflow = max_arity + 1;
    if !check_atoms(
        cases,
        candidate.symbols,
        candidate.shapes,
        candidate.passed,
        candidate.default,
    ) {
        return Err(CheckError::InvalidTable);
    }
    if !check_states(
        cases,
        candidate.symbols,
        candidate.shapes,
        candidate.passed,
        candidate.accepting,
        query == declaration.name,
    ) {
        return Err(CheckError::InvalidTable);
    }
    if !check_pairs(
        cases,
        candidate.symbols,
        candidate.shapes,
        candidate.passed,
        candidate.applications,
        declaration.name,
        overflow,
    ) {
        return Err(CheckError::InvalidTable);
    }
    Ok(machine)
}

#[cfg(all(test, feature = "legacy-adapters"))]
mod tests {
    use super::*;
    use crate::{
        store::{Node, Store},
        tree_automata::Emptiness,
    };

    #[test]
    fn checks_only_the_closed_candidate_and_respects_first_case() {
        let mut source = [Declaration {
            name: 7,
            cases: vec![
                Case {
                    constructor: 50,
                    children: vec![Some(99), None, None],
                },
                Case {
                    constructor: 50,
                    children: vec![None, None, None],
                },
            ],
            default: None,
        }];
        let symbols = [SymbolRow {
            symbol: 50,
            destination: 0,
        }];
        let mut shapes = Vec::new();
        let mut passed = Vec::new();
        let mut applications = Vec::new();
        for root in 0..2 {
            for arity in 0..5 {
                shapes.push(Shape { root, arity });
                passed.extend([arity == 0, true]);
                for _ in 0..10 {
                    applications.push(root * 5 + (arity + 1).min(4));
                }
            }
        }
        let accepting = [false; 10];
        let candidate = |limits| {
            check(
                &source,
                7,
                Candidate {
                    symbols: &symbols,
                    default: 5,
                    applications: &applications,
                    accepting: &accepting,
                    shapes: &shapes,
                    passed: &passed,
                },
                limits,
            )
        };
        fn limits(pairs: usize) -> Limits {
            Limits {
                states: 10,
                cases: 2,
                pairs,
                arity: 4,
            }
        }
        assert!(matches!(candidate(limits(99)), Err(CheckError::Capacity)));
        let machine = candidate(limits(100)).unwrap();
        assert_eq!(
            tree_automata::is_empty(machine, 2, 100),
            Emptiness::Exact {
                empty: true,
                reached: 10,
                pairs: 100
            }
        );
        let mut arena = Store::new();
        let root = arena.alloc(Node::Sym(50));
        let child = arena.alloc(Node::Sym(800));
        let one = arena.alloc(Node::App(root, child));
        let two = arena.alloc(Node::App(one, child));
        let three = arena.alloc(Node::App(two, child));
        assert_eq!(
            tree_automata::accepts(machine, &mut arena, three, 7).0,
            Ok(false)
        );

        source[0].cases.swap(0, 1);
        for arity in 0..10 {
            passed.swap(arity * 2, arity * 2 + 1);
        }
        let mut accepting = [false; 10];
        accepting[3] = true;
        let live = check(
            &source,
            7,
            Candidate {
                symbols: &symbols,
                default: 5,
                applications: &applications,
                accepting: &accepting,
                shapes: &shapes,
                passed: &passed,
            },
            limits(100),
        )
        .unwrap();
        assert_eq!(
            tree_automata::accepts(live, &mut arena, three, 7).0,
            Ok(true)
        );
    }
}
