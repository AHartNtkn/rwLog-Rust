//! Check a closed tree automaton for ordered recursive sorts with defaults.

use crate::{
    sort_automata::{self, CheckError, Shape},
    sort_decision::{Declaration, DefaultCase},
    sort_mutual_automata::{self, Candidate, DeclarationColumn},
    tree_automata::{self, Machine, SymbolRow, TableError},
};

pub struct DefaultColumn {
    /// For each state, every argument belongs to the common child sort.
    pub uniform: Vec<bool>,
}

pub struct Limits {
    pub states: usize,
    pub symbols: usize,
    pub declarations: usize,
    pub cases: usize,
    pub exclusions: usize,
    pub pairs: usize,
    /// Upper exclusive bound on a case or exclusion arity.
    pub arity: usize,
}

fn exclusion_bound(keys: &[(u32, usize)], symbols: &[SymbolRow], limit: usize) -> Option<usize> {
    let mut largest = 0;
    let mut index = 0;
    while index < keys.len() {
        let (code, arity) = keys[index];
        if arity >= limit || sort_automata::symbol_position(symbols, code) == symbols.len() {
            return None;
        }
        largest = sort_automata::max_arity(largest, arity);
        index += 1;
    }
    Some(largest)
}

fn allowed(keys: &[(u32, usize)], root: Option<u32>, arity: usize) -> bool {
    let Some(code) = root else {
        return true;
    };
    let mut index = 0;
    while index < keys.len() {
        let (key, key_arity) = keys[index];
        if key == code && key_arity == arity {
            return false;
        }
        index += 1;
    }
    true
}

fn case_bit(
    declaration: &Declaration,
    symbols: &[SymbolRow],
    passed: &[bool],
    shape: Shape,
    state: usize,
) -> Option<bool> {
    let Some(code) = sort_automata::root_code(symbols, shape.root) else {
        return None;
    };
    let cases = &*declaration.cases;
    let selected = sort_automata::case_position(cases, code, shape.arity);
    if selected < cases.len() {
        Some(sort_automata::bit(passed, cases.len(), state, selected))
    } else {
        None
    }
}

fn allowed_default(
    default: &DefaultCase,
    symbols: &[SymbolRow],
    shape: Shape,
    uniform: bool,
) -> bool {
    let root = sort_automata::root_code(symbols, shape.root);
    allowed(&*default.excluded, root, shape.arity) && (default.child_sort.is_none() || uniform)
}

fn read_member(
    declaration: &Declaration,
    symbols: &[SymbolRow],
    passed: &[bool],
    uniform: &[bool],
    shape: Shape,
    state: usize,
) -> bool {
    match case_bit(declaration, symbols, passed, shape, state) {
        Some(value) => value,
        None => match &declaration.default {
            None => false,
            Some(default) => allowed_default(default, symbols, shape, uniform[state]),
        },
    }
}

fn check_members(
    declaration: &Declaration,
    symbols: &[SymbolRow],
    shapes: &[Shape],
    passed: &[bool],
    uniform: &[bool],
    member: &[bool],
) -> bool {
    let mut state = 0;
    while state < shapes.len() {
        let shape = shapes[state];
        let expected = read_member(declaration, symbols, passed, uniform, shape, state);
        if member[state] != expected {
            return false;
        }
        state += 1;
    }
    true
}

fn check_uniform_atoms(symbols: &[SymbolRow], default: usize, uniform: &[bool]) -> bool {
    if !uniform[default] {
        return false;
    }
    let mut index = 0;
    while index < symbols.len() {
        if !uniform[symbols[index].destination] {
            return false;
        }
        index += 1;
    }
    true
}

fn check_exclusions(
    declaration: &Declaration,
    symbols: &[SymbolRow],
    key_work: usize,
    arity_limit: usize,
) -> Result<(usize, usize), CheckError> {
    let Some(default_case) = &declaration.default else {
        return Ok((key_work, 0));
    };
    let keys = &*default_case.excluded;
    if keys.len() > key_work {
        return Err(CheckError::Capacity);
    }
    let Some(largest) = exclusion_bound(keys, symbols, arity_limit) else {
        return Err(CheckError::UnsupportedSource);
    };
    Ok((key_work - keys.len(), largest))
}

fn check_columns(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    common: &[DefaultColumn],
    symbols: &[SymbolRow],
    shapes: &[Shape],
    default: usize,
    mut case_work: usize,
    mut key_work: usize,
    arity_limit: usize,
) -> Result<usize, CheckError> {
    let mut max_arity = 0;
    let mut index = 0;
    while index < sorts.len() {
        let declaration = &sorts[index];
        let cases = &*declaration.cases;
        if cases.len() > case_work {
            return Err(CheckError::Capacity);
        }
        case_work -= cases.len();
        let Some(largest) = sort_automata::arity_bound(cases, symbols, arity_limit) else {
            return Err(CheckError::UnsupportedSource);
        };
        max_arity = sort_automata::max_arity(max_arity, largest);
        let (remaining_keys, largest_key) =
            check_exclusions(declaration, symbols, key_work, arity_limit)?;
        key_work = remaining_keys;
        max_arity = sort_automata::max_arity(max_arity, largest_key);
        let column = &columns[index];
        let uniform = &*common[index].uniform;
        let Some(width) = shapes.len().checked_mul(cases.len()) else {
            return Err(CheckError::Capacity);
        };
        if column.passed.len() != width
            || column.member.len() != shapes.len()
            || uniform.len() != shapes.len()
        {
            return Err(CheckError::InvalidTable);
        }
        if !sort_automata::check_atoms(cases, symbols, shapes, &*column.passed, default) {
            return Err(CheckError::InvalidTable);
        }
        if !check_uniform_atoms(symbols, default, uniform) {
            return Err(CheckError::InvalidTable);
        }
        if !check_members(
            declaration,
            symbols,
            shapes,
            &*column.passed,
            uniform,
            &*column.member,
        ) {
            return Err(CheckError::InvalidTable);
        }
        index += 1;
    }
    Ok(max_arity)
}

fn default_requirement(declaration: &Declaration) -> Option<u32> {
    match &declaration.default {
        Some(default_case) => default_case.child_sort,
        None => None,
    }
}

pub(crate) fn satisfies(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    demand: Option<u32>,
    state: usize,
) -> bool {
    match demand {
        None => true,
        Some(child) => match sort_mutual_automata::member_column(sorts, columns, child) {
            None => false,
            Some(member) => member[state],
        },
    }
}

fn check_uniform_columns(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    common: &[DefaultColumn],
    left: usize,
    right: usize,
    result: usize,
) -> bool {
    let mut index = 0;
    while index < sorts.len() {
        let uniform = &*common[index].uniform;
        let demand = default_requirement(&sorts[index]);
        let expected = uniform[left] && satisfies(sorts, columns, demand, right);
        if uniform[result] != expected {
            return false;
        }
        index += 1;
    }
    true
}

fn check_uniform_pairs(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    common: &[DefaultColumn],
    applications: &[usize],
    states: usize,
) -> bool {
    let mut pair = 0;
    while pair < applications.len() {
        if !check_uniform_columns(
            sorts,
            columns,
            common,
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

/// Check a closed candidate against the source table. Explicit cases are
/// tested before any default, even when the selected case's flag is false.
pub fn check<'a>(
    sorts: &[Declaration],
    query: u32,
    candidate: Candidate<'a>,
    common: &[DefaultColumn],
    limits: Limits,
) -> Result<Machine<'a>, CheckError> {
    if sorts.is_empty() {
        return Err(CheckError::UnsupportedSource);
    }
    if sorts.len() > limits.declarations || candidate.applications.len() > limits.pairs {
        return Err(CheckError::Capacity);
    }
    if candidate.columns.len() != sorts.len()
        || common.len() != sorts.len()
        || candidate.shapes.len() != candidate.accepting.len()
    {
        return Err(CheckError::InvalidTable);
    }
    let machine = match tree_automata::validate(
        candidate.symbols,
        candidate.default,
        candidate.applications,
        candidate.accepting,
        limits.symbols,
        limits.states,
    ) {
        Ok(machine) => machine,
        Err(TableError::Capacity) => return Err(CheckError::Capacity),
        Err(TableError::Invalid) => return Err(CheckError::InvalidTable),
    };
    let largest = check_columns(
        sorts,
        candidate.columns,
        common,
        candidate.symbols,
        candidate.shapes,
        candidate.default,
        limits.cases,
        limits.exclusions,
        limits.arity,
    )?;
    let selected = sort_mutual_automata::member_column(sorts, candidate.columns, query);
    if !sort_mutual_automata::check_query(candidate.accepting, selected) {
        return Err(CheckError::InvalidTable);
    }
    if !sort_mutual_automata::check_pairs(
        sorts,
        candidate.columns,
        candidate.shapes,
        candidate.applications,
        largest + 1,
    ) || !check_uniform_pairs(
        sorts,
        candidate.columns,
        common,
        candidate.applications,
        candidate.shapes.len(),
    ) {
        return Err(CheckError::InvalidTable);
    }
    Ok(machine)
}

/// Validate the ordered source declarations before discovering their shared
/// productive-state frontier. The checked transition table is also retained.
pub fn discover<'a>(
    sorts: &[Declaration],
    query: u32,
    candidate: Candidate<'a>,
    common: &[DefaultColumn],
    limits: Limits,
    seed_limit: usize,
    pair_limit: usize,
) -> Result<(Machine<'a>, tree_automata::Reachability), CheckError> {
    let machine = check(sorts, query, candidate, common, limits)?;
    let frontier = tree_automata::reachable_states(machine, seed_limit, pair_limit);
    Ok((machine, frontier))
}

#[cfg(all(test, feature = "legacy-adapters"))]
mod tests {
    use super::*;
    use crate::{
        sort_decision::Case,
        store::{Node, Store},
    };

    #[derive(Clone, Copy, PartialEq, Eq)]
    struct ExampleState {
        root: usize,
        arity: usize,
        explicit: bool,
        all_a: bool,
        all_b: bool,
    }

    impl ExampleState {
        fn a(self) -> bool {
            if (self.root, self.arity) == (0, 1) {
                self.explicit
            } else {
                (self.root, self.arity) != (1, 1) && self.all_b
            }
        }

        fn b(self) -> bool {
            (self.root, self.arity) != (2, 0) && self.all_a
        }

        fn apply(self, right: Self) -> Self {
            Self {
                root: self.root,
                arity: (self.arity + 1).min(2),
                explicit: false,
                all_a: self.all_a && right.a(),
                all_b: self.all_b && right.b(),
            }
        }
    }

    #[test]
    fn checks_recursive_defaults_exclusions_and_explicit_priority() {
        let a = 7;
        let b = 8;
        let gate = 10;
        let blocked = 11;
        let bad_atom = 12;
        let source = [
            Declaration {
                name: a,
                cases: vec![Case {
                    constructor: gate,
                    children: vec![Some(999)],
                }],
                default: Some(DefaultCase {
                    excluded: vec![(blocked, 1)],
                    child_sort: Some(b),
                }),
            },
            Declaration {
                name: b,
                cases: vec![],
                default: Some(DefaultCase {
                    excluded: vec![(bad_atom, 0)],
                    child_sort: Some(a),
                }),
            },
        ];

        let mut states: Vec<_> = (0..4)
            .map(|root| ExampleState {
                root,
                arity: 0,
                explicit: true,
                all_a: true,
                all_b: true,
            })
            .collect();
        loop {
            let count = states.len();
            for left in 0..count {
                for right in 0..count {
                    let next = states[left].apply(states[right]);
                    if !states.contains(&next) {
                        states.push(next);
                    }
                }
            }
            if states.len() == count {
                break;
            }
        }
        let mut applications = Vec::new();
        for left in &states {
            for right in &states {
                let result = left.apply(*right);
                applications.push(states.iter().position(|entry| *entry == result).unwrap());
            }
        }

        let symbols = [
            SymbolRow {
                symbol: gate,
                destination: 0,
            },
            SymbolRow {
                symbol: blocked,
                destination: 1,
            },
            SymbolRow {
                symbol: bad_atom,
                destination: 2,
            },
        ];
        let shapes: Vec<_> = states
            .iter()
            .map(|state| Shape {
                root: state.root,
                arity: state.arity,
            })
            .collect();
        let a_members: Vec<_> = states.iter().map(|state| state.a()).collect();
        let b_members: Vec<_> = states.iter().map(|state| state.b()).collect();
        let columns = [
            DeclarationColumn {
                passed: states.iter().map(|state| state.explicit).collect(),
                member: a_members.clone(),
            },
            DeclarationColumn {
                passed: vec![],
                member: b_members.clone(),
            },
        ];
        let common = [
            DefaultColumn {
                uniform: states.iter().map(|state| state.all_b).collect(),
            },
            DefaultColumn {
                uniform: states.iter().map(|state| state.all_a).collect(),
            },
        ];
        let candidate = |accepting| Candidate {
            symbols: &symbols,
            default: 3,
            applications: &applications,
            accepting,
            shapes: &shapes,
            columns: &columns,
        };
        let limits = |exclusions| Limits {
            states: states.len(),
            symbols: 3,
            declarations: 2,
            cases: 1,
            exclusions,
            pairs: applications.len(),
            arity: 2,
        };

        assert!(matches!(
            check(&source, a, candidate(&a_members), &common, limits(1)),
            Err(CheckError::Capacity)
        ));
        assert!(matches!(
            discover(
                &source,
                a,
                candidate(&a_members),
                &common,
                limits(1),
                4,
                applications.len()
            ),
            Err(CheckError::Capacity)
        ));
        let (a_machine, frontier) = discover(
            &source,
            a,
            candidate(&a_members),
            &common,
            limits(2),
            4,
            applications.len(),
        )
        .unwrap();
        match frontier {
            tree_automata::Reachability::Exact {
                states: reached,
                pairs,
            } => {
                assert_eq!(reached.len(), states.len());
                assert_eq!(pairs, applications.len());
            }
            _ => panic!("the reachable regular-sort table fits its exact cap"),
        }
        let b_machine = check(&source, b, candidate(&b_members), &common, limits(2)).unwrap();
        let mut arena = Store::new();
        let open = arena.alloc(Node::Sym(777));
        let gate_term = arena.alloc(Node::Sym(gate));
        let block_term = arena.alloc(Node::Sym(blocked));
        let bad_term = arena.alloc(Node::Sym(bad_atom));
        let rejected = arena.alloc(Node::App(open, bad_term));
        let nested = arena.alloc(Node::App(open, rejected));
        let explicit = arena.alloc(Node::App(gate_term, open));
        let excluded = arena.alloc(Node::App(block_term, open));
        let larger = arena.alloc(Node::App(excluded, open));

        assert_eq!(
            tree_automata::accepts(a_machine, &mut arena, open, 16).0,
            Ok(true)
        );
        assert_eq!(
            tree_automata::accepts(b_machine, &mut arena, bad_term, 16).0,
            Ok(false)
        );
        assert_eq!(
            tree_automata::accepts(a_machine, &mut arena, rejected, 16).0,
            Ok(false)
        );
        assert_eq!(
            tree_automata::accepts(b_machine, &mut arena, rejected, 16).0,
            Ok(true)
        );
        assert_eq!(
            tree_automata::accepts(a_machine, &mut arena, nested, 16).0,
            Ok(true)
        );
        assert_eq!(
            tree_automata::accepts(a_machine, &mut arena, explicit, 16).0,
            Ok(false)
        );
        assert_eq!(
            tree_automata::accepts(a_machine, &mut arena, excluded, 16).0,
            Ok(false)
        );
        assert_eq!(
            tree_automata::accepts(a_machine, &mut arena, larger, 16).0,
            Ok(true)
        );
    }
}
