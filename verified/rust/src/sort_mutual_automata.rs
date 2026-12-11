//! Check a closed tree automaton against ordered explicit sort declarations.

use crate::{
    sort_automata::{self, CheckError, Shape},
    sort_decision::{Case, Declaration},
    tree_automata::{self, Machine, SymbolRow, TableError},
};

pub struct DeclarationColumn {
    /// One prefix bit per declared case, in state-major order.
    pub passed: Vec<bool>,
    /// Whether the first matching case accepts each state.
    pub member: Vec<bool>,
}

#[derive(Clone, Copy)]
pub struct Candidate<'a> {
    pub symbols: &'a [SymbolRow],
    pub default: usize,
    pub applications: &'a [usize],
    pub accepting: &'a [bool],
    pub shapes: &'a [Shape],
    /// Aligned with the source declaration order, including shadowed names.
    pub columns: &'a [DeclarationColumn],
}

pub struct Limits {
    pub states: usize,
    pub symbols: usize,
    pub declarations: usize,
    pub cases: usize,
    pub pairs: usize,
    /// Upper exclusive bound on a constructor arity.
    pub arity: usize,
}

fn name_position(sorts: &[Declaration], name: u32) -> usize {
    let mut index = 0;
    while index < sorts.len() {
        if sorts[index].name == name {
            break;
        }
        index += 1;
    }
    index
}

pub(crate) fn member_column<'a>(
    sorts: &[Declaration],
    columns: &'a [DeclarationColumn],
    name: u32,
) -> Option<&'a [bool]> {
    let position = name_position(sorts, name);
    if position == sorts.len() {
        None
    } else {
        Some(&*columns[position].member)
    }
}

fn check_columns(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    symbols: &[SymbolRow],
    shapes: &[Shape],
    default: usize,
    mut work: usize,
    arity_limit: usize,
) -> Result<usize, CheckError> {
    let mut max_arity = 0;
    let mut index = 0;
    while index < sorts.len() {
        let declaration = &sorts[index];
        if declaration.default.is_some() {
            return Err(CheckError::UnsupportedSource);
        }
        let cases = &*declaration.cases;
        let column = &columns[index];
        if cases.len() > work {
            return Err(CheckError::Capacity);
        }
        work -= cases.len();
        let Some(width) = shapes.len().checked_mul(cases.len()) else {
            return Err(CheckError::Capacity);
        };
        if column.passed.len() != width || column.member.len() != shapes.len() {
            return Err(CheckError::InvalidTable);
        }
        let Some(largest) = sort_automata::arity_bound(cases, symbols, arity_limit) else {
            return Err(CheckError::UnsupportedSource);
        };
        max_arity = sort_automata::max_arity(max_arity, largest);
        if !sort_automata::check_atoms(cases, symbols, shapes, &*column.passed, default) {
            return Err(CheckError::InvalidTable);
        }
        if !sort_automata::check_states(
            cases,
            symbols,
            shapes,
            &*column.passed,
            &*column.member,
            true,
        ) {
            return Err(CheckError::InvalidTable);
        }
        index += 1;
    }
    Ok(max_arity)
}

fn requires(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    case: &Case,
    argument: usize,
    state: usize,
) -> bool {
    if argument >= case.children.len() {
        return true;
    }
    let Some(name) = case.children[argument] else {
        return true;
    };
    match member_column(sorts, columns, name) {
        None => false,
        Some(member) => member[state],
    }
}

fn check_bits(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    cases: &[Case],
    passed: &[bool],
    argument: usize,
    left: usize,
    right: usize,
    result: usize,
) -> bool {
    let old = left * cases.len();
    let new = result * cases.len();
    let mut case = 0;
    while case < cases.len() {
        let expected =
            passed[old + case] && requires(sorts, columns, &cases[case], argument, right);
        if passed[new + case] != expected {
            return false;
        }
        case += 1;
    }
    true
}

fn check_transition(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    shapes: &[Shape],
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
    let mut index = 0;
    while index < sorts.len() {
        let cases = &*sorts[index].cases;
        let passed = &*columns[index].passed;
        if !check_bits(
            sorts, columns, cases, passed, old.arity, left, right, result,
        ) {
            return false;
        }
        index += 1;
    }
    true
}

pub(crate) fn check_pairs(
    sorts: &[Declaration],
    columns: &[DeclarationColumn],
    shapes: &[Shape],
    applications: &[usize],
    overflow: usize,
) -> bool {
    let states = shapes.len();
    let mut pair = 0;
    while pair < applications.len() {
        if !check_transition(
            sorts,
            columns,
            shapes,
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

pub(crate) fn check_query(accepting: &[bool], selected: Option<&[bool]>) -> bool {
    let mut state = 0;
    while state < accepting.len() {
        let expected = match selected {
            Some(member) => member[state],
            None => false,
        };
        if accepting[state] != expected {
            return false;
        }
        state += 1;
    }
    true
}

/// Check all transitions of a candidate containing only the closed subset
/// of states needed by its atom transitions.
pub fn check<'a>(
    sorts: &[Declaration],
    query: u32,
    candidate: Candidate<'a>,
    limits: Limits,
) -> Result<Machine<'a>, CheckError> {
    if sorts.is_empty() {
        return Err(CheckError::UnsupportedSource);
    }
    if sorts.len() > limits.declarations || candidate.applications.len() > limits.pairs {
        return Err(CheckError::Capacity);
    }
    if candidate.columns.len() != sorts.len() || candidate.shapes.len() != candidate.accepting.len()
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
        candidate.symbols,
        candidate.shapes,
        candidate.default,
        limits.cases,
        limits.arity,
    )?;
    let selected = member_column(sorts, candidate.columns, query);
    if !check_query(candidate.accepting, selected) {
        return Err(CheckError::InvalidTable);
    }
    if !check_pairs(
        sorts,
        candidate.columns,
        candidate.shapes,
        candidate.applications,
        largest + 1,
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

    #[derive(Clone, Copy, PartialEq, Eq)]
    struct ExampleState {
        root: usize,
        arity: usize,
        even_case: bool,
        odd_case: bool,
    }

    impl ExampleState {
        fn even(self) -> bool {
            (self.root, self.arity) == (0, 0)
                || ((self.root, self.arity) == (1, 1) && self.even_case)
        }

        fn odd(self) -> bool {
            (self.root, self.arity) == (1, 1) && self.odd_case
        }

        fn apply(self, right: Self) -> Self {
            if self.arity == 0 {
                Self {
                    root: self.root,
                    arity: 1,
                    even_case: right.odd(),
                    odd_case: right.even(),
                }
            } else {
                Self { arity: 2, ..self }
            }
        }
    }

    #[test]
    fn checks_mutual_recursion_and_first_declaration() {
        let even = 7;
        let odd = 8;
        let zero = 10;
        let successor = 11;
        let mut source = [
            Declaration {
                name: even,
                cases: vec![
                    Case {
                        constructor: zero,
                        children: vec![],
                    },
                    Case {
                        constructor: successor,
                        children: vec![Some(odd)],
                    },
                ],
                default: None,
            },
            Declaration {
                name: odd,
                cases: vec![Case {
                    constructor: successor,
                    children: vec![Some(even)],
                }],
                default: None,
            },
            Declaration {
                name: even,
                cases: vec![Case {
                    constructor: successor,
                    children: vec![None],
                }],
                default: None,
            },
        ];

        let mut states: Vec<_> = (0..3)
            .map(|root| ExampleState {
                root,
                arity: 0,
                even_case: true,
                odd_case: true,
            })
            .collect();
        loop {
            let count = states.len();
            for left in 0..count {
                for right in 0..count {
                    let result = states[left].apply(states[right]);
                    if !states.contains(&result) {
                        states.push(result);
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
                symbol: zero,
                destination: 0,
            },
            SymbolRow {
                symbol: successor,
                destination: 1,
            },
        ];
        let shapes: Vec<_> = states
            .iter()
            .map(|s| Shape {
                root: s.root,
                arity: s.arity,
            })
            .collect();
        let even_bits: Vec<_> = states.iter().flat_map(|s| [true, s.even_case]).collect();
        let odd_bits: Vec<_> = states.iter().map(|s| s.odd_case).collect();
        let shadow_bits = vec![true; states.len()];
        let even_members: Vec<_> = states.iter().map(|s| s.even()).collect();
        let odd_members: Vec<_> = states.iter().map(|s| s.odd()).collect();
        let shadow_members: Vec<_> = states.iter().map(|s| (s.root, s.arity) == (1, 1)).collect();
        let columns = [
            DeclarationColumn {
                passed: even_bits,
                member: even_members.clone(),
            },
            DeclarationColumn {
                passed: odd_bits,
                member: odd_members.clone(),
            },
            DeclarationColumn {
                passed: shadow_bits,
                member: shadow_members.clone(),
            },
        ];
        let unknown_members = vec![false; states.len()];
        let candidate = |accepting| Candidate {
            symbols: &symbols,
            default: 2,
            applications: &applications,
            accepting,
            shapes: &shapes,
            columns: &columns,
        };
        let limits = |cases| Limits {
            states: states.len(),
            symbols: 2,
            declarations: 3,
            cases,
            pairs: applications.len(),
            arity: 2,
        };
        assert!(matches!(
            check(&source, even, candidate(&even_members), limits(3)),
            Err(CheckError::Capacity)
        ));
        let even_machine = check(&source, even, candidate(&even_members), limits(4)).unwrap();
        let odd_machine = check(&source, odd, candidate(&odd_members), limits(4)).unwrap();
        let absent = check(&source, 999, candidate(&unknown_members), limits(4)).unwrap();

        let mut arena = Store::new();
        let z = arena.alloc(Node::Sym(zero));
        let s = arena.alloc(Node::Sym(successor));
        let one = arena.alloc(Node::App(s, z));
        let two = arena.alloc(Node::App(s, one));
        assert_eq!(
            tree_automata::accepts(even_machine, &mut arena, one, 16).0,
            Ok(false)
        );
        assert_eq!(
            tree_automata::accepts(odd_machine, &mut arena, one, 16).0,
            Ok(true)
        );
        assert_eq!(
            tree_automata::accepts(even_machine, &mut arena, two, 16).0,
            Ok(true)
        );
        assert_eq!(
            tree_automata::accepts(odd_machine, &mut arena, two, 16).0,
            Ok(false)
        );
        assert!(matches!(
            tree_automata::is_empty(absent, 3, applications.len()),
            Emptiness::Exact { empty: true, .. }
        ));

        source.swap(0, 2);
        assert!(matches!(
            check(&source, even, candidate(&even_members), limits(4)),
            Err(CheckError::InvalidTable)
        ));
    }
}
