//! Build a checked table for two mutually recursive explicit unary sorts.

use crate::{
    search::Search,
    sort_automata::{CheckError, Shape},
    sort_decision::{Case, Declaration},
    sort_mutual_automata::{Candidate, DeclarationColumn},
    sort_regular_automata::DefaultColumn,
    sort_synthesis::{self, Attempt, Budget, Failure},
    tree_automata::SymbolRow,
};

const WIDTH: usize = 60;
const CELLS: usize = WIDTH * WIDTH;

#[derive(Clone, Copy)]
struct Cases {
    atom: u32,
    unary: u32,
    atom_first: bool,
}

struct Fragment {
    first_name: u32,
    second_name: u32,
    first: Cases,
    second: Cases,
}

#[derive(Clone, Copy)]
struct Roots {
    zero: u32,
    one: u32,
    two: u32,
    three: u32,
}

#[derive(Clone, Copy)]
struct State {
    root: usize,
    arity: usize,
    first: bool,
    second: bool,
}

fn unary_child(case: &Case, expected: u32) -> bool {
    if case.children.len() != 1 {
        return false;
    }
    match case.children[0] {
        Some(name) => name == expected,
        None => false,
    }
}

fn cases(sort: &Declaration, other: u32) -> Option<Cases> {
    if sort.default.is_some() || sort.cases.len() != 2 {
        return None;
    }
    let first = &sort.cases[0];
    let second = &sort.cases[1];
    if first.children.is_empty() && unary_child(second, other) {
        Some(Cases {
            atom: first.constructor,
            unary: second.constructor,
            atom_first: true,
        })
    } else if second.children.is_empty() && unary_child(first, other) {
        Some(Cases {
            atom: second.constructor,
            unary: first.constructor,
            atom_first: false,
        })
    } else {
        None
    }
}

fn recognize(sorts: &[Declaration]) -> Option<Fragment> {
    if sorts.len() != 2 {
        return None;
    }
    let first = &sorts[0];
    let second = &sorts[1];
    if first.name == second.name {
        return None;
    }
    match cases(first, second.name) {
        Some(a) => match cases(second, first.name) {
            Some(b) => Some(Fragment {
                first_name: first.name,
                second_name: second.name,
                first: a,
                second: b,
            }),
            None => None,
        },
        None => None,
    }
}

fn ascending(left: u32, right: u32) -> (u32, u32) {
    if left <= right {
        (left, right)
    } else {
        (right, left)
    }
}

fn roots(a: Cases, b: Cases) -> Option<Roots> {
    let (a0, a1) = ascending(a.atom, a.unary);
    let (b0, b1) = ascending(b.atom, b.unary);
    let (zero, c) = ascending(a0, b0);
    let (d, three) = ascending(a1, b1);
    let (one, two) = ascending(c, d);
    if zero == one || one == two || two == three {
        None
    } else {
        Some(Roots {
            zero,
            one,
            two,
            three,
        })
    }
}

fn code(roots: Roots, root: usize) -> Option<u32> {
    match root {
        0 => Some(roots.zero),
        1 => Some(roots.one),
        2 => Some(roots.two),
        3 => Some(roots.three),
        _ => None,
    }
}

fn state(index: usize) -> State {
    State {
        root: index / 12,
        arity: (index % 12) / 4,
        first: index % 4 >= 2,
        second: index % 2 == 1,
    }
}

fn flag(input: State, first: bool) -> bool {
    if first {
        input.first
    } else {
        input.second
    }
}

fn member(cases: Cases, roots: Roots, input: State, needs_first: bool) -> bool {
    match code(roots, input.root) {
        Some(code) => {
            (input.arity == 0 && code == cases.atom)
                || (input.arity == 1 && code == cases.unary && flag(input, needs_first))
        }
        None => false,
    }
}

fn transition(fragment: &Fragment, roots: Roots, left: State, right: State) -> usize {
    let (first, second) = if left.arity == 0 {
        (
            left.first && member(fragment.first, roots, right, false),
            left.second && member(fragment.second, roots, right, true),
        )
    } else {
        (left.first, left.second)
    };
    let arity = if left.arity < 2 { left.arity + 1 } else { 2 };
    let first_bit = if first { 2 } else { 0 };
    let second_bit = if second { 1 } else { 0 };
    left.root * 12 + arity * 4 + first_bit + second_bit
}

fn shapes() -> Vec<Shape> {
    let mut result = Vec::new();
    let mut index = 0;
    while index < WIDTH {
        let input = state(index);
        result.push(Shape {
            root: input.root,
            arity: input.arity,
        });
        index += 1;
    }
    result
}

fn applications(fragment: &Fragment, roots: Roots) -> Vec<usize> {
    let mut result = Vec::new();
    let mut index = 0;
    while index < CELLS {
        let left = state(index / WIDTH);
        let right = state(index % WIDTH);
        result.push(transition(fragment, roots, left, right));
        index += 1;
    }
    result
}

fn column(cases: Cases, roots: Roots, needs_first: bool) -> DeclarationColumn {
    let mut passed = Vec::new();
    let mut members = Vec::new();
    let mut index = 0;
    while index < WIDTH {
        let input = state(index);
        let prefix = flag(input, needs_first);
        let (first, second) = if cases.atom_first {
            (true, prefix)
        } else {
            (prefix, true)
        };
        passed.push(first);
        passed.push(second);
        members.push(member(cases, roots, input, needs_first));
        index += 1;
    }
    DeclarationColumn {
        passed,
        member: members,
    }
}

fn mask(fragment: &Fragment, roots: Roots, query: u32) -> Vec<bool> {
    let mut result = Vec::new();
    let mut index = 0;
    while index < WIDTH {
        let input = state(index);
        let allowed = if query == fragment.first_name {
            member(fragment.first, roots, input, false)
        } else if query == fragment.second_name {
            member(fragment.second, roots, input, true)
        } else {
            false
        };
        result.push(allowed);
        index += 1;
    }
    result
}

fn neutral_defaults() -> DefaultColumn {
    let mut uniform = Vec::new();
    let mut index = 0;
    while index < WIDTH {
        uniform.push(true);
        index += 1;
    }
    DefaultColumn { uniform }
}

/// Support two explicit sort declarations, each with an atom and a unary
/// constructor requiring a child in the other sort. The four constructor
/// codes must be distinct. Every refusal returns the ordinary cursor.
pub fn classify_mutual(
    cursor: Search,
    sorts: &[Declaration],
    query: u32,
    budget: Budget,
) -> Attempt {
    let fragment = match recognize(sorts) {
        Some(fragment) => fragment,
        None => return Attempt::Refused(cursor, Failure::Unsupported),
    };
    let roots = match roots(fragment.first, fragment.second) {
        Some(roots) => roots,
        None => return Attempt::Refused(cursor, Failure::Unsupported),
    };
    if budget.table.states < WIDTH
        || budget.table.pairs < CELLS
        || budget.table.declarations < 2
        || budget.table.symbols < 4
        || budget.table.cases < 4
        || budget.table.arity < 2
    {
        return Attempt::Refused(cursor, Failure::Table(CheckError::Capacity));
    }
    let symbols = [
        SymbolRow {
            symbol: roots.zero,
            destination: 3,
        },
        SymbolRow {
            symbol: roots.one,
            destination: 15,
        },
        SymbolRow {
            symbol: roots.two,
            destination: 27,
        },
        SymbolRow {
            symbol: roots.three,
            destination: 39,
        },
    ];
    let shapes = shapes();
    let applications = applications(&fragment, roots);
    let accepting = mask(&fragment, roots, query);
    let columns = [
        column(fragment.first, roots, false),
        column(fragment.second, roots, true),
    ];
    let common = [neutral_defaults(), neutral_defaults()];
    let candidate = Candidate {
        symbols: &symbols,
        default: 51,
        applications: &applications,
        accepting: &accepting,
        shapes: &shapes,
        columns: &columns,
    };
    sort_synthesis::classify(cursor, sorts, query, candidate, &common, budget)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{Expr, Unfolding},
        search::SearchStep,
        sort_regular_automata,
        store::Store,
        tree_cardinality::{self, Grade},
        tree_cardinality_synth,
    };

    fn cursor() -> Search {
        Search::new(Unfolding::new(Store::new(), Vec::new()), Expr::Zero)
    }

    fn budget() -> Budget {
        Budget {
            table: sort_regular_automata::Limits {
                states: WIDTH,
                symbols: 4,
                declarations: 2,
                cases: 4,
                exclusions: 0,
                pairs: CELLS,
                arity: 2,
            },
            reach_seeds: 5,
            reach_pairs: CELLS,
            origin_symbols: 4,
            origin_pairs: WIDTH * CELLS,
            cardinality: tree_cardinality_synth::Limits {
                verify: tree_cardinality::Limits {
                    states: WIDTH,
                    symbols: 4,
                    pairs: CELLS,
                },
                sweeps: WIDTH + 1,
            },
        }
    }

    #[test]
    fn compiles_mutual_references_in_the_declared_case_order() {
        let mut source = [
            Declaration {
                name: 8,
                cases: vec![
                    Case {
                        constructor: u32::MAX,
                        children: vec![Some(17)],
                    },
                    Case {
                        constructor: 22,
                        children: vec![],
                    },
                ],
                default: None,
            },
            Declaration {
                name: 17,
                cases: vec![
                    Case {
                        constructor: 0,
                        children: vec![],
                    },
                    Case {
                        constructor: 4,
                        children: vec![Some(8)],
                    },
                ],
                default: None,
            },
        ];
        assert!(matches!(
            classify_mutual(cursor(), &source, 8, budget()),
            Attempt::Exact(_, Grade::Infinite)
        ));
        assert!(matches!(
            classify_mutual(cursor(), &source, 17, budget()),
            Attempt::Exact(_, Grade::Infinite)
        ));
        assert!(matches!(
            classify_mutual(cursor(), &source, 99, budget()),
            Attempt::Exact(_, Grade::Empty)
        ));
        let mut low = budget();
        low.table.pairs = CELLS - 1;
        match classify_mutual(cursor(), &source, 8, low) {
            Attempt::Refused(retained, Failure::Table(CheckError::Capacity)) => {
                assert!(matches!(
                    retained.advance_pinned(),
                    SearchStep::Complete { depth: 0, .. }
                ));
            }
            _ => panic!("capacity refusal must keep the ordinary search"),
        }
        source[0].cases[0].children[0] = Some(8);
        assert!(matches!(
            classify_mutual(cursor(), &source, 8, budget()),
            Attempt::Refused(_, Failure::Unsupported)
        ));
    }
}
