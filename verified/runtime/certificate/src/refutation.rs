//! Check equality derivations and contradictions over finite scoped terms.

use rwlog_term::{Node, TermId};

/// A term occurrence inherits its scope through application edges.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScopedTerm {
    pub term: TermId,
    pub scope: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Equation {
    pub left: ScopedTerm,
    pub right: ScopedTerm,
}

fn span_equation(left: TermId, right: TermId) -> Equation {
    Equation {
        left: ScopedTerm {
            term: left,
            scope: 0,
        },
        right: ScopedTerm {
            term: right,
            scope: 1,
        },
    }
}

/// The premises of span matching use independent local scopes.
pub fn span_equations(
    meet: bool,
    left_input: TermId,
    left_output: TermId,
    right_input: TermId,
    right_output: TermId,
) -> [Option<Equation>; 2] {
    if meet {
        [
            Some(span_equation(left_input, right_input)),
            Some(span_equation(left_output, right_output)),
        ]
    } else {
        [Some(span_equation(left_output, right_input)), None]
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EqualityReason {
    Input(usize),
    Symmetry(usize),
    Transitivity(usize, usize),
    Function(usize),
    Argument(usize),
    Reflexivity,
    Symbol,
    Application(usize, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EqualityStep {
    pub equation: Equation,
    pub reason: EqualityReason,
}

fn same(left: ScopedTerm, right: ScopedTerm) -> bool {
    left.term == right.term && left.scope == right.scope
}

pub(crate) fn same_equation(actual: Equation, expected: Equation) -> bool {
    same(actual.left, expected.left) && same(actual.right, expected.right)
}

fn earlier(tape: &[EqualityStep], index: usize, before: usize) -> Option<Equation> {
    if index >= before {
        return None;
    }
    match tape.get(index) {
        Some(step) => Some(step.equation),
        None => None,
    }
}

fn child(nodes: &[Node], parent: ScopedTerm, function: bool) -> Option<ScopedTerm> {
    match nodes.get(parent.term) {
        Some(&Node::App(left, right)) => Some(ScopedTerm {
            term: if function { left } else { right },
            scope: parent.scope,
        }),
        _ => None,
    }
}

fn check_child(nodes: &[Node], parent: Equation, equation: Equation, function: bool) -> bool {
    let Some(left) = child(nodes, parent.left, function) else {
        return false;
    };
    let Some(right) = child(nodes, parent.right, function) else {
        return false;
    };
    same(left, equation.left) && same(right, equation.right)
}

fn check_step(nodes: &[Node], inputs: &[Equation], tape: &[EqualityStep], index: usize) -> bool {
    let Some(&step) = tape.get(index) else {
        return false;
    };
    let equation = step.equation;
    if equation.left.term >= nodes.len() || equation.right.term >= nodes.len() {
        return false;
    }
    match step.reason {
        EqualityReason::Input(source) => match inputs.get(source) {
            Some(&expected) => same_equation(equation, expected),
            None => false,
        },
        EqualityReason::Symmetry(proof) => match earlier(tape, proof, index) {
            Some(proved) => same(equation.left, proved.right) && same(equation.right, proved.left),
            None => false,
        },
        EqualityReason::Transitivity(first, second) => {
            let Some(first) = earlier(tape, first, index) else {
                return false;
            };
            let Some(second) = earlier(tape, second, index) else {
                return false;
            };
            same(equation.left, first.left)
                && same(first.right, second.left)
                && same(equation.right, second.right)
        }
        EqualityReason::Function(proof) => match earlier(tape, proof, index) {
            Some(parent) => check_child(nodes, parent, equation, true),
            None => false,
        },
        EqualityReason::Argument(proof) => match earlier(tape, proof, index) {
            Some(parent) => check_child(nodes, parent, equation, false),
            None => false,
        },
        EqualityReason::Reflexivity => same(equation.left, equation.right),
        EqualityReason::Symbol => match (
            nodes.get(equation.left.term),
            nodes.get(equation.right.term),
        ) {
            (Some(&Node::Sym(left)), Some(&Node::Sym(right))) => left == right,
            _ => false,
        },
        EqualityReason::Application(function, argument) => {
            let Some(function) = earlier(tape, function, index) else {
                return false;
            };
            let Some(argument) = earlier(tape, argument, index) else {
                return false;
            };
            check_child(nodes, equation, function, true)
                && check_child(nodes, equation, argument, false)
        }
    }
}

pub(crate) fn check_tape(nodes: &[Node], inputs: &[Equation], tape: &[EqualityStep]) -> bool {
    let mut index = 0;
    while index < tape.len() {
        if !check_step(nodes, inputs, tape, index) {
            return false;
        }
        index += 1;
    }
    true
}

/// Check a proved equality between incompatible rigid roots.
pub fn check_clash(
    nodes: &[Node],
    inputs: &[Equation],
    tape: &[EqualityStep],
    conclusion: usize,
) -> bool {
    if !check_tape(nodes, inputs, tape) {
        return false;
    }
    let Some(proof) = tape.get(conclusion) else {
        return false;
    };
    match (
        nodes.get(proof.equation.left.term),
        nodes.get(proof.equation.right.term),
    ) {
        (Some(&Node::Sym(left)), Some(&Node::Sym(right))) => left != right,
        (Some(Node::Sym(_)), Some(Node::App(_, _))) => true,
        (Some(Node::App(_, _)), Some(Node::Sym(_))) => true,
        _ => false,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Move {
    Equal(usize),
    Function,
    Argument,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    pub next: ScopedTerm,
    pub movement: Move,
}

fn check_link(
    nodes: &[Node],
    tape: &[EqualityStep],
    current: ScopedTerm,
    link: Link,
) -> Option<bool> {
    match link.movement {
        Move::Equal(proof) => match tape.get(proof) {
            Some(proved)
                if same(current, proved.equation.left)
                    && same(link.next, proved.equation.right) =>
            {
                Some(false)
            }
            _ => None,
        },
        Move::Function => match child(nodes, current, true) {
            Some(expected) if same(expected, link.next) => Some(true),
            _ => None,
        },
        Move::Argument => match child(nodes, current, false) {
            Some(expected) if same(expected, link.next) => Some(true),
            _ => None,
        },
    }
}

/// Check that a scoped variable must contain itself as a proper subterm.
/// Equality moves allow the path to cross aliases and other solved equations.
pub fn check_occurs(
    nodes: &[Node],
    inputs: &[Equation],
    tape: &[EqualityStep],
    variable: ScopedTerm,
    path: &[Link],
) -> bool {
    if !check_tape(nodes, inputs, tape) {
        return false;
    }
    match nodes.get(variable.term) {
        Some(Node::Var(_)) => {}
        _ => return false,
    }

    let mut index = 0;
    let mut current = variable;
    let mut descended = false;
    while index < path.len() {
        let Some(&link) = path.get(index) else {
            return false;
        };
        let Some(proper) = check_link(nodes, tape, current, link) else {
            return false;
        };
        descended = descended || proper;
        current = link.next;
        index += 1;
    }
    descended && same(current, variable)
}

#[cfg(test)]
mod tests {
    use super::*;

    const X: ScopedTerm = ScopedTerm { term: 0, scope: 0 };
    const Y: ScopedTerm = ScopedTerm { term: 0, scope: 1 };
    const F: ScopedTerm = ScopedTerm { term: 1, scope: 0 };
    const G: ScopedTerm = ScopedTerm { term: 2, scope: 1 };
    const FX: ScopedTerm = ScopedTerm { term: 3, scope: 0 };
    const FY: ScopedTerm = ScopedTerm { term: 3, scope: 1 };
    const GX: ScopedTerm = ScopedTerm { term: 4, scope: 0 };
    const NODES: [Node; 5] = [
        Node::Var(0),
        Node::Sym(0),
        Node::Sym(1),
        Node::App(1, 0),
        Node::App(2, 0),
    ];

    const fn equation(left: ScopedTerm, right: ScopedTerm) -> Equation {
        Equation { left, right }
    }

    const fn step(left: ScopedTerm, right: ScopedTerm, reason: EqualityReason) -> EqualityStep {
        EqualityStep {
            equation: equation(left, right),
            reason,
        }
    }

    #[test]
    fn proves_a_rigid_conflict_after_symmetry_transitivity_and_decomposition() {
        let inputs = [equation(FX, X), equation(GX, X)];
        let other = ScopedTerm {
            term: G.term,
            scope: GX.scope,
        };
        let mut tape = [
            step(FX, X, EqualityReason::Input(0)),
            step(GX, X, EqualityReason::Input(1)),
            step(X, GX, EqualityReason::Symmetry(1)),
            step(FX, GX, EqualityReason::Transitivity(0, 2)),
            step(F, other, EqualityReason::Function(3)),
        ];
        assert!(check_clash(&NODES, &inputs, &tape, 4));
        assert!(!check_clash(&NODES, &inputs, &tape, 3));
        tape[3].reason = EqualityReason::Transitivity(0, 4);
        assert!(!check_clash(&NODES, &inputs, &tape, 4));
        tape[3].reason = EqualityReason::Transitivity(0, 2);
        tape[4].equation.right = G;
        assert!(!check_clash(&NODES, &inputs, &tape, 4));
    }

    #[test]
    fn recognizes_a_proper_occurrence_across_independent_scopes() {
        let inputs = [equation(X, FY), equation(Y, GX)];
        let tape = [
            step(X, FY, EqualityReason::Input(0)),
            step(Y, GX, EqualityReason::Input(1)),
        ];
        let mut path = [
            Link {
                next: FY,
                movement: Move::Equal(0),
            },
            Link {
                next: Y,
                movement: Move::Argument,
            },
            Link {
                next: GX,
                movement: Move::Equal(1),
            },
            Link {
                next: X,
                movement: Move::Argument,
            },
        ];
        assert!(check_occurs(&NODES, &inputs, &tape, X, &path));
        assert!(!check_occurs(&NODES, &inputs, &tape, X, &[]));
        assert!(!check_occurs(&NODES, &inputs, &tape, X, &path[..2]));
        path[1].next = X;
        assert!(!check_occurs(&NODES, &inputs, &tape, X, &path));
    }
}
