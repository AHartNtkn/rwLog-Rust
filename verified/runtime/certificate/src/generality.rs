//! Check that original equation solutions extend to the returned images.

use rwlog_term::Node;

use crate::refutation::{check_tape, same_equation, EqualityStep, Equation, ScopedTerm};
use crate::{Image, ImageReason};

/// The input prefix is the original system. Each following equation defines
/// one new result-scope slot using a variable from an original scope.
pub struct Derivation<'a> {
    pub equations: &'a [Equation],
    pub original_count: usize,
    pub result_scope: usize,
    pub tape: &'a [EqualityStep],
}

/// A proof link for every variable image in the retained substitution witness.
pub struct ScopeImages<'a> {
    pub scope: usize,
    pub images: &'a [Image],
    pub proofs: &'a [usize],
}

fn original_scope(scope: usize, first: usize, second: usize) -> bool {
    scope == first || scope == second
}

fn check_assumptions(
    nodes: &[Node],
    equations: &[Equation],
    original_count: usize,
    result_scope: usize,
    first: usize,
    second: usize,
) -> bool {
    if first == second || original_scope(result_scope, first, second) {
        return false;
    }
    if original_count > equations.len() {
        return false;
    }

    let mut index = 0;
    while index < equations.len() {
        let equation = equations[index];
        if index < original_count {
            if !original_scope(equation.left.scope, first, second)
                || !original_scope(equation.right.scope, first, second)
            {
                return false;
            }
        } else {
            if equation.left.scope != result_scope
                || !original_scope(equation.right.scope, first, second)
            {
                return false;
            }
            match (
                nodes.get(equation.left.term),
                nodes.get(equation.right.term),
            ) {
                (Some(&Node::Var(slot)), Some(Node::Var(_))) => {
                    if slot != index - original_count {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        index += 1;
    }
    true
}

fn check_scope(
    nodes: &[Node],
    tape: &[EqualityStep],
    result_scope: usize,
    scope: usize,
    images: &[Image],
    proofs: &[usize],
) -> bool {
    let mut image = 0;
    let mut proof = 0;
    while image < images.len() {
        let candidate = images[image];
        if matches!(candidate.reason, ImageReason::Slot) {
            match nodes.get(candidate.template) {
                Some(Node::Var(_)) => {}
                _ => return false,
            }
            let expected = Equation {
                left: ScopedTerm {
                    term: candidate.template,
                    scope,
                },
                right: ScopedTerm {
                    term: candidate.output,
                    scope: result_scope,
                },
            };
            let Some(&index) = proofs.get(proof) else {
                return false;
            };
            let Some(proved) = tape.get(index) else {
                return false;
            };
            if !same_equation(proved.equation, expected) {
                return false;
            }
            proof += 1;
        }
        image += 1;
    }
    proof == proofs.len()
}

/// Check that every ground solution to the original equations can realize
/// both full emitted image vectors with one result-scope valuation.
pub fn check_generality(
    nodes: &[Node],
    derivation: &Derivation<'_>,
    first: &ScopeImages<'_>,
    second: &ScopeImages<'_>,
) -> bool {
    check_assumptions(
        nodes,
        derivation.equations,
        derivation.original_count,
        derivation.result_scope,
        first.scope,
        second.scope,
    ) && check_tape(nodes, derivation.equations, derivation.tape)
        && check_scope(
            nodes,
            derivation.tape,
            derivation.result_scope,
            first.scope,
            first.images,
            first.proofs,
        )
        && check_scope(
            nodes,
            derivation.tape,
            derivation.result_scope,
            second.scope,
            second.images,
            second.proofs,
        )
}
