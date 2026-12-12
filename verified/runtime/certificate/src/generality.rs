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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::refutation::EqualityReason;
    use rwlog_term::TermId;

    const fn view(term: TermId, scope: usize) -> ScopedTerm {
        ScopedTerm { term, scope }
    }

    const fn equation(left: ScopedTerm, right: ScopedTerm) -> Equation {
        Equation { left, right }
    }

    const fn step(equation: Equation, reason: EqualityReason) -> EqualityStep {
        EqualityStep { equation, reason }
    }

    #[test]
    fn a_shared_output_scope_realizes_both_original_images() {
        let nodes = [Node::Var(0), Node::Sym(0), Node::App(1, 0)];
        // X₀ = f(X₁), with fresh Z₂ defined by X₁.
        let equations = [
            equation(view(0, 0), view(2, 1)),
            equation(view(0, 2), view(0, 1)),
        ];
        let tape = [
            step(equations[0], EqualityReason::Input(0)),
            step(equations[1], EqualityReason::Input(1)),
            step(
                equation(view(0, 1), view(0, 2)),
                EqualityReason::Symmetry(1),
            ),
            step(equation(view(1, 1), view(1, 2)), EqualityReason::Symbol),
            step(
                equation(view(2, 1), view(2, 2)),
                EqualityReason::Application(3, 2),
            ),
            step(
                equation(view(0, 0), view(2, 2)),
                EqualityReason::Transitivity(0, 4),
            ),
        ];
        let mut derivation = Derivation {
            equations: &equations,
            original_count: 1,
            result_scope: 2,
            tape: &tape,
        };
        let first = ScopeImages {
            scope: 0,
            images: &[Image {
                template: 0,
                output: 2,
                reason: ImageReason::Slot,
            }],
            proofs: &[5],
        };
        let mut second = ScopeImages {
            scope: 1,
            images: &[Image {
                template: 0,
                output: 0,
                reason: ImageReason::Slot,
            }],
            proofs: &[2],
        };
        assert!(check_generality(&nodes, &derivation, &first, &second));
        second.proofs = &[1];
        assert!(!check_generality(&nodes, &derivation, &first, &second));
        second.proofs = &[2];
        derivation.original_count = 0;
        assert!(!check_generality(&nodes, &derivation, &first, &second));
        derivation.original_count = 1;
        derivation.result_scope = 1;
        assert!(!check_generality(&nodes, &derivation, &first, &second));
    }
}
