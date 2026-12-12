//! Certificates for inclusion of symbolic spans under scoped substitutions.

use rwlog_term::{Node, TermId};

use crate::{check_images, Image};

/// Two endpoint terms and a conjunction of guard terms in one variable scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span<'a> {
    pub left: TermId,
    pub right: TermId,
    pub guards: &'a [TermId],
}

/// A checked substitution image and its occurrence in the result's guards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuardImage {
    pub image: usize,
    pub result_guard: usize,
}

/// One substitution batch for a premise, with one link per premise guard.
pub struct RowImages<'a> {
    pub slots: &'a [TermId],
    pub images: &'a [Image],
    pub left: usize,
    pub right: usize,
    pub guards: &'a [GuardImage],
}

fn matches_image(images: &[Image], index: usize, template: TermId, output: TermId) -> bool {
    match images.get(index) {
        Some(image) => image.template == template && image.output == output,
        None => false,
    }
}

fn check_row(nodes: &[Node], premise: Span<'_>, output: Span<'_>, witness: RowImages<'_>) -> bool {
    if !check_images(nodes, witness.slots, witness.images) {
        return false;
    }
    if !matches_image(witness.images, witness.left, premise.left, output.left) {
        return false;
    }
    if !matches_image(witness.images, witness.right, premise.right, output.right) {
        return false;
    }
    if premise.guards.len() != witness.guards.len() {
        return false;
    }

    let mut index = 0;
    while index < premise.guards.len() {
        let link = witness.guards[index];
        let Some(&guard) = output.guards.get(link.result_guard) else {
            return false;
        };
        if !matches_image(witness.images, link.image, premise.guards[index], guard) {
            return false;
        }
        index += 1;
    }
    true
}

/// Check that every pair in `result` is in `general`.
/// Additional result guards are allowed.
pub fn check_subsumption(
    nodes: &[Node],
    general: Span<'_>,
    result: Span<'_>,
    witness: RowImages<'_>,
) -> bool {
    check_row(nodes, general, result, witness)
}

/// Check that every pair in `result` is in both premises.
/// Each premise has its own substitution, even when their slot IDs coincide.
pub fn check_intersection(
    nodes: &[Node],
    left: Span<'_>,
    right: Span<'_>,
    result: Span<'_>,
    left_witness: RowImages<'_>,
    right_witness: RowImages<'_>,
) -> bool {
    check_row(nodes, left, result, left_witness) && check_row(nodes, right, result, right_witness)
}

/// Check a composition result through the agreed middle term.
/// Both independently scoped substitutions must produce that same term ID.
pub fn check_composition(
    nodes: &[Node],
    left: Span<'_>,
    right: Span<'_>,
    result: Span<'_>,
    middle: TermId,
    left_witness: RowImages<'_>,
    right_witness: RowImages<'_>,
) -> bool {
    let left_output = Span {
        left: result.left,
        right: middle,
        guards: result.guards,
    };
    let right_output = Span {
        left: middle,
        right: result.right,
        guards: result.guards,
    };
    check_row(nodes, left, left_output, left_witness)
        && check_row(nodes, right, right_output, right_witness)
}

/// The premise guard whose checked link covers one result guard occurrence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GuardBacklink {
    pub right: bool,
    pub premise_guard: usize,
}

/// Check that every result guard occurrence is covered by a premise link.
/// The row checkers establish that these links are valid substitution images.
pub fn check_guard_coverage(
    result: Span<'_>,
    left: &[GuardImage],
    right: &[GuardImage],
    backlinks: &[GuardBacklink],
) -> bool {
    if backlinks.len() != result.guards.len() {
        return false;
    }
    let mut index = 0;
    while index < backlinks.len() {
        let backlink = backlinks[index];
        let premise = if backlink.right { right } else { left };
        let Some(link) = premise.get(backlink.premise_guard) else {
            return false;
        };
        if link.result_guard != index {
            return false;
        }
        index += 1;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ImageReason;

    const VAR: TermId = 0;
    const A: TermId = 1;
    const B: TermId = 2;
    const MIDDLE: TermId = 3;
    const GUARD: TermId = 4;
    const OPEN_GUARD: TermId = 5;
    const GUARD_A: TermId = 6;
    const GUARD_B: TermId = 7;
    const NODES: [Node; 8] = [
        Node::Var(0),
        Node::Sym(0),
        Node::Sym(1),
        Node::Sym(2),
        Node::Sym(3),
        Node::App(GUARD, VAR),
        Node::App(GUARD, A),
        Node::App(GUARD, B),
    ];

    const fn slot(output: TermId) -> Image {
        Image {
            template: VAR,
            output,
            reason: ImageReason::Slot,
        }
    }

    const fn literal(term: TermId) -> Image {
        Image {
            template: term,
            output: term,
            reason: ImageReason::Symbol,
        }
    }

    fn span(left: TermId, right: TermId, guards: &[TermId]) -> Span<'_> {
        Span {
            left,
            right,
            guards,
        }
    }

    #[test]
    fn subsumption_checks_each_premise_guard_and_both_endpoints() {
        let images = [
            slot(A),
            literal(GUARD),
            Image {
                template: OPEN_GUARD,
                output: GUARD_A,
                reason: ImageReason::Application {
                    function: 1,
                    argument: 0,
                },
            },
        ];
        let check = |result, right, guard: Option<GuardImage>| {
            check_subsumption(
                &NODES,
                span(VAR, VAR, &[OPEN_GUARD]),
                result,
                RowImages {
                    slots: &[A],
                    images: &images,
                    left: 0,
                    right,
                    guards: guard.as_slice(),
                },
            )
        };
        let link = |image, result_guard| GuardImage {
            image,
            result_guard,
        };

        assert!(check(span(A, A, &[GUARD_B, GUARD_A]), 0, Some(link(2, 1))));
        assert!(!check(span(A, B, &[GUARD_A]), 0, Some(link(2, 0))));
        assert!(!check(span(A, A, &[GUARD_A]), 1, Some(link(2, 0))));
        assert!(!check(span(A, A, &[GUARD_A]), 0, None));
        assert!(!check(span(A, A, &[GUARD_B, GUARD_A]), 0, Some(link(2, 0))));
        assert!(!check(span(A, A, &[GUARD_A]), 0, Some(link(2, 1))));
        assert!(!check(span(A, A, &[GUARD_A]), 0, Some(link(3, 0))));
    }

    #[test]
    fn intersection_and_composition_check_their_distinct_endpoint_pairs() {
        fn witness<'a>(
            slots: &'a [TermId],
            images: &'a [Image],
            left: usize,
            right: usize,
        ) -> RowImages<'a> {
            RowImages {
                slots,
                images,
                left,
                right,
                guards: &[],
            }
        }
        let left_intersection = [slot(A), literal(B)];
        let right_intersection = [literal(A), slot(B)];
        assert!(check_intersection(
            &NODES,
            span(VAR, B, &[]),
            span(A, VAR, &[]),
            span(A, B, &[]),
            witness(&[A], &left_intersection, 0, 1),
            witness(&[B], &right_intersection, 0, 1),
        ));
        assert!(!check_intersection(
            &NODES,
            span(VAR, B, &[]),
            span(A, VAR, &[]),
            span(A, B, &[]),
            witness(&[A], &left_intersection, 0, 1),
            witness(&[A], &right_intersection, 0, 1),
        ));

        let left_composition = [slot(A), literal(MIDDLE)];
        let right_composition = [literal(MIDDLE), slot(B)];
        for (middle, expected) in [(MIDDLE, true), (B, false), (NODES.len(), false)] {
            assert_eq!(
                check_composition(
                    &NODES,
                    span(VAR, MIDDLE, &[]),
                    span(MIDDLE, VAR, &[]),
                    span(A, B, &[]),
                    middle,
                    witness(&[A], &left_composition, 0, 1),
                    witness(&[B], &right_composition, 0, 1),
                ),
                expected,
            );
        }
    }
    #[test]
    fn guard_coverage_rejects_extra_guards_and_misdirected_backlinks() {
        let result = span(A, B, &[GUARD_A, GUARD_B]);
        let left = [GuardImage {
            image: 8,
            result_guard: 0,
        }];
        let right = [GuardImage {
            image: 9,
            result_guard: 1,
        }];
        let left_backlink = GuardBacklink {
            right: false,
            premise_guard: 0,
        };
        let right_backlink = GuardBacklink {
            right: true,
            premise_guard: 0,
        };
        assert!(check_guard_coverage(
            result,
            &left,
            &right,
            &[left_backlink, right_backlink],
        ));
        assert!(!check_guard_coverage(
            result,
            &left,
            &right,
            &[left_backlink]
        ));
        assert!(!check_guard_coverage(
            result,
            &left,
            &right,
            &[right_backlink, left_backlink],
        ));
        assert!(!check_guard_coverage(
            result,
            &left,
            &right,
            &[
                left_backlink,
                GuardBacklink {
                    premise_guard: 1,
                    ..right_backlink
                },
            ],
        ));
    }
}
