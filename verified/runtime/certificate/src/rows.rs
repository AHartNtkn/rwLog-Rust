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
