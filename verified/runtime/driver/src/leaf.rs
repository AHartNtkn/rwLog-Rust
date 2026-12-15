//! Ground membership for a demanded pair at an unguarded source leaf.
use crate::family::{leaf, Cell, Term};

fn prepend(terms: &[Term], a: usize, b: usize, x: usize, y: usize) -> bool {
    let Some(&(2, head, arg)) = terms.get(y) else {
        return false;
    };
    let Some(&(1, name, _)) = terms.get(head) else {
        return false;
    };
    arg == x && (name == a || name == b)
}

/// The caller checks that the leaf is closed before relying on a negative result.
pub fn accepts(terms: &[Term], ground: &[bool], a: usize, b: usize, x: usize, y: usize) -> bool {
    if !crate::closure::marked(ground, x) || !crate::closure::marked(ground, y) {
        return false;
    }
    match leaf(terms, ground, a, b) {
        Cell::Point(l, r) => l == x && r == y,
        Cell::Identity => x == y,
        Cell::Product(l, r, None, false) => prepend(terms, l, r, x, y),
        _ => false,
    }
}
