//! Exact ground membership for a finite forbidden-subterm constraint.

use crate::store::{Node, Store, TermId};

/// Maximum number of node visits along one root-to-leaf path.
pub const DEPTH_LIMIT: usize = 128;

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Failure {
    Malformed,
    WorkLimit,
    DepthLimit,
}

type Answer = Result<bool, Failure>;

fn root_clear(
    arena: &mut Store,
    forbidden: &[TermId],
    root: TermId,
    mut work: usize,
) -> (Answer, usize) {
    let mut index = 0;
    while index < forbidden.len() {
        if work == 0 {
            return (Err(Failure::WorkLimit), work);
        }
        work -= 1;
        if arena.same(root, forbidden[index]) {
            return (Ok(false), work);
        }
        index += 1;
    }
    (Ok(true), work)
}

fn evaluate(
    arena: &mut Store,
    forbidden: &[TermId],
    term: TermId,
    depth: usize,
    work: usize,
) -> (Answer, usize) {
    if work == 0 {
        return (Err(Failure::WorkLimit), work);
    }
    if depth == 0 {
        return (Err(Failure::DepthLimit), work);
    }
    let work = work - 1;
    match arena.inspect(term) {
        Some(Node::Sym(_)) => root_clear(arena, forbidden, term, work),
        Some(Node::App(left, right)) => {
            let (left_result, work) = evaluate(arena, forbidden, left, depth - 1, work);
            let Ok(left_clear) = left_result else {
                return (left_result, work);
            };
            let (right_result, work) = evaluate(arena, forbidden, right, depth - 1, work);
            let Ok(right_clear) = right_result else {
                return (right_result, work);
            };
            if left_clear && right_clear {
                root_clear(arena, forbidden, term, work)
            } else {
                (Ok(false), work)
            }
        }
        Some(Node::V0 | Node::VL(_) | Node::VR(_) | Node::Nil) | None => {
            (Err(Failure::Malformed), work)
        }
    }
}

fn validate(
    arena: &mut Store,
    forbidden: &[TermId],
    mut work: usize,
) -> (Result<(), Failure>, usize) {
    let mut index = 0;
    while index < forbidden.len() {
        let (result, remaining) = evaluate(arena, &[], forbidden[index], DEPTH_LIMIT, work);
        work = remaining;
        if let Err(error) = result {
            return (Err(error), work);
        }
        index += 1;
    }
    (Ok(()), work)
}

/// Check the root and every proper subtree of a ground term. Each inspection
/// and handle comparison spends one unit. Return the remaining allowance
/// with either an exact answer, a malformed input, or an exhausted limit.
///
/// The handles are interpreted in the supplied Store. The check validates
/// every forbidden root and both children of every visited application.
pub fn accepts(
    arena: &mut Store,
    forbidden: &[TermId],
    term: TermId,
    work: usize,
) -> (Answer, usize) {
    let (validated, remaining) = validate(arena, forbidden, work);
    match validated {
        Ok(()) => evaluate(arena, forbidden, term, DEPTH_LIMIT, remaining),
        Err(error) => (Err(error), remaining),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_root_and_nested_matches_over_an_open_signature() {
        let mut arena = Store::new();
        let blocked = arena.alloc(Node::Sym(u32::MAX));
        let leaf = arena.alloc(Node::Sym(80_019));
        let fresh = arena.alloc(Node::Sym(3_001_820_477));
        let root = arena.alloc(Node::App(blocked, leaf));
        let nested = arena.alloc(Node::App(fresh, root));
        let allowed = arena.alloc(Node::App(fresh, blocked));

        for (term, expected) in [(root, false), (nested, false), (allowed, true)] {
            let before = arena.ticks();
            let (result, remaining) = accepts(&mut arena, &[root], term, 16);
            assert_eq!(result, Ok(expected));
            assert_eq!(arena.ticks() - before, (16 - remaining) as u64);
        }
        assert_eq!(accepts(&mut arena, &[blocked], blocked, 3).0, Ok(false));
    }

    #[test]
    fn keeps_malformed_inputs_and_limits_separate() {
        let mut arena = Store::new();
        let variable = arena.root();
        let atom = arena.alloc(Node::Sym(9));
        let malformed = arena.alloc(Node::App(atom, variable));
        assert_eq!(
            accepts(&mut arena, &[atom], malformed, 20).0,
            Err(Failure::Malformed)
        );
        assert_eq!(
            accepts(&mut arena, &[variable], atom, 20).0,
            Err(Failure::Malformed)
        );
        assert_eq!(
            accepts(&mut arena, &[atom], atom, 2).0,
            Err(Failure::WorkLimit)
        );

        let mut deep = atom;
        for _ in 0..DEPTH_LIMIT {
            deep = arena.alloc(Node::App(deep, atom));
        }
        assert_eq!(
            accepts(&mut arena, &[], deep, 2 * DEPTH_LIMIT + 1).0,
            Err(Failure::DepthLimit)
        );

        let mut foreign = Store::new();
        let mut absent = foreign.alloc(Node::Sym(0));
        for code in 1..(DEPTH_LIMIT as u32 + 8) {
            absent = foreign.alloc(Node::Sym(code));
        }
        assert_eq!(
            accepts(&mut arena, &[], absent, 20).0,
            Err(Failure::Malformed)
        );
    }
}
