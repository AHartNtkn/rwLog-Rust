//! Finite-exception inclusion for checked root sort shapes.

use crate::{
    sort_decision::{is_excluded, valid_ground, Declaration},
    sort_shapes::{includes, intersection, Failure as ShapeFailure, Key, Shape},
    store::{Node, Store, TermId},
};

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Failure {
    Shape(ShapeFailure),
    ExceptionLimit,
    InvalidException,
}

fn contains_atom(mask: &[u32], symbol: u32) -> bool {
    let mut index = 0;
    while index < mask.len() {
        if mask[index] == symbol {
            return true;
        }
        index += 1;
    }
    false
}

fn covered_key(source: &[Key], mask: &[u32], key: Key) -> bool {
    if is_excluded(source, key.0, key.1) {
        true
    } else if key.1 == 0 {
        contains_atom(mask, key.0)
    } else {
        false
    }
}

fn covers_exclusions(source: &[Key], target: &[Key], mask: &[u32]) -> bool {
    let mut index = 0;
    while index < target.len() {
        if !covered_key(source, mask, target[index]) {
            return false;
        }
        index += 1;
    }
    true
}

/// Every difference at a positive-arity root has infinitely many terms.
/// Only atoms in the mask can cover a remaining difference.
pub fn includes_masked(left: &Shape, right: &Shape, mask: &[u32]) -> bool {
    match left {
        Shape::Empty => true,
        Shape::Singleton(symbol) => contains_atom(mask, *symbol) || includes(left, right),
        Shape::Outside(source) => match right {
            Shape::Outside(target) => covers_exclusions(source, target, mask),
            _ => false,
        },
    }
}

fn mask_exceptions(
    arena: &mut Store,
    exceptions: &[TermId],
    limit: usize,
) -> Result<Vec<u32>, Failure> {
    if exceptions.len() > limit {
        return Err(Failure::ExceptionLimit);
    }
    let mut mask = Vec::new();
    let mut index = 0;
    while index < exceptions.len() {
        let exception = exceptions[index];
        if !valid_ground(arena, exception) {
            return Err(Failure::InvalidException);
        }
        match arena.inspect(exception) {
            Some(Node::Sym(symbol)) => mask.push(symbol),
            Some(Node::App(_, _)) => {}
            _ => return Err(Failure::InvalidException),
        }
        index += 1;
    }
    Ok(mask)
}

/// Check inclusion of the source conjunction in the target outside valid
/// ground exceptions. The limits bound retained exclusion keys and checked
/// exception handles. Invalid terms and resource limits return distinct errors.
pub fn try_except(
    arena: &mut Store,
    sorts: &[Declaration],
    source: &[u32],
    target: &[u32],
    exceptions: &[TermId],
    key_limit: usize,
    exception_limit: usize,
) -> Result<bool, Failure> {
    let left = match intersection(sorts, source, key_limit) {
        Ok(shape) => shape,
        Err(error) => return Err(Failure::Shape(error)),
    };
    let right = match intersection(sorts, target, key_limit) {
        Ok(shape) => shape,
        Err(error) => return Err(Failure::Shape(error)),
    };
    let mask = mask_exceptions(arena, exceptions, exception_limit)?;
    Ok(includes_masked(&left, &right, &mask))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sort_decision::{Case, DefaultCase};

    fn outside(name: u32, excluded: Vec<Key>) -> Declaration {
        Declaration {
            name,
            cases: vec![],
            default: Some(DefaultCase {
                excluded,
                child_sort: None,
            }),
        }
    }

    #[test]
    fn directed_counterexample_disappears_when_its_atom_is_excepted() {
        let sorts = [
            outside(1, vec![]),
            outside(2, vec![(10, 0)]),
            Declaration {
                name: 3,
                cases: vec![Case {
                    constructor: 10,
                    children: vec![],
                }],
                default: None,
            },
        ];
        let mut arena = Store::new();
        let atom = arena.alloc(Node::Sym(10));
        let unrelated = arena.alloc(Node::Sym(11));
        assert_eq!(
            try_except(&mut arena, &sorts, &[1], &[2], &[], 1, 2),
            Ok(false)
        );
        assert_eq!(
            try_except(&mut arena, &sorts, &[2], &[1], &[], 1, 2),
            Ok(true)
        );
        assert_eq!(
            try_except(&mut arena, &sorts, &[3], &[2], &[], 1, 2),
            Ok(false)
        );
        assert_eq!(
            try_except(&mut arena, &sorts, &[3], &[2], &[atom], 1, 2),
            Ok(true)
        );
        assert_eq!(
            try_except(&mut arena, &sorts, &[1], &[2], &[unrelated], 1, 2),
            Ok(false)
        );
        assert_eq!(
            try_except(&mut arena, &sorts, &[1], &[2], &[atom], 1, 2),
            Ok(true)
        );
        let before_refusal = arena.ticks();
        assert_eq!(
            try_except(&mut arena, &sorts, &[1], &[2], &[atom], 1, 0),
            Err(Failure::ExceptionLimit)
        );
        assert_eq!(arena.ticks(), before_refusal);
        assert_eq!(
            try_except(&mut arena, &sorts, &[1], &[2], &[], 0, 2),
            Err(Failure::Shape(ShapeFailure::CapacityLimit))
        );
    }

    #[test]
    fn positive_arity_difference_survives_finite_exceptions_and_rejects_nonground_ones() {
        let sorts = [outside(1, vec![]), outside(2, vec![(10, 1)])];
        let mut arena = Store::new();
        let f = arena.alloc(Node::Sym(10));
        let a = arena.alloc(Node::Sym(11));
        let fa = arena.alloc(Node::App(f, a));
        let ff = arena.alloc(Node::App(f, f));
        let variable = arena.root();
        let fv = arena.alloc(Node::App(f, variable));
        assert_eq!(
            try_except(&mut arena, &sorts, &[1], &[2], &[fa, ff], 1, 2),
            Ok(false)
        );
        assert_eq!(
            try_except(&mut arena, &sorts, &[1], &[2], &[fv], 1, 2),
            Err(Failure::InvalidException)
        );
    }
}
