//! Exact shapes for a fragment of ordered source sort declarations.

use crate::sort_decision::{case_of, declaration, is_excluded, Case, Declaration};

pub type Key = (u32, usize);

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Shape {
    Empty,
    Singleton(u32),
    Outside(Vec<Key>),
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Failure {
    Unsupported,
    CapacityLimit,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Cardinality {
    Empty,
    Singleton(u32),
    Infinite,
}

fn unrestricted_children(children: &[Option<u32>]) -> bool {
    let mut index = 0;
    while index < children.len() {
        if children[index].is_some() {
            return false;
        }
        index += 1;
    }
    true
}

fn unrestricted(cases: &[Case]) -> bool {
    let mut index = 0;
    while index < cases.len() {
        if !unrestricted_children(&cases[index].children) {
            return false;
        }
        index += 1;
    }
    true
}

fn classify_finite(cases: &[Case]) -> Result<Shape, Failure> {
    if cases.is_empty() {
        return Ok(Shape::Empty);
    }
    let constructor = cases[0].constructor;
    let mut index = 0;
    while index < cases.len() {
        let row = &cases[index];
        if row.constructor != constructor || !row.children.is_empty() {
            return Err(Failure::Unsupported);
        }
        index += 1;
    }
    Ok(Shape::Singleton(constructor))
}

fn active_exclusions(
    cases: &[Case],
    excluded: &[Key],
    key_limit: usize,
) -> Result<Vec<Key>, Failure> {
    let mut active = Vec::new();
    let mut index = 0;
    while index < excluded.len() {
        let key = excluded[index];
        match case_of(cases, key.0, key.1) {
            Some(_) => {}
            None => {
                if active.len() == key_limit {
                    return Err(Failure::CapacityLimit);
                }
                active.push(key);
            }
        }
        index += 1;
    }
    Ok(active)
}

/// Recognize one declaration. An explicit unrestricted case overrides the
/// matching default exclusion. Defaults with child requirements are unsupported.
pub fn classify(decl: &Declaration, key_limit: usize) -> Result<Shape, Failure> {
    match &decl.default {
        None => classify_finite(&decl.cases),
        Some(default) => {
            if default.child_sort.is_some() || !unrestricted(&decl.cases) {
                return Err(Failure::Unsupported);
            }
            let excluded = active_exclusions(&decl.cases, &default.excluded, key_limit)?;
            Ok(Shape::Outside(excluded))
        }
    }
}

/// The first declaration wins. Undeclared names denote the empty language.
pub fn classify_name(sorts: &[Declaration], name: u32, key_limit: usize) -> Result<Shape, Failure> {
    match declaration(sorts, name) {
        None => Ok(Shape::Empty),
        Some(decl) => classify(decl, key_limit),
    }
}

fn append_exclusions(
    mut left: Vec<Key>,
    right: &[Key],
    key_limit: usize,
) -> Result<Vec<Key>, Failure> {
    if left.len() > key_limit || right.len() > key_limit - left.len() {
        return Err(Failure::CapacityLimit);
    }
    let mut index = 0;
    while index < right.len() {
        left.push(right[index]);
        index += 1;
    }
    Ok(left)
}

fn intersect(left: Shape, right: Shape, key_limit: usize) -> Result<Shape, Failure> {
    match (left, right) {
        (Shape::Empty, _) | (_, Shape::Empty) => Ok(Shape::Empty),
        (Shape::Singleton(left), Shape::Singleton(right)) => {
            if left == right {
                Ok(Shape::Singleton(left))
            } else {
                Ok(Shape::Empty)
            }
        }
        (Shape::Outside(excluded), Shape::Singleton(symbol))
        | (Shape::Singleton(symbol), Shape::Outside(excluded)) => {
            if is_excluded(&excluded, symbol, 0) {
                Ok(Shape::Empty)
            } else {
                Ok(Shape::Singleton(symbol))
            }
        }
        (Shape::Outside(left), Shape::Outside(right)) => {
            let excluded = append_exclusions(left, &right, key_limit)?;
            Ok(Shape::Outside(excluded))
        }
    }
}

/// Classify a conjunction using only its named declarations. The budget
/// bounds the number of keys held by each exclusion list.
pub fn intersection(
    sorts: &[Declaration],
    names: &[u32],
    key_limit: usize,
) -> Result<Shape, Failure> {
    let mut current = Shape::Outside(Vec::new());
    let mut index = 0;
    while index < names.len() {
        let shape = classify_name(sorts, names[index], key_limit)?;
        current = intersect(current, shape, key_limit)?;
        index += 1;
    }
    Ok(current)
}

fn excludes_all(source: &[Key], target: &[Key]) -> bool {
    let mut index = 0;
    while index < target.len() {
        let key = target[index];
        if !is_excluded(source, key.0, key.1) {
            return false;
        }
        index += 1;
    }
    true
}

pub fn includes(left: &Shape, right: &Shape) -> bool {
    match (left, right) {
        (Shape::Empty, _) => true,
        (Shape::Singleton(_), Shape::Empty) => false,
        (Shape::Singleton(a), Shape::Singleton(b)) => *a == *b,
        (Shape::Singleton(atom), Shape::Outside(excluded)) => !is_excluded(excluded, *atom, 0),
        (Shape::Outside(_), Shape::Empty) | (Shape::Outside(_), Shape::Singleton(_)) => false,
        (Shape::Outside(source), Shape::Outside(target)) => excludes_all(source, target),
    }
}

/// Decide ordinary source-sort inclusion on an exact recognized conjunction.
pub fn inclusion(
    sorts: &[Declaration],
    source: &[u32],
    target: &[u32],
    key_limit: usize,
) -> Result<bool, Failure> {
    let left = intersection(sorts, source, key_limit)?;
    let right = intersection(sorts, target, key_limit)?;
    Ok(includes(&left, &right))
}

pub fn cardinality(
    sorts: &[Declaration],
    names: &[u32],
    key_limit: usize,
) -> Result<Cardinality, Failure> {
    match intersection(sorts, names, key_limit)? {
        Shape::Empty => Ok(Cardinality::Empty),
        Shape::Singleton(symbol) => Ok(Cardinality::Singleton(symbol)),
        Shape::Outside(_) => Ok(Cardinality::Infinite),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sort_decision::DefaultCase;

    fn row(constructor: u32, children: Vec<Option<u32>>) -> Case {
        Case {
            constructor,
            children,
        }
    }

    fn outside(name: u32, cases: Vec<Case>, excluded: Vec<Key>) -> Declaration {
        Declaration {
            name,
            cases,
            default: Some(DefaultCase {
                excluded,
                child_sort: None,
            }),
        }
    }

    fn finite(name: u32, cases: Vec<Case>) -> Declaration {
        Declaration {
            name,
            cases,
            default: None,
        }
    }

    #[test]
    fn first_declaration_and_explicit_case_restore_default_exclusions() {
        let sorts = [
            outside(
                5,
                vec![row(3, vec![None]), row(3, vec![])],
                vec![(3, 1), (3, 0), (3, 2)],
            ),
            finite(5, vec![row(4, vec![Some(88)])]),
            finite(6, vec![row(3, vec![]), row(3, vec![])]),
        ];
        assert_eq!(
            classify_name(&sorts, 5, 1),
            Ok(Shape::Outside(vec![(3, 2)]))
        );
        assert_eq!(classify_name(&sorts, 99, 0), Ok(Shape::Empty));
        assert_eq!(intersection(&sorts, &[5, 6], 1), Ok(Shape::Singleton(3)));
        assert_eq!(
            cardinality(&sorts, &[5, 6], 1),
            Ok(Cardinality::Singleton(3))
        );
        assert_eq!(inclusion(&sorts, &[6], &[5], 1), Ok(true));
        assert_eq!(inclusion(&sorts, &[5], &[6], 1), Ok(false));
    }

    #[test]
    fn conjunction_excludes_the_union_of_root_keys() {
        let sorts = [
            outside(1, vec![], vec![(10, 0), (10, 1)]),
            outside(2, vec![], vec![(20, 0)]),
            finite(3, vec![row(20, vec![])]),
        ];
        assert_eq!(
            intersection(&sorts, &[1, 2], 3),
            Ok(Shape::Outside(vec![(10, 0), (10, 1), (20, 0)]))
        );
        assert_eq!(inclusion(&sorts, &[1, 2], &[1], 3), Ok(true));
        assert_eq!(inclusion(&sorts, &[1], &[1, 2], 3), Ok(false));
        assert_eq!(cardinality(&sorts, &[1, 2], 3), Ok(Cardinality::Infinite));
        assert_eq!(cardinality(&sorts, &[2, 3], 3), Ok(Cardinality::Empty));
        assert_eq!(cardinality(&sorts, &[], 0), Ok(Cardinality::Infinite));
        assert_eq!(
            intersection(&sorts, &[1, 2], 2),
            Err(Failure::CapacityLimit)
        );
    }

    #[test]
    fn nonmatching_shapes_are_unsupported_even_after_an_empty_sort() {
        let sorts = [
            finite(1, vec![row(10, vec![]), row(11, vec![])]),
            outside(2, vec![row(10, vec![Some(1)])], vec![]),
            Declaration {
                name: 3,
                cases: vec![],
                default: Some(DefaultCase {
                    excluded: vec![],
                    child_sort: Some(1),
                }),
            },
        ];
        assert_eq!(classify_name(&sorts, 1, 2), Err(Failure::Unsupported));
        assert_eq!(classify_name(&sorts, 2, 2), Err(Failure::Unsupported));
        assert_eq!(classify_name(&sorts, 3, 2), Err(Failure::Unsupported));
        assert_eq!(intersection(&sorts, &[88, 1], 2), Err(Failure::Unsupported));
    }
}
