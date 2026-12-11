//! Decide ground source sorts and disequality in declaration order.

#[cfg(feature = "legacy-adapters")]
use crate::{
    finite_plan::ground,
    store::{Node, Store, Tbl, TermId},
};

pub struct Case {
    pub constructor: u32,
    pub children: Vec<Option<u32>>,
}

pub struct DefaultCase {
    pub excluded: Vec<(u32, usize)>,
    pub child_sort: Option<u32>,
}

pub struct Declaration {
    pub name: u32,
    pub cases: Vec<Case>,
    pub default: Option<DefaultCase>,
}

#[cfg(feature = "legacy-adapters")]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum GroundDecision {
    Decided(bool),
    InvalidTerm,
}

// Copying the spine's child identifiers does not expand its subtrees.
#[cfg(feature = "legacy-adapters")]
fn spine(arena: &mut Store, mut term: TermId) -> Option<(u32, Vec<TermId>)> {
    let mut reversed = Vec::new();
    loop {
        match arena.read(term) {
            Node::App(head, tail) => {
                reversed.push(tail);
                term = head;
            }
            Node::Sym(symbol) => return Some((symbol, reversed)),
            Node::V0 | Node::VL(_) | Node::VR(_) | Node::Nil => return None,
        }
    }
}

#[cfg(feature = "legacy-adapters")]
pub(crate) fn declaration(sorts: &[Declaration], name: u32) -> Option<&Declaration> {
    let mut index = 0;
    while index < sorts.len() {
        if sorts[index].name == name {
            return Some(&sorts[index]);
        }
        index += 1;
    }
    None
}

#[cfg(feature = "legacy-adapters")]
pub(crate) fn case_of(cases: &[Case], constructor: u32, arity: usize) -> Option<&Case> {
    let mut index = 0;
    while index < cases.len() {
        let explicit = &cases[index];
        if explicit.constructor == constructor && explicit.children.len() == arity {
            return Some(explicit);
        }
        index += 1;
    }
    None
}

#[cfg(feature = "legacy-adapters")]
pub(crate) fn is_excluded(keys: &[(u32, usize)], constructor: u32, arity: usize) -> bool {
    let mut index = 0;
    while index < keys.len() {
        let key = keys[index];
        if key.0 == constructor && key.1 == arity {
            return true;
        }
        index += 1;
    }
    false
}

#[cfg(feature = "legacy-adapters")]
fn default_children(
    arena: &mut Store,
    sorts: &[Declaration],
    reversed: &[TermId],
    name: u32,
    remaining: usize,
) -> bool {
    if remaining == 0 {
        return true;
    }
    let next = remaining - 1;
    member(arena, sorts, name, reversed[next])
        && default_children(arena, sorts, reversed, name, next)
}

#[cfg(feature = "legacy-adapters")]
fn check_requirement(
    arena: &mut Store,
    sorts: &[Declaration],
    required: Option<u32>,
    term: TermId,
) -> bool {
    match required {
        None => true,
        Some(name) => member(arena, sorts, name, term),
    }
}

#[cfg(feature = "legacy-adapters")]
fn explicit_children(
    arena: &mut Store,
    sorts: &[Declaration],
    reversed: &[TermId],
    required: &[Option<u32>],
    child: usize,
) -> bool {
    let arity = reversed.len();
    if child >= arity {
        return true;
    }
    check_requirement(arena, sorts, required[child], reversed[arity - 1 - child])
        && explicit_children(arena, sorts, reversed, required, child + 1)
}

#[cfg(feature = "legacy-adapters")]
fn member(arena: &mut Store, sorts: &[Declaration], name: u32, term: TermId) -> bool {
    let Some(decl) = declaration(sorts, name) else {
        return false;
    };
    let Some((constructor, reversed)) = spine(arena, term) else {
        return false;
    };
    let arity = reversed.len();
    if let Some(explicit) = case_of(&decl.cases, constructor, arity) {
        return explicit_children(arena, sorts, &reversed, &explicit.children, 0);
    }
    let Some(default) = &decl.default else {
        return false;
    };
    if is_excluded(&default.excluded, constructor, arity) {
        return false;
    }
    match default.child_sort {
        None => true,
        Some(required) => default_children(arena, sorts, &reversed, required, arity),
    }
}

#[cfg(feature = "legacy-adapters")]
pub(crate) fn valid_ground(arena: &mut Store, term: TermId) -> bool {
    if arena.inspect(term).is_none() {
        return false;
    }
    arena.clear(Tbl::A);
    ground(arena, term)
}

#[cfg(feature = "legacy-adapters")]
pub fn contains(
    arena: &mut Store,
    sorts: &[Declaration],
    name: u32,
    term: TermId,
) -> GroundDecision {
    if !valid_ground(arena, term) {
        return GroundDecision::InvalidTerm;
    }
    GroundDecision::Decided(member(arena, sorts, name, term))
}

/// A unary constructor names a sort. A binary constructor has a meaning
/// only when its code is the designated source disequality symbol.
#[cfg(feature = "legacy-adapters")]
pub fn holds(
    arena: &mut Store,
    sorts: &[Declaration],
    ne_symbol: u32,
    constraint: TermId,
) -> GroundDecision {
    if !valid_ground(arena, constraint) {
        return GroundDecision::InvalidTerm;
    }
    let Node::App(head, right) = arena.read(constraint) else {
        return GroundDecision::Decided(false);
    };
    match arena.read(head) {
        Node::Sym(name) => GroundDecision::Decided(member(arena, sorts, name, right)),
        Node::App(operator, left) => match arena.read(operator) {
            Node::Sym(name) if name == ne_symbol => {
                GroundDecision::Decided(!arena.same(left, right))
            }
            _ => GroundDecision::Decided(false),
        },
        _ => GroundDecision::Decided(false),
    }
}

#[cfg(all(test, feature = "legacy-adapters"))]
mod tests {
    use super::*;

    #[test]
    fn rejects_before_a_later_duplicate_and_checks_children_in_source_order() {
        let mut arena = Store::new();
        let f = arena.alloc(Node::Sym(0));
        let x = arena.alloc(Node::Sym(1));
        let y = arena.alloc(Node::Sym(2));
        let fx = arena.alloc(Node::App(f, x));
        let fy = arena.alloc(Node::App(f, y));
        let fxy = arena.alloc(Node::App(fx, y));
        let fyx = arena.alloc(Node::App(fy, x));
        let declarations = [
            Declaration {
                name: 10,
                cases: vec![
                    Case {
                        constructor: 0,
                        children: vec![Some(11), Some(12)],
                    },
                    Case {
                        constructor: 0,
                        children: vec![None, None],
                    },
                ],
                default: Some(DefaultCase {
                    excluded: vec![(0, 1)],
                    child_sort: None,
                }),
            },
            Declaration {
                name: 11,
                cases: vec![Case {
                    constructor: 1,
                    children: vec![],
                }],
                default: None,
            },
            Declaration {
                name: 12,
                cases: vec![Case {
                    constructor: 2,
                    children: vec![],
                }],
                default: None,
            },
            Declaration {
                name: 10,
                cases: vec![],
                default: Some(DefaultCase {
                    excluded: vec![],
                    child_sort: None,
                }),
            },
        ];
        assert_eq!(
            contains(&mut arena, &declarations, 10, fxy),
            GroundDecision::Decided(true)
        );
        assert_eq!(
            contains(&mut arena, &declarations, 10, fyx),
            GroundDecision::Decided(false)
        );
        assert_eq!(
            contains(&mut arena, &declarations, 10, fx),
            GroundDecision::Decided(false)
        );
        assert_eq!(
            contains(&mut arena, &declarations, 10, y),
            GroundDecision::Decided(true)
        );
        assert_eq!(
            contains(&mut arena, &declarations, 13, y),
            GroundDecision::Decided(false)
        );
    }

    #[test]
    fn interprets_disequality_and_recurses_into_smaller_children() {
        let mut arena = Store::new();
        let atom = arena.alloc(Node::Sym(0));
        let successor = arena.alloc(Node::Sym(1));
        let s1 = arena.alloc(Node::App(successor, atom));
        let s2 = arena.alloc(Node::App(successor, s1));
        let ne = arena.alloc(Node::Sym(2));
        let ne_atom = arena.alloc(Node::App(ne, atom));
        let unequal = arena.alloc(Node::App(ne_atom, s1));
        let equal = arena.alloc(Node::App(ne_atom, atom));
        let declarations = [Declaration {
            name: 7,
            cases: vec![
                Case {
                    constructor: 0,
                    children: vec![],
                },
                Case {
                    constructor: 1,
                    children: vec![Some(7)],
                },
            ],
            default: None,
        }];
        assert_eq!(
            contains(&mut arena, &declarations, 7, s2),
            GroundDecision::Decided(true)
        );
        assert_eq!(
            contains(&mut arena, &declarations, 7, ne),
            GroundDecision::Decided(false)
        );
        assert_eq!(
            holds(&mut arena, &declarations, 2, unequal),
            GroundDecision::Decided(true)
        );
        assert_eq!(
            holds(&mut arena, &declarations, 2, equal),
            GroundDecision::Decided(false)
        );
        let variable = arena.root();
        assert_eq!(
            holds(&mut arena, &declarations, 2, variable),
            GroundDecision::InvalidTerm
        );
    }
}
