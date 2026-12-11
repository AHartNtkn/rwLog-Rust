//! Check exact dependency reuse across immutable program snapshots.

use crate::{
    eval::Expr,
    sort_decision::{Case, Declaration, DefaultCase},
    store::Store,
};

pub struct Revision<'a> {
    pub definitions: &'a [Expr],
    pub sorts: &'a [Declaration],
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Reuse {
    /// Dense indices compared, in discovery order, with duplicates removed.
    Reusable(Vec<usize>),
    ChangedSorts,
    ChangedDefinition(usize),
    CapacityLimit,
}

const MAX_NAMES: usize = isize::MAX as usize / (usize::BITS as usize / 8);

fn same_requirement(left: Option<u32>, right: Option<u32>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => a == b,
        _ => false,
    }
}

fn same_children(left: &[Option<u32>], right: &[Option<u32>]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut index = 0;
    while index < left.len() {
        if !same_requirement(left[index], right[index]) {
            return false;
        }
        index += 1;
    }
    true
}

fn same_cases(left: &[Case], right: &[Case]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut index = 0;
    while index < left.len() {
        let a = &left[index];
        let b = &right[index];
        if a.constructor != b.constructor || !same_children(&a.children, &b.children) {
            return false;
        }
        index += 1;
    }
    true
}

fn same_exclusions(left: &[(u32, usize)], right: &[(u32, usize)]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut index = 0;
    while index < left.len() {
        let (a, an) = left[index];
        let (b, bn) = right[index];
        if a != b || an != bn {
            return false;
        }
        index += 1;
    }
    true
}

fn same_default(left: &Option<DefaultCase>, right: &Option<DefaultCase>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(a), Some(b)) => {
            same_requirement(a.child_sort, b.child_sort)
                && same_exclusions(&a.excluded, &b.excluded)
        }
        _ => false,
    }
}

fn same_sorts(left: &[Declaration], right: &[Declaration]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut index = 0;
    while index < left.len() {
        let a = &left[index];
        let b = &right[index];
        if a.name != b.name
            || !same_cases(&a.cases, &b.cases)
            || !same_default(&a.default, &b.default)
        {
            return false;
        }
        index += 1;
    }
    true
}

pub(crate) fn same_expr(arena: &mut Store, left: &Expr, right: &Expr) -> bool {
    match (left, right) {
        (Expr::Zero, Expr::Zero) => true,
        (Expr::Span(a), Expr::Span(b)) => {
            arena.same(a.l, b.l) && arena.same(a.r, b.r) && arena.same(a.c, b.c)
        }
        (Expr::Call(a), Expr::Call(b)) => a == b,
        (Expr::Conv(a), Expr::Conv(b)) => same_expr(arena, a, b),
        (Expr::Or(a, b), Expr::Or(c, d))
        | (Expr::Seq(a, b), Expr::Seq(c, d))
        | (Expr::And(a, b), Expr::And(c, d)) => same_expr(arena, a, c) && same_expr(arena, b, d),
        _ => false,
    }
}

fn same_body(arena: &mut Store, left: &[Expr], right: &[Expr], name: usize) -> bool {
    let zero = Expr::Zero;
    let a = if name < left.len() {
        &left[name]
    } else {
        &zero
    };
    let b = if name < right.len() {
        &right[name]
    } else {
        &zero
    };
    same_expr(arena, a, b)
}

fn mark_calls(expression: &Expr, seen: &mut [bool], work: &mut Vec<usize>) {
    match expression {
        Expr::Call(name) => {
            if *name < seen.len() && !seen[*name] {
                seen[*name] = true;
                work.push(*name);
            }
        }
        Expr::Or(a, b) | Expr::Seq(a, b) | Expr::And(a, b) => {
            mark_calls(a, seen, work);
            mark_calls(b, seen, work);
        }
        Expr::Conv(a) => mark_calls(a, seen, work),
        Expr::Zero | Expr::Span(_) => {}
    }
}

fn empty_seen(width: usize) -> Vec<bool> {
    let mut seen = Vec::new();
    while seen.len() < width {
        seen.push(false);
    }
    seen
}

/// Check the same query against two revisions with a shared dense name and
/// symbol encoding. Their span handles must refer to the supplied arena.
/// Missing definitions denote zero. Only handle comparisons spend arena
/// ticks; the arena's nodes and tables and both snapshots stay unchanged.
pub fn check_reuse(
    arena: &mut Store,
    previous: Revision<'_>,
    current: Revision<'_>,
    query: &Expr,
    name_capacity: usize,
) -> Reuse {
    let width = if previous.definitions.len() < current.definitions.len() {
        current.definitions.len()
    } else {
        previous.definitions.len()
    };
    if width > name_capacity || width > MAX_NAMES {
        return Reuse::CapacityLimit;
    }
    if !same_sorts(previous.sorts, current.sorts) {
        return Reuse::ChangedSorts;
    }
    let mut work = Vec::new();
    let mut seen = empty_seen(width);
    mark_calls(query, &mut seen, &mut work);
    let mut cursor = 0;
    while cursor < work.len() {
        let name = work[cursor];
        if !same_body(arena, previous.definitions, current.definitions, name) {
            return Reuse::ChangedDefinition(name);
        }
        if name < previous.definitions.len() {
            mark_calls(&previous.definitions[name], &mut seen, &mut work);
        }
        cursor += 1;
    }
    Reuse::Reusable(work)
}

#[cfg(test)]
mod tests {
    use super::{check_reuse, Reuse, Revision};
    use crate::{
        eval::Expr,
        sort_decision::{Case, Declaration, DefaultCase},
        span::Span,
        store::{Node, Store, TermId},
    };

    fn identity(term: TermId, nil: TermId) -> Expr {
        Expr::Span(Span {
            l: term,
            r: term,
            c: nil,
        })
    }

    fn cycle(seed: Expr, independent: Expr) -> [Expr; 4] {
        [
            Expr::Or(Box::new(Expr::Call(1)), Box::new(Expr::Call(2))),
            Expr::Call(0),
            seed,
            independent,
        ]
    }

    fn plain(definitions: &[Expr]) -> Revision<'_> {
        Revision {
            definitions,
            sorts: &[],
        }
    }

    #[test]
    fn deleting_the_actual_seed_invalidates_the_reachable_cycle() {
        let mut arena = Store::new();
        let z = arena.alloc(Node::Sym(1));
        let w = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let seeded = cycle(identity(z, nil), Expr::Zero);
        let deleted = cycle(Expr::Zero, Expr::Zero);
        let replaced = cycle(identity(w, nil), Expr::Zero);
        assert_eq!(
            check_reuse(
                &mut arena,
                plain(&seeded),
                plain(&deleted),
                &Expr::Call(1),
                4
            ),
            Reuse::ChangedDefinition(2),
        );
        assert_eq!(
            check_reuse(
                &mut arena,
                plain(&deleted),
                plain(&seeded),
                &Expr::Call(0),
                4
            ),
            Reuse::ChangedDefinition(2),
        );
        assert_eq!(
            check_reuse(
                &mut arena,
                plain(&seeded),
                plain(&replaced),
                &Expr::Call(1),
                4
            ),
            Reuse::ChangedDefinition(2),
        );
    }

    #[test]
    fn unrelated_changes_reuse_only_the_checked_reachable_indices() {
        let mut arena = Store::new();
        let z = arena.alloc(Node::Sym(1));
        let u = arena.alloc(Node::Sym(2));
        let nil = arena.alloc(Node::Nil);
        let before = cycle(identity(z, nil), identity(u, nil));
        let after = cycle(identity(z, nil), Expr::Conv(Box::new(identity(u, nil))));
        assert_eq!(
            check_reuse(&mut arena, plain(&before), plain(&after), &Expr::Call(0), 4),
            Reuse::Reusable(vec![0, 1, 2]),
        );
        assert_eq!(
            check_reuse(&mut arena, plain(&before), plain(&after), &Expr::Call(3), 4),
            Reuse::ChangedDefinition(3),
        );
        assert_eq!(
            check_reuse(&mut arena, plain(&before), plain(&after), &Expr::Call(0), 3),
            Reuse::CapacityLimit,
        );
    }

    #[test]
    fn compares_missing_definitions_against_zero() {
        let mut arena = Store::new();
        let z = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let added = [Expr::Call(1), identity(z, nil)];
        let before = [Expr::Call(1)];
        let zero = [Expr::Call(1), Expr::Zero];
        assert_eq!(
            check_reuse(&mut arena, plain(&before), plain(&added), &Expr::Call(0), 2),
            Reuse::ChangedDefinition(1),
        );
        assert_eq!(
            check_reuse(&mut arena, plain(&before), plain(&zero), &Expr::Call(0), 2),
            Reuse::Reusable(vec![0, 1]),
        );
        assert_eq!(
            check_reuse(
                &mut arena,
                plain(&before),
                plain(&added),
                &Expr::Call(usize::MAX),
                2
            ),
            Reuse::Reusable(vec![]),
        );
    }

    fn declaration(name: u32, child: Option<u32>) -> Declaration {
        Declaration {
            name,
            cases: vec![Case {
                constructor: 1,
                children: vec![None, child],
            }],
            default: Some(DefaultCase {
                excluded: vec![(2, 1)],
                child_sort: child,
            }),
        }
    }

    #[test]
    fn checks_full_sort_tables_including_order_and_nested_components() {
        let mut arena = Store::new();
        let defs = [Expr::Zero];
        let original = [declaration(3, Some(4)), declaration(4, None)];
        let equal = [declaration(3, Some(4)), declaration(4, None)];
        let reordered = [declaration(4, None), declaration(3, Some(4))];
        let changed = [declaration(3, None), declaration(4, None)];
        for sorts in [&reordered, &changed] {
            let initial = arena.ticks();
            assert_eq!(
                check_reuse(
                    &mut arena,
                    Revision {
                        definitions: &defs,
                        sorts: &original
                    },
                    Revision {
                        definitions: &defs,
                        sorts
                    },
                    &Expr::Call(0),
                    1,
                ),
                Reuse::ChangedSorts,
            );
            assert_eq!(arena.ticks(), initial);
        }
        assert_eq!(
            check_reuse(
                &mut arena,
                Revision {
                    definitions: &defs,
                    sorts: &original
                },
                Revision {
                    definitions: &defs,
                    sorts: &equal
                },
                &Expr::Call(0),
                1,
            ),
            Reuse::Reusable(vec![0]),
        );
    }
}
