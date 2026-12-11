//! Checked sets encoded as ordinary lists of ground keys.

use crate::{
    canonical_map::{
        self, check_limits, compare, ground, inspect, lookup_rows, operand, rank, Entry, Error,
        Limits, Order,
    },
    store::{Node, Store, TermId},
};

#[derive(Clone, Copy)]
pub struct Symbols {
    pub nil: u32,
    pub cons: u32,
}

fn check(arena: &Store, ranks: &[u32], symbols: Symbols, limits: Limits) -> Result<(), Error> {
    check_limits(arena, limits)?;
    if symbols.nil == symbols.cons {
        return Err(Error::Malformed);
    }
    rank(ranks, symbols.nil)?;
    rank(ranks, symbols.cons)?;
    Ok(())
}

fn decode_rows(
    arena: &mut Store,
    mut term: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
    fuel: &mut usize,
) -> Result<Vec<Entry>, Error> {
    let mut rows = Vec::new();
    let mut previous = None;
    loop {
        match inspect(arena, term, fuel)? {
            Node::Sym(found) if found == symbols.nil => return Ok(rows),
            Node::App(prefix, tail) => {
                if rows.len() == limits.rows {
                    return Err(Error::CapacityLimit);
                }
                let key = operand(arena, prefix, symbols.cons, fuel)?;
                ground(arena, key, ranks, limits.depth, fuel)?;
                if let Some(last) = previous {
                    if !matches!(
                        compare(arena, last, key, ranks, limits.depth, fuel)?,
                        Order::Less
                    ) {
                        return Err(Error::Malformed);
                    }
                }
                // Mirroring the key lets membership reuse the sorted map lookup.
                rows.push(Entry { key, value: key });
                previous = Some(key);
                term = tail;
            }
            _ => return Err(Error::Malformed),
        }
    }
}

/// Check the canonical set encoding before testing a ground key.
pub fn contains(
    arena: &mut Store,
    term: TermId,
    key: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
) -> Result<bool, Error> {
    check(arena, ranks, symbols, limits)?;
    let mut fuel = limits.ticks;
    let rows = decode_rows(arena, term, ranks, symbols, limits, &mut fuel)?;
    ground(arena, key, ranks, limits.depth, &mut fuel)?;
    match lookup_rows(arena, &rows, key, ranks, limits.depth, &mut fuel)? {
        Some(_) => Ok(true),
        None => Ok(false),
    }
}

fn disjoint_rows(
    arena: &mut Store,
    left: &[Entry],
    right: &[Entry],
    ranks: &[u32],
    depth: usize,
    fuel: &mut usize,
) -> Result<bool, Error> {
    let mut l = 0;
    let mut r = 0;
    while l < left.len() && r < right.len() {
        match compare(arena, left[l].key, right[r].key, ranks, depth, fuel)? {
            Order::Less => l += 1,
            Order::Equal => return Ok(false),
            Order::Greater => r += 1,
        }
    }
    Ok(true)
}

/// Test exact disjointness of two canonical sets by scanning their sorted keys.
pub fn disjoint(
    arena: &mut Store,
    left: TermId,
    right: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
) -> Result<bool, Error> {
    check(arena, ranks, symbols, limits)?;
    let mut fuel = limits.ticks;
    let left = decode_rows(arena, left, ranks, symbols, limits, &mut fuel)?;
    let right = decode_rows(arena, right, ranks, symbols, limits, &mut fuel)?;
    disjoint_rows(arena, &left, &right, ranks, limits.depth, &mut fuel)
}

fn encode_rows(
    arena: &mut Store,
    rows: &[Entry],
    symbols: Symbols,
    fuel: usize,
) -> Result<TermId, Error> {
    if fuel < 2 || rows.len() > (fuel - 2) / 2 {
        return Err(Error::CapacityLimit);
    }
    let cons = arena.alloc(Node::Sym(symbols.cons));
    let mut result = arena.alloc(Node::Sym(symbols.nil));
    let mut remaining = rows.len();
    while remaining != 0 {
        remaining -= 1;
        let prefix = arena.alloc(Node::App(cons, rows[remaining].key));
        result = arena.alloc(Node::App(prefix, result));
    }
    Ok(result)
}

enum MergeMode {
    Union,
    Intersection,
}

fn merge_rows(
    arena: &mut Store,
    left: &[Entry],
    right: &[Entry],
    ranks: &[u32],
    limits: Limits,
    fuel: &mut usize,
    mode: MergeMode,
) -> Result<Vec<Entry>, Error> {
    match mode {
        MergeMode::Union => canonical_map::merge_rows(arena, left, right, ranks, limits, fuel),
        MergeMode::Intersection => {
            canonical_map::intersect_rows(arena, left, right, ranks, limits, fuel)
        }
    }
}

fn merge_source(
    arena: &mut Store,
    left: TermId,
    right: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
    mode: MergeMode,
) -> Result<TermId, Error> {
    check(arena, ranks, symbols, limits)?;
    let mut fuel = limits.ticks;
    let left = decode_rows(arena, left, ranks, symbols, limits, &mut fuel)?;
    let right = decode_rows(arena, right, ranks, symbols, limits, &mut fuel)?;
    let rows = merge_rows(arena, &left, &right, ranks, limits, &mut fuel, mode)?;
    encode_rows(arena, &rows, symbols, fuel)
}

/// Encode the sorted union of two checked ground sets.
pub fn union(
    arena: &mut Store,
    left: TermId,
    right: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
) -> Result<TermId, Error> {
    merge_source(arena, left, right, ranks, symbols, limits, MergeMode::Union)
}

/// Encode the sorted keys shared by two checked ground sets.
pub fn intersection(
    arena: &mut Store,
    left: TermId,
    right: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
) -> Result<TermId, Error> {
    merge_source(
        arena,
        left,
        right,
        ranks,
        symbols,
        limits,
        MergeMode::Intersection,
    )
}

/// A single-key edit to a checked canonical set.
pub enum Edit {
    Insert,
    Delete,
}

fn edit_rows(
    arena: &mut Store,
    rows: &[Entry],
    key: TermId,
    ranks: &[u32],
    limits: Limits,
    fuel: &mut usize,
    operation: Edit,
) -> Result<Vec<Entry>, Error> {
    match operation {
        Edit::Insert => canonical_map::merge_rows(
            arena,
            rows,
            &[Entry { key, value: key }],
            ranks,
            limits,
            fuel,
        ),
        Edit::Delete => canonical_map::delete_rows(arena, rows, key, fuel),
    }
}

/// Apply one edit to a canonical ground set encoded by the source list codec.
pub fn edit(
    arena: &mut Store,
    term: TermId,
    key: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
    operation: Edit,
) -> Result<TermId, Error> {
    check(arena, ranks, symbols, limits)?;
    let mut fuel = limits.ticks;
    let rows = decode_rows(arena, term, ranks, symbols, limits, &mut fuel)?;
    ground(arena, key, ranks, limits.depth, &mut fuel)?;
    let edited = edit_rows(arena, &rows, key, ranks, limits, &mut fuel, operation)?;
    encode_rows(arena, &edited, symbols, fuel)
}

/// Insert a ground key at its canonical position.
pub fn insert(
    arena: &mut Store,
    term: TermId,
    key: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
) -> Result<TermId, Error> {
    edit(arena, term, key, ranks, symbols, limits, Edit::Insert)
}

/// Delete a ground key while retaining the canonical order of the others.
pub fn delete(
    arena: &mut Store,
    term: TermId,
    key: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
) -> Result<TermId, Error> {
    edit(arena, term, key, ranks, symbols, limits, Edit::Delete)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SYMBOLS: Symbols = Symbols { nil: 1, cons: 3 };
    const RANKS: [u32; 4] = [1, 3, 0, 2]; // b, nil, a, cons
    const LIMITS: Limits = Limits {
        rows: 8,
        depth: 20,
        ticks: 1024,
    };

    fn set(arena: &mut Store, keys: &[TermId]) -> TermId {
        let mut tail = arena.alloc(Node::Sym(SYMBOLS.nil));
        let cons = arena.alloc(Node::Sym(SYMBOLS.cons));
        for &key in keys.iter().rev() {
            let prefix = arena.alloc(Node::App(cons, key));
            tail = arena.alloc(Node::App(prefix, tail));
        }
        tail
    }

    #[test]
    fn membership_and_disjointness_use_ground_structural_order() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(2));
        let b = arena.alloc(Node::Sym(0));
        let nested = arena.alloc(Node::App(a, b));
        let left = set(&mut arena, &[a, nested]);
        let right = set(&mut arena, &[b, nested]);
        let only_b = set(&mut arena, &[b]);
        let empty = set(&mut arena, &[]);
        assert_eq!(
            contains(&mut arena, left, nested, &RANKS, SYMBOLS, LIMITS),
            Ok(true)
        );
        assert_eq!(
            contains(&mut arena, left, b, &RANKS, SYMBOLS, LIMITS),
            Ok(false)
        );
        assert_eq!(
            disjoint(&mut arena, left, right, &RANKS, SYMBOLS, LIMITS),
            Ok(false)
        );
        assert_eq!(
            disjoint(&mut arena, left, only_b, &RANKS, SYMBOLS, LIMITS),
            Ok(true)
        );
        assert_eq!(
            disjoint(&mut arena, empty, left, &RANKS, SYMBOLS, LIMITS),
            Ok(true)
        );
    }

    #[test]
    fn only_set_tags_are_required_in_the_symbol_table() {
        let mut arena = Store::new();
        let symbols = Symbols { nil: 0, cons: 1 };
        let ranks = [1, 0];
        let nil = arena.alloc(Node::Sym(symbols.nil));
        let cons = arena.alloc(Node::Sym(symbols.cons));
        let prefix = arena.alloc(Node::App(cons, nil));
        let source = arena.alloc(Node::App(prefix, nil));
        assert_eq!(
            contains(&mut arena, source, nil, &ranks, symbols, LIMITS),
            Ok(true)
        );
    }

    #[test]
    fn set_union_and_intersection_encode_members_without_map_payloads() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(2));
        let b = arena.alloc(Node::Sym(0));
        let nested = arena.alloc(Node::App(a, b));
        let left = set(&mut arena, &[a, nested]);
        let right = set(&mut arena, &[b, nested]);
        let only_b = set(&mut arena, &[b]);
        let merged = union(&mut arena, left, right, &RANKS, SYMBOLS, LIMITS).unwrap();
        let expected = set(&mut arena, &[a, b, nested]);
        assert!(arena.same(merged, expected));
        let common = intersection(&mut arena, left, right, &RANKS, SYMBOLS, LIMITS).unwrap();
        let expected = set(&mut arena, &[nested]);
        assert!(arena.same(common, expected));
        let disjoint = intersection(&mut arena, left, only_b, &RANKS, SYMBOLS, LIMITS).unwrap();
        let empty = set(&mut arena, &[]);
        assert!(arena.same(disjoint, empty));
        assert!(contains(&mut arena, merged, nested, &RANKS, SYMBOLS, LIMITS).unwrap());
        assert!(!contains(&mut arena, common, a, &RANKS, SYMBOLS, LIMITS).unwrap());

        let small = Limits { rows: 2, ..LIMITS };
        assert!(matches!(
            union(&mut arena, left, right, &RANKS, SYMBOLS, small),
            Err(Error::CapacityLimit)
        ));
        assert!(contains(&mut arena, left, a, &RANKS, SYMBOLS, LIMITS).unwrap());
        assert!(contains(&mut arena, right, b, &RANKS, SYMBOLS, LIMITS).unwrap());
    }

    #[test]
    fn set_edits_preserve_canonical_order_and_are_idempotent() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(2));
        let b = arena.alloc(Node::Sym(0));
        let nested = arena.alloc(Node::App(a, b));
        let source = set(&mut arena, &[a, nested]);
        let actual = insert(&mut arena, source, b, &RANKS, SYMBOLS, LIMITS).unwrap();
        let expected = set(&mut arena, &[a, b, nested]);
        assert!(arena.same(actual, expected));

        let full = Limits { rows: 3, ..LIMITS };
        let duplicate = insert(&mut arena, actual, b, &RANKS, SYMBOLS, full).unwrap();
        assert!(arena.same(duplicate, expected));
        let retained = delete(&mut arena, actual, b, &RANKS, SYMBOLS, LIMITS).unwrap();
        assert!(arena.same(retained, source));
        let absent = delete(&mut arena, retained, b, &RANKS, SYMBOLS, LIMITS).unwrap();
        assert!(arena.same(absent, source));

        let too_small = Limits { rows: 2, ..LIMITS };
        assert!(matches!(
            insert(&mut arena, source, b, &RANKS, SYMBOLS, too_small),
            Err(Error::CapacityLimit)
        ));
        assert!(contains(&mut arena, source, nested, &RANKS, SYMBOLS, LIMITS).unwrap());
    }

    #[test]
    fn set_edit_fuel_refusal_precedes_term_allocation() {
        let singleton = || {
            let mut arena = Store::new();
            let key = arena.alloc(Node::Sym(2));
            let source = set(&mut arena, &[key]);
            (arena, key, source)
        };
        let (mut untouched, _, _) = singleton();
        let marker = Node::Sym(999);
        let expected_marker = untouched.alloc(marker);
        let (mut arena, key, source) = singleton();
        let before = arena.ticks();
        let short = Limits { ticks: 8, ..LIMITS };
        assert!(matches!(
            delete(&mut arena, source, key, &RANKS, SYMBOLS, short),
            Err(Error::CapacityLimit)
        ));
        assert_eq!(arena.ticks(), before + 7);
        let actual_marker = arena.alloc(marker);
        assert!(arena.same(actual_marker, expected_marker));

        let before = arena.ticks();
        let exact = Limits { ticks: 9, ..LIMITS };
        let empty = edit(&mut arena, source, key, &RANKS, SYMBOLS, exact, Edit::Delete).unwrap();
        assert_eq!(arena.ticks(), before + 9);
        let expected = set(&mut arena, &[]);
        assert!(arena.same(empty, expected));

        let duplicate = set(&mut arena, &[key, key]);
        assert!(matches!(
            delete(&mut arena, duplicate, key, &RANKS, SYMBOLS, LIMITS),
            Err(Error::Malformed)
        ));
    }

    #[test]
    fn encoder_checks_its_exact_fuel_before_allocating() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(2));
        let rows = [Entry { key: a, value: a }];
        let before = arena.ticks();
        assert!(matches!(
            encode_rows(&mut arena, &rows, SYMBOLS, 3),
            Err(Error::CapacityLimit)
        ));
        assert_eq!(arena.ticks(), before);
        let encoded = encode_rows(&mut arena, &rows, SYMBOLS, 4).unwrap();
        assert_eq!(arena.ticks(), before + 4);
        let expected = set(&mut arena, &[a]);
        assert!(arena.same(encoded, expected));
    }

    #[test]
    fn rejects_malformed_sets_and_distinguishes_capacity() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(2));
        let b = arena.alloc(Node::Sym(0));
        let root = arena.root();
        let duplicate = set(&mut arena, &[a, a]);
        let descending = set(&mut arena, &[b, a]);
        let variable = set(&mut arena, &[root]);
        let internal_nil = arena.alloc(Node::Nil);
        for malformed in [duplicate, descending, variable, internal_nil] {
            assert_eq!(
                contains(&mut arena, malformed, a, &RANKS, SYMBOLS, LIMITS),
                Err(Error::Malformed)
            );
        }
        let single = set(&mut arena, &[a]);
        let limits = Limits { rows: 0, ..LIMITS };
        assert_eq!(
            contains(&mut arena, single, a, &RANKS, SYMBOLS, limits),
            Err(Error::CapacityLimit)
        );
        let limits = Limits { ticks: 1, ..LIMITS };
        assert_eq!(
            disjoint(&mut arena, single, single, &RANKS, SYMBOLS, limits),
            Err(Error::CapacityLimit)
        );
    }
}
