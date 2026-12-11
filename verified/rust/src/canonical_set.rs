//! Checked sets encoded as ordinary lists of ground keys.

use crate::{
    canonical_map::{
        check_limits, compare, ground, inspect, lookup_rows, operand, rank, Entry, Error, Limits,
        Order,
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
