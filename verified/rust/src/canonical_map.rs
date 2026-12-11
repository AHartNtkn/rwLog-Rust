//! Checked source maps over ground arena terms.
//!
//! `ranks[handle]` describes the lexical order of the corresponding source
//! symbol string in an immutable symbol table. The order can differ from the
//! order in which handles were allocated. `Symbols` identifies the ordinary
//! `nil`, `cons`, and `pair` constructors in the same table.

use crate::store::{Node, Store, TermId};

#[derive(Clone, Copy)]
pub struct Symbols {
    pub nil: u32,
    pub cons: u32,
    pub pair: u32,
}

#[derive(Clone, Copy)]
pub struct Limits {
    pub rows: usize,
    pub depth: usize,
    pub ticks: usize,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Error {
    Malformed,
    UnmappedSymbol,
    CapacityLimit,
}

#[derive(Clone, Copy)]
pub struct Entry {
    pub key: TermId,
    pub value: TermId,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub(crate) enum Order {
    Less,
    Equal,
    Greater,
}

const WORD_BYTES: usize = usize::BITS as usize / 8;
const MAX_ROWS: usize = isize::MAX as usize / (4 * WORD_BYTES);
const MAX_DEPTH: usize = 128;
const MAX_TICKS: u64 = ((usize::MAX - 100) / 40) as u64;

pub(crate) fn rank(ranks: &[u32], symbol: u32) -> Result<u32, Error> {
    let index = symbol as usize;
    if index < ranks.len() {
        Ok(ranks[index])
    } else {
        Err(Error::UnmappedSymbol)
    }
}

pub(crate) fn check_limits(arena: &Store, limits: Limits) -> Result<(), Error> {
    let spent = arena.ticks();
    if limits.rows > MAX_ROWS || limits.depth > MAX_DEPTH || spent > MAX_TICKS {
        return Err(Error::CapacityLimit);
    }
    if limits.ticks as u64 > MAX_TICKS - spent {
        return Err(Error::CapacityLimit);
    }
    Ok(())
}

fn check(arena: &Store, ranks: &[u32], symbols: Symbols, limits: Limits) -> Result<(), Error> {
    check_limits(arena, limits)?;
    if symbols.nil == symbols.cons || symbols.nil == symbols.pair || symbols.cons == symbols.pair {
        return Err(Error::Malformed);
    }
    rank(ranks, symbols.nil)?;
    rank(ranks, symbols.cons)?;
    rank(ranks, symbols.pair)?;
    Ok(())
}

pub(crate) fn inspect(arena: &mut Store, term: TermId, fuel: &mut usize) -> Result<Node, Error> {
    if *fuel == 0 {
        return Err(Error::CapacityLimit);
    }
    *fuel -= 1;
    match arena.inspect(term) {
        Some(node) => Ok(node),
        None => Err(Error::Malformed),
    }
}

pub(crate) fn ground(
    arena: &mut Store,
    term: TermId,
    ranks: &[u32],
    depth: usize,
    fuel: &mut usize,
) -> Result<(), Error> {
    if depth == 0 {
        return Err(Error::CapacityLimit);
    }
    match inspect(arena, term, fuel)? {
        Node::Sym(symbol) => {
            rank(ranks, symbol)?;
            Ok(())
        }
        Node::App(head, tail) => {
            ground(arena, head, ranks, depth - 1, fuel)?;
            ground(arena, tail, ranks, depth - 1, fuel)
        }
        _ => Err(Error::Malformed),
    }
}

fn compare_rank(left: u32, right: u32) -> Order {
    if left < right {
        Order::Less
    } else if left == right {
        Order::Equal
    } else {
        Order::Greater
    }
}

pub(crate) fn compare(
    arena: &mut Store,
    left: TermId,
    right: TermId,
    ranks: &[u32],
    depth: usize,
    fuel: &mut usize,
) -> Result<Order, Error> {
    if depth == 0 {
        return Err(Error::CapacityLimit);
    }
    let left = inspect(arena, left, fuel)?;
    let right = inspect(arena, right, fuel)?;
    match (left, right) {
        (Node::Sym(a), Node::Sym(b)) => Ok(compare_rank(rank(ranks, a)?, rank(ranks, b)?)),
        (Node::Sym(_), Node::App(_, _)) => Ok(Order::Less),
        (Node::App(_, _), Node::Sym(_)) => Ok(Order::Greater),
        (Node::App(a, b), Node::App(c, d)) => match compare(arena, a, c, ranks, depth - 1, fuel)? {
            Order::Equal => compare(arena, b, d, ranks, depth - 1, fuel),
            other => Ok(other),
        },
        _ => Err(Error::Malformed),
    }
}

pub(crate) fn operand(
    arena: &mut Store,
    prefix: TermId,
    expected: u32,
    fuel: &mut usize,
) -> Result<TermId, Error> {
    let Node::App(head, first) = inspect(arena, prefix, fuel)? else {
        return Err(Error::Malformed);
    };
    match inspect(arena, head, fuel)? {
        Node::Sym(found) if found == expected => Ok(first),
        _ => Err(Error::Malformed),
    }
}

fn decode_entry(
    arena: &mut Store,
    prefix: TermId,
    ranks: &[u32],
    symbols: Symbols,
    depth: usize,
    fuel: &mut usize,
) -> Result<Entry, Error> {
    let pair = operand(arena, prefix, symbols.cons, fuel)?;
    let Node::App(pair_prefix, value) = inspect(arena, pair, fuel)? else {
        return Err(Error::Malformed);
    };
    let key = operand(arena, pair_prefix, symbols.pair, fuel)?;
    ground(arena, key, ranks, depth, fuel)?;
    ground(arena, value, ranks, depth, fuel)?;
    Ok(Entry { key, value })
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
                let row = decode_entry(arena, prefix, ranks, symbols, limits.depth, fuel)?;
                if let Some(last) = previous {
                    if !matches!(
                        compare(arena, last, row.key, ranks, limits.depth, fuel)?,
                        Order::Less
                    ) {
                        return Err(Error::Malformed);
                    }
                }
                rows.push(row);
                previous = Some(row.key);
                term = tail;
            }
            _ => return Err(Error::Malformed),
        }
    }
}

/// Check an ordinary source map. `ranks` maps symbol handles to their
/// ranks in the immutable source symbol order.
pub fn decode(
    arena: &mut Store,
    term: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
) -> Result<Vec<Entry>, Error> {
    check(arena, ranks, symbols, limits)?;
    let mut fuel = limits.ticks;
    decode_rows(arena, term, ranks, symbols, limits, &mut fuel)
}

pub(crate) fn lookup_rows(
    arena: &mut Store,
    rows: &[Entry],
    query: TermId,
    ranks: &[u32],
    depth: usize,
    fuel: &mut usize,
) -> Result<Option<TermId>, Error> {
    let mut index = 0;
    while index < rows.len() {
        let row = rows[index];
        match compare(arena, query, row.key, ranks, depth, fuel)? {
            Order::Less => return Ok(None),
            Order::Equal => return Ok(Some(row.value)),
            Order::Greater => index += 1,
        }
    }
    Ok(None)
}

pub fn lookup(
    arena: &mut Store,
    term: TermId,
    query: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
) -> Result<Option<TermId>, Error> {
    check(arena, ranks, symbols, limits)?;
    let mut fuel = limits.ticks;
    let rows = decode_rows(arena, term, ranks, symbols, limits, &mut fuel)?;
    ground(arena, query, ranks, limits.depth, &mut fuel)?;
    lookup_rows(arena, &rows, query, ranks, limits.depth, &mut fuel)
}

pub(crate) fn merge_rows(
    arena: &mut Store,
    left: &[Entry],
    right: &[Entry],
    ranks: &[u32],
    limits: Limits,
    fuel: &mut usize,
) -> Result<Vec<Entry>, Error> {
    let mut rows = Vec::new();
    let mut l = 0;
    let mut r = 0;
    while (l < left.len()) | (r < right.len()) {
        if rows.len() == limits.rows {
            return Err(Error::CapacityLimit);
        }
        let row = if l == left.len() {
            let row = right[r];
            r += 1;
            row
        } else if r == right.len() {
            let row = left[l];
            l += 1;
            row
        } else {
            match compare(arena, left[l].key, right[r].key, ranks, limits.depth, fuel)? {
                Order::Less => {
                    let row = left[l];
                    l += 1;
                    row
                }
                Order::Equal => {
                    let row = right[r];
                    l += 1;
                    r += 1;
                    row
                }
                Order::Greater => {
                    let row = right[r];
                    r += 1;
                    row
                }
            }
        };
        rows.push(row);
    }
    Ok(rows)
}

pub(crate) fn intersect_rows(
    arena: &mut Store,
    left: &[Entry],
    right: &[Entry],
    ranks: &[u32],
    limits: Limits,
    fuel: &mut usize,
) -> Result<Vec<Entry>, Error> {
    let mut rows = Vec::new();
    let mut l = 0;
    let mut r = 0;
    while l < left.len() && r < right.len() {
        let a = left[l];
        let b = right[r];
        match compare(arena, a.key, b.key, ranks, limits.depth, fuel)? {
            Order::Less => l += 1,
            Order::Greater => r += 1,
            Order::Equal => {
                if rows.len() == limits.rows {
                    return Err(Error::CapacityLimit);
                }
                rows.push(b);
                l += 1;
                r += 1;
            }
        }
    }
    Ok(rows)
}

fn encode_rows(
    arena: &mut Store,
    rows: &[Entry],
    symbols: Symbols,
    fuel: usize,
) -> Result<TermId, Error> {
    if fuel < 3 || rows.len() > (fuel - 3) / 4 {
        return Err(Error::CapacityLimit);
    }
    let cons = arena.alloc(Node::Sym(symbols.cons));
    let pair = arena.alloc(Node::Sym(symbols.pair));
    let mut result = arena.alloc(Node::Sym(symbols.nil));
    let mut remaining = rows.len();
    while remaining != 0 {
        remaining -= 1;
        let row = rows[remaining];
        let pair_prefix = arena.alloc(Node::App(pair, row.key));
        let entry = arena.alloc(Node::App(pair_prefix, row.value));
        let cons_prefix = arena.alloc(Node::App(cons, entry));
        result = arena.alloc(Node::App(cons_prefix, result));
    }
    Ok(result)
}

enum MergeMode {
    Union,
    Intersection,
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
    let rows = match mode {
        MergeMode::Union => merge_rows(arena, &left, &right, ranks, limits, &mut fuel)?,
        MergeMode::Intersection => intersect_rows(arena, &left, &right, ranks, limits, &mut fuel)?,
    };
    encode_rows(arena, &rows, symbols, fuel)
}

/// Take the right value at a shared key and encode the union in the arena.
/// Check the complete output budget before interning any result node.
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

/// Keep exactly the shared keys and take their values from the right map.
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

pub(crate) fn delete_rows(
    arena: &mut Store,
    rows: &[Entry],
    key: TermId,
    fuel: &mut usize,
) -> Result<Vec<Entry>, Error> {
    let count = rows.len();
    if count > *fuel {
        return Err(Error::CapacityLimit);
    }
    // Checked ground keys are interned. Reserve one identity test per row.
    *fuel -= count;
    let mut retained = Vec::new();
    let mut index = 0;
    while index < count {
        let row = rows[index];
        if !arena.same(row.key, key) {
            retained.push(row);
        }
        index += 1;
    }
    Ok(retained)
}

fn edit_rows(
    arena: &mut Store,
    rows: &[Entry],
    key: TermId,
    value: Option<TermId>,
    ranks: &[u32],
    limits: Limits,
    fuel: &mut usize,
) -> Result<Vec<Entry>, Error> {
    match value {
        Some(value) => {
            ground(arena, value, ranks, limits.depth, fuel)?;
            merge_rows(arena, rows, &[Entry { key, value }], ranks, limits, fuel)
        }
        None => delete_rows(arena, rows, key, fuel),
    }
}

fn edit_source(
    arena: &mut Store,
    term: TermId,
    key: TermId,
    value: Option<TermId>,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
) -> Result<TermId, Error> {
    check(arena, ranks, symbols, limits)?;
    let mut fuel = limits.ticks;
    let rows = decode_rows(arena, term, ranks, symbols, limits, &mut fuel)?;
    ground(arena, key, ranks, limits.depth, &mut fuel)?;
    let edited = edit_rows(arena, &rows, key, value, ranks, limits, &mut fuel)?;
    encode_rows(arena, &edited, symbols, fuel)
}

/// Insert or replace one ground key in a canonical source map.
pub fn update(
    arena: &mut Store,
    term: TermId,
    key: TermId,
    value: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
) -> Result<TermId, Error> {
    edit_source(arena, term, key, Some(value), ranks, symbols, limits)
}

/// Remove a ground key while retaining the canonical order of the other rows.
pub fn delete(
    arena: &mut Store,
    term: TermId,
    key: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
) -> Result<TermId, Error> {
    edit_source(arena, term, key, None, ranks, symbols, limits)
}

#[derive(Clone, Copy)]
struct JoinedEntry {
    key: TermId,
    left: TermId,
    right: TermId,
}

fn join_rows(
    arena: &mut Store,
    left: &[Entry],
    right: &[Entry],
    ranks: &[u32],
    depth: usize,
    match_capacity: usize,
    fuel: &mut usize,
) -> Result<Vec<JoinedEntry>, Error> {
    let mut rows = Vec::new();
    let mut l = 0;
    let mut r = 0;
    while l < left.len() && r < right.len() {
        let a = left[l];
        let b = right[r];
        match compare(arena, a.key, b.key, ranks, depth, fuel)? {
            Order::Less => l += 1,
            Order::Greater => r += 1,
            Order::Equal => {
                if rows.len() == match_capacity {
                    return Err(Error::CapacityLimit);
                }
                rows.push(JoinedEntry {
                    key: a.key,
                    left: a.value,
                    right: b.value,
                });
                l += 1;
                r += 1;
            }
        }
    }
    Ok(rows)
}

fn pair_values(arena: &mut Store, joined: &[JoinedEntry], pair: TermId) -> Vec<Entry> {
    let mut rows = Vec::new();
    while rows.len() < joined.len() {
        let row = joined[rows.len()];
        let prefix = arena.alloc(Node::App(pair, row.left));
        let value = arena.alloc(Node::App(prefix, row.right));
        rows.push(Entry { key: row.key, value });
    }
    rows
}

fn encode_joined_rows(
    arena: &mut Store,
    joined: &[JoinedEntry],
    symbols: Symbols,
    fuel: usize,
) -> Result<TermId, Error> {
    // Reserve the pair symbol, pair payloads, and the entire canonical map encoding.
    if fuel < 4 || joined.len() > (fuel - 4) / 6 {
        return Err(Error::CapacityLimit);
    }
    let pair = arena.alloc(Node::Sym(symbols.pair));
    let rows = pair_values(arena, joined, pair);
    encode_rows(arena, &rows, symbols, fuel - 1 - 2 * joined.len())
}

/// Join two canonical source maps by key, preserving left and right values in
/// that order inside each output pair. Check both input codecs and reserve
/// all output fuel before interning any new term records.
pub fn join(
    arena: &mut Store,
    left: TermId,
    right: TermId,
    ranks: &[u32],
    symbols: Symbols,
    limits: Limits,
    match_capacity: usize,
) -> Result<TermId, Error> {
    check(arena, ranks, symbols, limits)?;
    let mut fuel = limits.ticks;
    let left = decode_rows(arena, left, ranks, symbols, limits, &mut fuel)?;
    let right = decode_rows(arena, right, ranks, symbols, limits, &mut fuel)?;
    let joined = join_rows(
        arena,
        &left,
        &right,
        ranks,
        limits.depth,
        match_capacity,
        &mut fuel,
    )?;
    encode_joined_rows(arena, &joined, symbols, fuel)
}

#[cfg(test)]
mod tests {
    use super::*;

    const SYMBOLS: Symbols = Symbols {
        nil: 2,
        cons: 5,
        pair: 0,
    };
    const LIMITS: Limits = Limits {
        rows: 8,
        depth: 20,
        ticks: 1024,
    };
    const NAMES: [&str; 7] = ["pair", "b", "nil", "a", "value", "cons", "extra"];
    const RANKS: [u32; 7] = [5, 1, 4, 0, 6, 2, 3];

    fn node(arena: &mut Store, id: u32) -> TermId {
        arena.alloc(Node::Sym(id))
    }

    fn app(arena: &mut Store, head: TermId, tail: TermId) -> TermId {
        arena.alloc(Node::App(head, tail))
    }

    fn source_map(arena: &mut Store, rows: &[(TermId, TermId)]) -> TermId {
        let nil = node(arena, SYMBOLS.nil);
        let cons = node(arena, SYMBOLS.cons);
        let pair = node(arena, SYMBOLS.pair);
        let mut tail = nil;
        for &(key, value) in rows.iter().rev() {
            let pair_prefix = app(arena, pair, key);
            let entry = app(arena, pair_prefix, value);
            let cons_prefix = app(arena, cons, entry);
            tail = app(arena, cons_prefix, tail);
        }
        tail
    }

    #[test]
    fn source_union_uses_lexical_order_and_right_values() {
        for (a, name_a) in NAMES.iter().enumerate() {
            for (b, name_b) in NAMES.iter().enumerate() {
                assert_eq!(RANKS[a].cmp(&RANKS[b]), name_a.cmp(name_b));
            }
        }
        let mut arena = Store::new();
        let a = node(&mut arena, 3);
        let b = node(&mut arena, 1);
        let extra = node(&mut arena, 6);
        let old = node(&mut arena, 4);
        let nested = app(&mut arena, extra, b);
        let overlap = app(&mut arena, a, nested);
        let left = source_map(&mut arena, &[(a, old), (overlap, old)]);
        let right = source_map(&mut arena, &[(b, nested), (overlap, nested)]);
        let result = union(&mut arena, left, right, &RANKS, SYMBOLS, LIMITS).unwrap();
        let expected = source_map(&mut arena, &[(a, old), (b, nested), (overlap, nested)]);
        assert!(arena.same(result, expected));
        let found = lookup(&mut arena, result, overlap, &RANKS, SYMBOLS, LIMITS)
            .unwrap()
            .unwrap();
        assert!(arena.same(found, nested));
        assert!(lookup(&mut arena, result, extra, &RANKS, SYMBOLS, LIMITS)
            .unwrap()
            .is_none());
    }

    #[test]
    fn source_intersection_keeps_only_shared_ground_keys() {
        let mut arena = Store::new();
        let a = node(&mut arena, 3);
        let b = node(&mut arena, 1);
        let old = node(&mut arena, 4);
        let nested = app(&mut arena, b, a);
        let left = source_map(&mut arena, &[(a, old), (nested, old)]);
        let right = source_map(&mut arena, &[(b, old), (nested, a)]);
        let result = intersection(&mut arena, left, right, &RANKS, SYMBOLS, LIMITS).unwrap();
        let expected = source_map(&mut arena, &[(nested, a)]);
        assert!(arena.same(result, expected));

        let other = source_map(&mut arena, &[(b, old)]);
        let empty = intersection(&mut arena, left, other, &RANKS, SYMBOLS, LIMITS).unwrap();
        let nil = node(&mut arena, SYMBOLS.nil);
        assert!(arena.same(empty, nil));
    }

    #[test]
    fn source_join_keeps_both_payloads_only_at_shared_keys() {
        let mut arena = Store::new();
        let a = node(&mut arena, 3);
        let b = node(&mut arena, 1);
        let extra = node(&mut arena, 6);
        let payload = node(&mut arena, 4);
        let nested = app(&mut arena, b, a);
        let left = source_map(&mut arena, &[(a, payload), (b, a), (nested, payload)]);
        let right = source_map(&mut arena, &[(b, extra), (extra, a), (nested, b)]);
        let output = join(&mut arena, left, right, &RANKS, SYMBOLS, LIMITS, 2).unwrap();

        let pair = node(&mut arena, SYMBOLS.pair);
        let first = app(&mut arena, pair, a);
        let first = app(&mut arena, first, extra);
        let second = app(&mut arena, pair, payload);
        let second = app(&mut arena, second, b);
        let expected = source_map(&mut arena, &[(b, first), (nested, second)]);
        assert!(arena.same(output, expected));
        let rows = decode(&mut arena, output, &RANKS, SYMBOLS, LIMITS).unwrap();
        assert_eq!(rows.len(), 2);
        assert!(arena.same(rows[0].key, b));
        assert!(arena.same(rows[0].value, first));
        assert!(arena.same(rows[1].key, nested));
        assert!(arena.same(rows[1].value, second));

        let disjoint = source_map(&mut arena, &[(extra, payload)]);
        let empty = join(&mut arena, left, disjoint, &RANKS, SYMBOLS, LIMITS, 0).unwrap();
        let nil = node(&mut arena, SYMBOLS.nil);
        assert!(arena.same(empty, nil));
        assert!(matches!(
            join(&mut arena, left, right, &RANKS, SYMBOLS, LIMITS, 1),
            Err(Error::CapacityLimit)
        ));
        let malformed = source_map(&mut arena, &[(b, a), (a, b)]);
        assert!(matches!(
            join(&mut arena, malformed, disjoint, &RANKS, SYMBOLS, LIMITS, 2),
            Err(Error::Malformed)
        ));
    }

    #[test]
    fn source_join_checks_complete_output_fuel_before_any_term_writes() {
        let fixture = || {
            let mut arena = Store::new();
            let key = node(&mut arena, 3);
            let old = node(&mut arena, 4);
            let new = node(&mut arena, 1);
            let left = source_map(&mut arena, &[(key, old)]);
            let right = source_map(&mut arena, &[(key, new)]);
            (arena, left, right)
        };

        let (mut complete, left, right) = fixture();
        let before = complete.ticks();
        join(&mut complete, left, right, &RANKS, SYMBOLS, LIMITS, 1).unwrap();
        let spent = (complete.ticks() - before) as usize;

        let marker = Node::Sym(42);
        let (mut untouched, _, _) = fixture();
        let expected_marker = untouched.alloc(marker);
        let (mut arena, left, right) = fixture();
        let before = arena.ticks();
        let short = Limits { ticks: spent - 1, ..LIMITS };
        assert!(matches!(
            join(&mut arena, left, right, &RANKS, SYMBOLS, short, 1),
            Err(Error::CapacityLimit)
        ));
        assert_eq!(arena.ticks() - before, (spent - 10) as u64);
        let actual_marker = arena.alloc(marker);
        assert!(arena.same(actual_marker, expected_marker));

        let exact = Limits { ticks: spent, ..LIMITS };
        let before = arena.ticks();
        join(&mut arena, left, right, &RANKS, SYMBOLS, exact, 1).unwrap();
        assert_eq!(arena.ticks() - before, spent as u64);
    }

    #[test]
    fn source_updates_and_deletion_preserve_canonical_key_order() {
        let mut arena = Store::new();
        let a = node(&mut arena, 3);
        let b = node(&mut arena, 1);
        let extra = node(&mut arena, 6);
        let payload = node(&mut arena, 4);
        let nested = app(&mut arena, extra, b);
        let original = source_map(&mut arena, &[(a, payload), (nested, a)]);

        let inserted = update(&mut arena, original, b, nested, &RANKS, SYMBOLS, LIMITS).unwrap();
        let replaced = update(&mut arena, inserted, nested, b, &RANKS, SYMBOLS, LIMITS).unwrap();
        let expected = source_map(&mut arena, &[(a, payload), (b, nested), (nested, b)]);
        assert!(arena.same(replaced, expected));
        let rows = decode(&mut arena, replaced, &RANKS, SYMBOLS, LIMITS).unwrap();
        assert_eq!(rows.len(), 3);
        assert!(arena.same(rows[1].key, b));
        assert!(arena.same(rows[1].value, nested));

        let deleted = delete(&mut arena, replaced, nested, &RANKS, SYMBOLS, LIMITS).unwrap();
        let expected = source_map(&mut arena, &[(a, payload), (b, nested)]);
        assert!(arena.same(deleted, expected));
        let absent = delete(&mut arena, deleted, extra, &RANKS, SYMBOLS, LIMITS).unwrap();
        assert!(arena.same(absent, deleted));

        let root = arena.root();
        assert!(matches!(
            update(&mut arena, original, a, root, &RANKS, SYMBOLS, LIMITS),
            Err(Error::Malformed)
        ));
        assert!(matches!(
            delete(&mut arena, original, root, &RANKS, SYMBOLS, LIMITS),
            Err(Error::Malformed)
        ));
    }

    #[test]
    fn source_edits_honor_row_and_encoding_limits() {
        let mut arena = Store::new();
        let a = node(&mut arena, 3);
        let b = node(&mut arena, 1);
        let single = source_map(&mut arena, &[(a, a)]);
        assert!(matches!(
            update(
                &mut arena,
                single,
                b,
                b,
                &RANKS,
                SYMBOLS,
                Limits { rows: 1, ..LIMITS }
            ),
            Err(Error::CapacityLimit)
        ));
        let replaced = update(
            &mut arena,
            single,
            a,
            b,
            &RANKS,
            SYMBOLS,
            Limits { rows: 1, ..LIMITS },
        )
        .unwrap();
        let found = lookup(&mut arena, replaced, a, &RANKS, SYMBOLS, LIMITS)
            .unwrap()
            .unwrap();
        assert!(arena.same(found, b));
        let before_decode = arena.ticks();
        decode(&mut arena, single, &RANKS, SYMBOLS, LIMITS).unwrap();
        let decode_ticks = (arena.ticks() - before_decode) as usize;
        let before_short_scan = arena.ticks();
        let short_scan = Limits {
            ticks: decode_ticks + 1,
            ..LIMITS
        };
        assert!(matches!(
            delete(&mut arena, single, a, &RANKS, SYMBOLS, short_scan),
            Err(Error::CapacityLimit)
        ));
        assert_eq!(
            (arena.ticks() - before_short_scan) as usize,
            decode_ticks + 1
        );
        // Validation of `a` and the identity test cost one tick each. The
        // encoder needs three more ticks even when the result will be empty.
        let before_delete = arena.ticks();
        let limits = Limits {
            ticks: decode_ticks + 4,
            ..LIMITS
        };
        assert!(matches!(
            delete(&mut arena, single, a, &RANKS, SYMBOLS, limits),
            Err(Error::CapacityLimit)
        ));
        assert_eq!((arena.ticks() - before_delete) as usize, decode_ticks + 2);
        let found = lookup(&mut arena, single, a, &RANKS, SYMBOLS, LIMITS)
            .unwrap()
            .unwrap();
        assert!(arena.same(found, a));
        let empty = delete(&mut arena, single, a, &RANKS, SYMBOLS, LIMITS).unwrap();
        let nil = node(&mut arena, SYMBOLS.nil);
        assert!(arena.same(empty, nil));
    }

    #[test]
    fn rejects_duplicate_descending_and_nonground_source_data() {
        let mut arena = Store::new();
        let a = node(&mut arena, 3);
        let b = node(&mut arena, 1);
        let root = arena.root();
        let duplicate = source_map(&mut arena, &[(a, a), (a, b)]);
        let descending = source_map(&mut arena, &[(b, a), (a, b)]);
        let open = source_map(&mut arena, &[(a, root)]);
        let invalid = arena.alloc(Node::Nil);
        for term in [duplicate, descending, open, invalid] {
            assert!(matches!(
                decode(&mut arena, term, &RANKS, SYMBOLS, LIMITS),
                Err(Error::Malformed)
            ));
        }
    }

    #[test]
    fn reports_capacity_or_missing_order_without_publishing_a_union() {
        let mut arena = Store::new();
        let a = node(&mut arena, 3);
        let b = node(&mut arena, 1);
        let left = source_map(&mut arena, &[(a, a)]);
        let right = source_map(&mut arena, &[(b, b)]);
        assert!(matches!(
            union(
                &mut arena,
                left,
                right,
                &RANKS,
                SYMBOLS,
                Limits { rows: 1, ..LIMITS }
            ),
            Err(Error::CapacityLimit)
        ));
        assert!(matches!(
            decode(
                &mut arena,
                left,
                &RANKS,
                SYMBOLS,
                Limits { ticks: 2, ..LIMITS }
            ),
            Err(Error::CapacityLimit)
        ));
        let missing = node(&mut arena, 42);
        let term = source_map(&mut arena, &[(missing, a)]);
        assert!(matches!(
            decode(&mut arena, term, &RANKS, SYMBOLS, LIMITS),
            Err(Error::UnmappedSymbol)
        ));
    }
}
