//! Bounded operations on checked canonical ground source terms.

use crate::{
    canonical_map::{self, Error, Limits},
    canonical_set,
    store::{Store, TermId},
};

/// The terms are handles in the caller's source arena.
pub enum MapOperation {
    Lookup(TermId, TermId),
    Update(TermId, TermId, TermId),
    Delete(TermId, TermId),
    Union(TermId, TermId),
    Intersection(TermId, TermId),
    Join(TermId, TermId, usize),
}

pub enum SetOperation {
    Contains(TermId, TermId),
    Disjoint(TermId, TermId),
    Insert(TermId, TermId),
    Delete(TermId, TermId),
    Union(TermId, TermId),
    Intersection(TermId, TermId),
}

/// Select the source codec and its constructor handles explicitly.
pub enum Request {
    Map(canonical_map::Symbols, MapOperation),
    Set(canonical_set::Symbols, SetOperation),
}

pub enum Answer {
    MapValue(Option<TermId>),
    SetMember(bool),
    SetsDisjoint(bool),
    EncodedMap(TermId),
    EncodedSet(TermId),
}

fn execute_map(
    arena: &mut Store,
    ranks: &[u32],
    limits: Limits,
    symbols: canonical_map::Symbols,
    operation: MapOperation,
) -> Result<Answer, Error> {
    let result = match operation {
        MapOperation::Lookup(map, key) => {
            let value = canonical_map::lookup(arena, map, key, ranks, symbols, limits)?;
            return Ok(Answer::MapValue(value));
        }
        MapOperation::Update(map, key, value) => {
            canonical_map::update(arena, map, key, value, ranks, symbols, limits)
        }
        MapOperation::Delete(map, key) => {
            canonical_map::delete(arena, map, key, ranks, symbols, limits)
        }
        MapOperation::Union(left, right) => {
            canonical_map::union(arena, left, right, ranks, symbols, limits)
        }
        MapOperation::Intersection(left, right) => {
            canonical_map::intersection(arena, left, right, ranks, symbols, limits)
        }
        MapOperation::Join(left, right, match_capacity) => {
            canonical_map::join(arena, left, right, ranks, symbols, limits, match_capacity)
        }
    };
    Ok(Answer::EncodedMap(result?))
}

fn execute_set(
    arena: &mut Store,
    ranks: &[u32],
    limits: Limits,
    symbols: canonical_set::Symbols,
    operation: SetOperation,
) -> Result<Answer, Error> {
    let result = match operation {
        SetOperation::Contains(set, key) => {
            let found = canonical_set::contains(arena, set, key, ranks, symbols, limits)?;
            return Ok(Answer::SetMember(found));
        }
        SetOperation::Disjoint(left, right) => {
            let disjoint = canonical_set::disjoint(arena, left, right, ranks, symbols, limits)?;
            return Ok(Answer::SetsDisjoint(disjoint));
        }
        SetOperation::Insert(set, key) => {
            canonical_set::insert(arena, set, key, ranks, symbols, limits)
        }
        SetOperation::Delete(set, key) => {
            canonical_set::delete(arena, set, key, ranks, symbols, limits)
        }
        SetOperation::Union(left, right) => {
            canonical_set::union(arena, left, right, ranks, symbols, limits)
        }
        SetOperation::Intersection(left, right) => {
            canonical_set::intersection(arena, left, right, ranks, symbols, limits)
        }
    };
    Ok(Answer::EncodedSet(result?))
}

/// Run the selected checked operation with one arena, symbol table and limit
/// configuration. Refusals from the selected codec are returned unchanged.
pub fn execute(
    arena: &mut Store,
    ranks: &[u32],
    limits: Limits,
    request: Request,
) -> Result<Answer, Error> {
    match request {
        Request::Map(symbols, operation) => execute_map(arena, ranks, limits, symbols, operation),
        Request::Set(symbols, operation) => execute_set(arena, ranks, limits, symbols, operation),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::Unfolding;
    use crate::store::Node;

    const MAP: canonical_map::Symbols = canonical_map::Symbols {
        nil: 2,
        cons: 5,
        pair: 0,
    };
    const SET: canonical_set::Symbols = canonical_set::Symbols { nil: 2, cons: 5 };
    const RANKS: [u32; 7] = [5, 1, 4, 0, 6, 2, 3];
    const LIMITS: Limits = Limits {
        rows: 8,
        depth: 20,
        ticks: 1024,
    };

    fn binary(arena: &mut Store, label: u32, left: TermId, right: TermId) -> TermId {
        let head = arena.alloc(Node::Sym(label));
        let applied = arena.alloc(Node::App(head, left));
        arena.alloc(Node::App(applied, right))
    }

    fn list(arena: &mut Store, members: &[TermId]) -> TermId {
        let mut tail = arena.alloc(Node::Sym(SET.nil));
        for &member in members.iter().rev() {
            tail = binary(arena, SET.cons, member, tail);
        }
        tail
    }

    #[test]
    fn explicit_codec_distinguishes_lookup_and_membership_in_one_snapshot() {
        let mut arena = Store::new();
        let key = arena.alloc(Node::Sym(3));
        let value = arena.alloc(Node::Sym(4));
        let pair = binary(&mut arena, MAP.pair, key, value);
        let source = list(&mut arena, &[pair]);
        let unfolding = Unfolding::new(arena, Vec::new());
        let (lookup, unfolding) = unfolding.execute_codec(
            &RANKS,
            LIMITS,
            Request::Map(MAP, MapOperation::Lookup(source, key)),
        );
        let Ok(Answer::MapValue(Some(found))) = lookup else {
            panic!("the checked map lookup should return a value");
        };
        let (membership, unfolding) = unfolding.execute_codec(
            &RANKS,
            LIMITS,
            Request::Set(SET, SetOperation::Contains(source, pair)),
        );
        assert!(matches!(membership, Ok(Answer::SetMember(true))));
        let (absent, unfolding) = unfolding.execute_codec(
            &RANKS,
            LIMITS,
            Request::Map(MAP, MapOperation::Lookup(source, value)),
        );
        assert!(matches!(absent, Ok(Answer::MapValue(None))));
        assert!(unfolding.into_arena().same(found, value));
    }

    #[test]
    fn transformations_keep_the_selected_output_codec() {
        let mut arena = Store::new();
        let key = arena.alloc(Node::Sym(3));
        let old = arena.alloc(Node::Sym(4));
        let new = arena.alloc(Node::Sym(1));
        let left = binary(&mut arena, MAP.pair, key, old);
        let right = binary(&mut arena, MAP.pair, key, new);
        let left_map = list(&mut arena, &[left]);
        let right_map = list(&mut arena, &[right]);
        let Ok(Answer::EncodedMap(merged)) = execute(
            &mut arena,
            &RANKS,
            LIMITS,
            Request::Map(MAP, MapOperation::Union(left_map, right_map)),
        ) else {
            panic!("map union should return a canonical map");
        };
        assert!(arena.same(merged, right_map));

        let source = list(&mut arena, &[key]);
        let Ok(Answer::EncodedSet(inserted)) = execute(
            &mut arena,
            &RANKS,
            LIMITS,
            Request::Set(SET, SetOperation::Insert(source, new)),
        ) else {
            panic!("set insertion should return a canonical set");
        };
        let expected = list(&mut arena, &[key, new]);
        assert!(arena.same(inserted, expected));
        let empty = list(&mut arena, &[]);
        assert!(matches!(
            execute(
                &mut arena,
                &RANKS,
                LIMITS,
                Request::Set(SET, SetOperation::Disjoint(inserted, empty)),
            ),
            Ok(Answer::SetsDisjoint(true))
        ));
    }

    #[test]
    fn refusal_preserves_its_original_reason_and_source_handles() {
        let mut arena = Store::new();
        let key = arena.alloc(Node::Sym(3));
        let set = list(&mut arena, &[key]);
        assert!(matches!(
            execute(
                &mut arena,
                &RANKS,
                LIMITS,
                Request::Map(MAP, MapOperation::Lookup(set, key)),
            ),
            Err(Error::Malformed)
        ));
        let unmapped = canonical_set::Symbols { nil: 99, ..SET };
        assert!(matches!(
            execute(
                &mut arena,
                &RANKS,
                LIMITS,
                Request::Set(unmapped, SetOperation::Contains(set, key)),
            ),
            Err(Error::UnmappedSymbol)
        ));
        let unfolding = Unfolding::new(arena, Vec::new());
        let (refused, unfolding) = unfolding.execute_codec(
            &RANKS,
            Limits { ticks: 0, ..LIMITS },
            Request::Set(SET, SetOperation::Contains(set, key)),
        );
        assert!(matches!(refused, Err(Error::CapacityLimit)));
        let (success, _) = unfolding.execute_codec(
            &RANKS,
            LIMITS,
            Request::Set(SET, SetOperation::Contains(set, key)),
        );
        assert!(matches!(success, Ok(Answer::SetMember(true))));
    }
}
