//! Finite binary automata and sparse synchronized product reachability.

use crate::store::{Node, Store, TermId};

#[derive(Clone, Copy)]
pub struct Row {
    pub zero: usize,
    pub one: usize,
    pub accepting: bool,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum StateError {
    InvalidStart,
    InvalidTransition { state: usize, bit: bool },
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum CapacityError {
    PairLimit,
    IndexLimit,
}

/// Immutable view of a validated automaton over all finite binary words.
/// A start or transition always names an existing row.
#[derive(Clone, Copy)]
pub struct Dfa<'a> {
    rows: &'a [Row],
    start: usize,
}

pub fn validate(start: usize, rows: &[Row]) -> Result<Dfa<'_>, StateError> {
    if start >= rows.len() {
        return Err(StateError::InvalidStart);
    }
    let mut state = 0;
    while state < rows.len() {
        if rows[state].zero >= rows.len() || rows[state].one >= rows.len() {
            break;
        }
        state += 1;
    }
    if state == rows.len() {
        Ok(Dfa { rows, start })
    } else {
        Err(StateError::InvalidTransition {
            state,
            bit: rows[state].zero < rows.len(),
        })
    }
}

pub(crate) fn step(dfa: Dfa<'_>, state: usize, bit: bool) -> usize {
    if bit {
        dfa.rows[state].one
    } else {
        dfa.rows[state].zero
    }
}

pub(crate) fn start_state(dfa: Dfa<'_>) -> usize {
    dfa.start
}

pub(crate) fn state_count(dfa: Dfa<'_>) -> usize {
    dfa.rows.len()
}

pub(crate) fn accepting_state(dfa: Dfa<'_>, state: usize) -> bool {
    dfa.rows[state].accepting
}

pub fn accepts_word(dfa: Dfa<'_>, word: &[bool]) -> bool {
    let mut state = dfa.start;
    let mut index = 0;
    while index < word.len() {
        state = step(dfa, state, word[index]);
        index += 1;
    }
    dfa.rows[state].accepting
}

/// Three distinct codes in the current source symbol table, corresponding
/// to the nullary terminator and the two unary bit constructors.
#[derive(Clone, Copy)]
pub struct Alphabet {
    nil: u32,
    zero: u32,
    one: u32,
}

pub fn alphabet(nil: u32, zero: u32, one: u32) -> Option<Alphabet> {
    if nil == zero || nil == one || zero == one {
        None
    } else {
        Some(Alphabet { nil, zero, one })
    }
}

pub(crate) fn same_alphabet(left: Alphabet, right: Alphabet) -> bool {
    left.nil == right.nil && left.zero == right.zero && left.one == right.one
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum SourceObservation {
    Classified(bool),
    OutsideAlphabet,
    InvalidTerm,
}

/// Read an arena term with the source word shape `nil | 0(word) | 1(word)`.
/// `OutsideAlphabet` passes unsupported symbols or arities to the caller.
/// Arena applications always point to earlier entries, so the tail walk ends.
pub fn classify_source(
    dfa: Dfa<'_>,
    alphabet: Alphabet,
    arena: &mut Store,
    mut term: TermId,
) -> SourceObservation {
    let mut state = dfa.start;
    loop {
        match arena.inspect(term) {
            None => return SourceObservation::InvalidTerm,
            Some(Node::Sym(symbol)) => {
                return if symbol == alphabet.nil {
                    SourceObservation::Classified(dfa.rows[state].accepting)
                } else {
                    SourceObservation::OutsideAlphabet
                };
            }
            Some(Node::App(head, tail)) => match arena.inspect(head) {
                None => return SourceObservation::InvalidTerm,
                Some(Node::Sym(symbol)) => {
                    if symbol == alphabet.zero {
                        state = step(dfa, state, false);
                    } else if symbol == alphabet.one {
                        state = step(dfa, state, true);
                    } else {
                        return SourceObservation::OutsideAlphabet;
                    }
                    term = tail;
                }
                _ => return SourceObservation::OutsideAlphabet,
            },
            _ => return SourceObservation::OutsideAlphabet,
        }
    }
}

pub type ProductState = (usize, usize);

// Leave space for geometric growth before the host vector byte limit.
const WORD_BYTES: usize = usize::BITS as usize / 8;
const MAX_QUEUE_LEN: usize = isize::MAX as usize / (4 * WORD_BYTES);
const MAX_INDEX_LEN: usize = isize::MAX as usize / (8 * WORD_BYTES);

#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct VisitNode {
    children: [usize; 2],
    reached: bool,
}

pub(crate) fn new_node() -> VisitNode {
    VisitNode {
        children: [0, 0],
        reached: false,
    }
}

pub(crate) struct VisitIndex {
    pub(crate) nodes: Vec<VisitNode>,
    pub(crate) left_width: usize,
    pub(crate) right_width: usize,
}

pub(crate) fn bit_width(mut max: usize) -> usize {
    let mut width = 0;
    while max != 0 {
        max /= 2;
        width += 1;
    }
    width
}

// Product coordinates use separate fixed-width paths so the product's
// cardinality never has to fit in a machine word.
fn read_digits(
    nodes: &[VisitNode],
    mut position: usize,
    mut value: usize,
    mut width: usize,
) -> Option<usize> {
    while width != 0 {
        let digit = value % 2;
        let child = nodes[position].children[digit];
        if child == 0 {
            return None;
        }
        position = child;
        value /= 2;
        width -= 1;
    }
    Some(position)
}

fn write_digits(
    nodes: &mut Vec<VisitNode>,
    mut position: usize,
    mut value: usize,
    mut width: usize,
) -> Result<usize, CapacityError> {
    while width != 0 {
        let digit = value % 2;
        let child = nodes[position].children[digit];
        if child == 0 {
            if nodes.len() == MAX_INDEX_LEN {
                return Err(CapacityError::IndexLimit);
            }
            let added = nodes.len();
            nodes.push(new_node());
            nodes[position].children[digit] = added;
            position = added;
        } else {
            position = child;
        }
        value /= 2;
        width -= 1;
    }
    Ok(position)
}

fn visited(index: &VisitIndex, state: ProductState) -> bool {
    let Some(left) = read_digits(&index.nodes, 0, state.0, index.left_width) else {
        return false;
    };
    match read_digits(&index.nodes, left, state.1, index.right_width) {
        Some(right) => index.nodes[right].reached,
        None => false,
    }
}

pub(crate) fn enqueue(
    index: &mut VisitIndex,
    queue: &mut Vec<ProductState>,
    state: ProductState,
    pair_capacity: usize,
) -> Result<(), CapacityError> {
    if visited(index, state) {
        return Ok(());
    }
    if queue.len() == pair_capacity || queue.len() == MAX_QUEUE_LEN {
        return Err(CapacityError::PairLimit);
    }
    let left = write_digits(&mut index.nodes, 0, state.0, index.left_width)?;
    let right = write_digits(&mut index.nodes, left, state.1, index.right_width)?;
    index.nodes[right].reached = true;
    queue.push(state);
    Ok(())
}

fn expand(
    left: Dfa<'_>,
    right: Dfa<'_>,
    index: &mut VisitIndex,
    queue: &mut Vec<ProductState>,
    state: ProductState,
    pair_capacity: usize,
) -> Result<(), CapacityError> {
    let zero = (step(left, state.0, false), step(right, state.1, false));
    let one = (step(left, state.0, true), step(right, state.1, true));
    enqueue(index, queue, zero, pair_capacity)?;
    enqueue(index, queue, one, pair_capacity)
}

/// Compute exactly the pairs reachable in the product, in BFS order.
/// Capacity is charged to distinct reached pairs. Each queued pair is
/// expanded once via the two synchronized transitions. At most the combined
/// bit widths of the coordinates are read per trie lookup or insertion,
/// with one node per newly visited prefix. Both widths are bounded by the
/// machine word size, even when most product pairs are unreachable.
pub fn intersection_reachable(
    left: Dfa<'_>,
    right: Dfa<'_>,
    pair_capacity: usize,
) -> Result<Vec<ProductState>, CapacityError> {
    let mut index = VisitIndex {
        nodes: Vec::new(),
        left_width: bit_width(left.rows.len() - 1),
        right_width: bit_width(right.rows.len() - 1),
    };
    index.nodes.push(new_node());
    let mut queue = Vec::new();
    enqueue(
        &mut index,
        &mut queue,
        (left.start, right.start),
        pair_capacity,
    )?;
    let mut next = 0;
    let mut failure = None;
    while next < queue.len() {
        let state = queue[next];
        match expand(left, right, &mut index, &mut queue, state, pair_capacity) {
            Ok(()) => next += 1,
            Err(error) => {
                failure = Some(error);
                break;
            }
        }
    }
    match failure {
        None => Ok(queue),
        Some(error) => Err(error),
    }
}

/// Scan the reached product states for a jointly accepting row.
pub(crate) fn scan_reachable(left: Dfa<'_>, right: Dfa<'_>, reached: Vec<ProductState>) -> bool {
    scan_reached_view(left, right, &reached)
}

/// Scan a reached table whose rows will be reused after this observation.
pub(crate) fn scan_reached_view(left: Dfa<'_>, right: Dfa<'_>, reached: &[ProductState]) -> bool {
    let mut index = 0;
    loop {
        if index < reached.len() {
            let state = reached[index];
            if left.rows[state.0].accepting && right.rows[state.1].accepting {
                break false;
            }
            index += 1;
        } else {
            break true;
        }
    }
}

/// Test for a jointly accepting reached pair. A capacity error leaves the
/// result undecided.
pub fn intersection_is_empty(
    left: Dfa<'_>,
    right: Dfa<'_>,
    pair_capacity: usize,
) -> Result<bool, CapacityError> {
    let reached = intersection_reachable(left, right, pair_capacity)?;
    Ok(scan_reachable(left, right, reached))
}

/// Two starts in one validated row table. Membership follows both runs
/// without materializing a state product or enumerating words.
pub struct Intersection {
    rows: Vec<Row>,
    first: usize,
    second: usize,
}

pub fn validate_intersection(rows: Vec<Row>, first: usize, second: usize) -> Option<Intersection> {
    if first >= rows.len() {
        return None;
    }
    match validate(second, &rows) {
        Err(_) => None,
        Ok(_) => Some(Intersection {
            rows,
            first,
            second,
        }),
    }
}

impl Intersection {
    fn view(&self, start: usize) -> Dfa<'_> {
        Dfa {
            rows: &self.rows,
            start,
        }
    }

    pub(crate) fn first_dfa(&self) -> Dfa<'_> {
        self.view(self.first)
    }

    pub(crate) fn second_dfa(&self) -> Dfa<'_> {
        self.view(self.second)
    }

    pub fn accepts(&self, word: &[bool]) -> bool {
        accepts_word(self.view(self.first), word) && accepts_word(self.view(self.second), word)
    }

    pub fn classify(
        &self,
        alphabet: Alphabet,
        arena: &mut Store,
        term: TermId,
    ) -> SourceObservation {
        let first = classify_source(self.view(self.first), alphabet, arena, term);
        match first {
            SourceObservation::Classified(true) => {
                classify_source(self.view(self.second), alphabet, arena, term)
            }
            other => other,
        }
    }

    pub fn is_empty(&self, pair_capacity: usize) -> Result<bool, CapacityError> {
        intersection_is_empty(self.view(self.first), self.view(self.second), pair_capacity)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn even_ones() -> [Row; 2] {
        [
            Row {
                zero: 0,
                one: 1,
                accepting: true,
            },
            Row {
                zero: 1,
                one: 0,
                accepting: false,
            },
        ]
    }

    #[test]
    fn empties_unbounded_parity_languages_using_two_reachable_pairs() {
        let rows = even_ones();
        let even = validate(0, &rows).unwrap();
        let odd = validate(1, &rows).unwrap();
        assert_eq!(
            intersection_reachable(even, odd, 2),
            Ok(vec![(0, 1), (1, 0)])
        );
        assert_eq!(intersection_is_empty(even, odd, 2), Ok(true));
        assert_eq!(intersection_is_empty(even, even, 2), Ok(false));
        assert_eq!(
            intersection_is_empty(even, odd, 0),
            Err(CapacityError::PairLimit)
        );
        assert_eq!(
            intersection_is_empty(even, odd, 1),
            Err(CapacityError::PairLimit)
        );
        let word = [true; 1025];
        assert!(accepts_word(odd, &word));
        assert!(!accepts_word(even, &word));
    }

    #[test]
    fn reports_invalid_starts_and_successors() {
        let rows = even_ones();
        assert!(matches!(validate(0, &[]), Err(StateError::InvalidStart)));
        assert!(matches!(validate(2, &rows), Err(StateError::InvalidStart)));
        let bad_zero = [rows[0], Row { zero: 2, ..rows[1] }];
        let bad_one = [Row { one: 2, ..rows[0] }, rows[1]];
        assert!(matches!(
            validate(0, &bad_zero),
            Err(StateError::InvalidTransition {
                state: 1,
                bit: false
            })
        ));
        assert!(matches!(
            validate(0, &bad_one),
            Err(StateError::InvalidTransition {
                state: 0,
                bit: true
            })
        ));
    }

    #[test]
    fn product_can_be_sparse_even_with_many_states() {
        let mut rows = vec![
            Row {
                zero: 0,
                one: 0,
                accepting: false
            };
            2049
        ];
        rows[2048] = Row {
            zero: 0,
            one: 2048,
            accepting: true,
        };
        let large = validate(2048, &rows).unwrap();
        let small_rows = [Row {
            zero: 0,
            one: 0,
            accepting: true,
        }];
        let small = validate(0, &small_rows).unwrap();
        assert_eq!(intersection_reachable(small, small, 1), Ok(vec![(0, 0)]));
        assert_eq!(
            intersection_reachable(large, small, 2),
            Ok(vec![(2048, 0), (0, 0)])
        );
        assert_eq!(
            intersection_reachable(large, large, 2),
            Ok(vec![(2048, 2048), (0, 0)])
        );
        assert_eq!(intersection_is_empty(large, large, 2), Ok(false));
    }

    #[test]
    fn discovers_all_combinations_when_bits_advance_separate_coordinates() {
        let left_rows = core::array::from_fn::<_, 4, _>(|state| Row {
            zero: (state + 1) % 4,
            one: state,
            accepting: state == 3,
        });
        let right_rows = core::array::from_fn::<_, 3, _>(|state| Row {
            zero: state,
            one: (state + 1) % 3,
            accepting: state == 2,
        });
        let left = validate(0, &left_rows).unwrap();
        let right = validate(0, &right_rows).unwrap();
        let mut pairs = intersection_reachable(left, right, 12).unwrap();
        pairs.sort_unstable();
        let expected: Vec<_> = (0..4).flat_map(|a| (0..3).map(move |b| (a, b))).collect();
        assert_eq!(pairs, expected);
        assert_eq!(intersection_is_empty(left, right, 12), Ok(false));
        assert_eq!(
            intersection_reachable(left, right, 11),
            Err(CapacityError::PairLimit)
        );
    }

    #[test]
    fn source_classification_distinguishes_rejection_from_fallback() {
        let rows = even_ones();
        let even = validate(0, &rows).unwrap();
        let alphabet = alphabet(0, 2, 3).unwrap();
        let mut store = Store::new();
        let nil = store.alloc(Node::Sym(0));
        let one = store.alloc(Node::Sym(3));
        let other = store.alloc(Node::Sym(4));
        let single = store.alloc(Node::App(one, nil));
        let bad_tail = store.alloc(Node::App(one, other));
        let bad_arity = store.alloc(Node::App(single, nil));
        assert_eq!(
            classify_source(even, alphabet, &mut store, nil),
            SourceObservation::Classified(true)
        );
        assert_eq!(
            classify_source(even, alphabet, &mut store, single),
            SourceObservation::Classified(false)
        );
        assert_eq!(
            classify_source(even, alphabet, &mut store, one),
            SourceObservation::OutsideAlphabet
        );
        assert_eq!(
            classify_source(even, alphabet, &mut store, bad_tail),
            SourceObservation::OutsideAlphabet
        );
        assert_eq!(
            classify_source(even, alphabet, &mut store, bad_arity),
            SourceObservation::OutsideAlphabet
        );
        let mut other_store = Store::new();
        assert_eq!(
            classify_source(even, alphabet, &mut other_store, bad_arity),
            SourceObservation::InvalidTerm
        );
        assert!(super::alphabet(0, 0, 1).is_none());
    }
}
