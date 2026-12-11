//! Resumable comparison of unary windows from one checked grammar.

use crate::{
    context_grammar::{Leaf, Rule},
    context_index::{self, Index, Segment, View},
};

pub struct State {
    index: Index,
    left: View,
    right: View,
    left_front: Segment,
    right_front: Segment,
}

pub enum Opening {
    Ready(State),
    Different(Index),
    InvalidView(Index),
}

pub enum Decision {
    Pending(State),
    Equal(Index),
    Different(Index),
    InvalidState(Index),
}

pub struct Report {
    pub decision: Decision,
    pub steps: usize,
}

enum Front {
    Symbol(u32),
    Branch(Segment),
    Empty,
}

fn same_leaf(left: Leaf, right: Leaf) -> bool {
    match (left, right) {
        (Leaf::Atom(a), Leaf::Atom(b)) => a == b,
        (Leaf::Variable(a), Leaf::Variable(b)) => a.scope == b.scope && a.slot == b.slot,
        _ => false,
    }
}

fn init(index: Index, left: View, right: View) -> State {
    State {
        index,
        left,
        right,
        left_front: left.path,
        right_front: right.path,
    }
}

/// Compare the source terms of two views in one immutable index.
pub fn start(index: Index, left: View, right: View) -> Opening {
    if !context_index::valid(&index, left.path) || !context_index::valid(&index, right.path) {
        return Opening::InvalidView(index);
    }
    if left.path.length != right.path.length || !same_leaf(left.leaf, right.leaf) {
        return Opening::Different(index);
    }
    Opening::Ready(init(index, left, right))
}

/// Compare a constructor segment to the equally long prefix of a target.
/// The caller keeps its target descriptor for a subsequent residual split.
pub fn start_prefix(index: Index, front: Segment, target: View) -> Opening {
    if !context_index::valid(&index, front) || !context_index::valid(&index, target.path) {
        return Opening::InvalidView(index);
    }
    if front.length > target.path.length {
        return Opening::Different(index);
    }
    let left = View {
        path: front,
        leaf: target.leaf,
    };
    let right = View {
        path: Segment {
            length: front.length,
            ..target.path
        },
        leaf: target.leaf,
    };
    Opening::Ready(init(index, left, right))
}

pub fn remaining(state: &State) -> (View, View) {
    (state.left, state.right)
}

pub fn release(state: State) -> (Index, View, View) {
    (state.index, state.left, state.right)
}

fn front(index: &Index, path: Segment) -> Front {
    match &index.rules[path.root] {
        Rule::Hole => Front::Empty,
        Rule::Literal { symbols, .. } => Front::Symbol(symbols[path.start as usize]),
        Rule::Join { left, right } => {
            let boundary = index.lengths[*left];
            if path.start < boundary {
                let available = boundary - path.start;
                let length = if path.length < available {
                    path.length
                } else {
                    available
                };
                Front::Branch(Segment {
                    root: *left,
                    start: path.start,
                    length,
                })
            } else {
                Front::Branch(Segment {
                    root: *right,
                    start: path.start - boundary,
                    length: path.length,
                })
            }
        }
    }
}

fn consume(mut state: State, count: u64) -> Decision {
    let left = match context_index::split(&state.index, state.left, count) {
        Ok(parts) => parts.suffix,
        Err(_) => return Decision::InvalidState(state.index),
    };
    let right = match context_index::split(&state.index, state.right, count) {
        Ok(parts) => parts.suffix,
        Err(_) => return Decision::InvalidState(state.index),
    };
    state.left = left;
    state.right = right;
    state.left_front = left.path;
    state.right_front = right.path;
    Decision::Pending(state)
}

fn step(mut state: State) -> Decision {
    if state.left.path.length == 0 {
        return Decision::Equal(state.index);
    }
    let left_path = state.left_front;
    let right_path = state.right_front;
    if left_path.root == right_path.root && left_path.start == right_path.start {
        let shared = if left_path.length < right_path.length {
            left_path.length
        } else {
            right_path.length
        };
        return consume(state, shared);
    }

    let left = front(&state.index, left_path);
    let right = front(&state.index, right_path);
    match (left, right) {
        (Front::Branch(l), Front::Branch(r)) => {
            if left_path.root > right_path.root {
                state.left_front = l;
            } else {
                state.right_front = r;
            }
            Decision::Pending(state)
        }
        (Front::Branch(l), Front::Symbol(_)) => {
            state.left_front = l;
            Decision::Pending(state)
        }
        (Front::Symbol(_), Front::Branch(r)) => {
            state.right_front = r;
            Decision::Pending(state)
        }
        (Front::Symbol(l), Front::Symbol(r)) => {
            if l == r {
                consume(state, 1)
            } else {
                Decision::Different(state.index)
            }
        }
        _ => Decision::InvalidState(state.index),
    }
}

/// Spend at most one unit per frontier step. A shared interval can consume
/// many constructors in one step. A pause returns the same index and the
/// exact unresolved windows, including their partially descended fronts.
pub fn advance(mut state: State, allowance: usize) -> Report {
    let mut steps = 0;
    while steps < allowance {
        steps += 1;
        match step(state) {
            Decision::Pending(next) => state = next,
            decision => return Report { decision, steps },
        }
    }
    Report {
        decision: Decision::Pending(state),
        steps,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term_view::ScopedVar;

    fn pair(different: bool) -> (Index, View, View) {
        let mut rules = vec![Rule::Literal {
            phase: 0,
            symbols: vec![3, 7],
        }];
        for row in 0..60 {
            rules.push(Rule::Join {
                left: row,
                right: row,
            });
        }
        let shared = 60;
        let left_tail = rules.len();
        rules.push(Rule::Literal {
            phase: 0,
            symbols: vec![9, 2],
        });
        let left_root = rules.len();
        rules.push(Rule::Join {
            left: shared,
            right: left_tail,
        });
        let hole = rules.len();
        rules.push(Rule::Hole);
        let wrapped = rules.len();
        rules.push(Rule::Join {
            left: shared,
            right: hole,
        });
        let right_tail = rules.len();
        rules.push(Rule::Literal {
            phase: 0,
            symbols: vec![9, if different { 5 } else { 2 }],
        });
        let right_root = rules.len();
        rules.push(Rule::Join {
            left: wrapped,
            right: right_tail,
        });
        let Ok(index) = context_index::compile(rules, 80) else {
            panic!("valid shared grammar refused");
        };
        let leaf = Leaf::Variable(ScopedVar { scope: 5, slot: 2 });
        let left = context_index::span(&index, left_root, leaf).unwrap();
        let right = context_index::span(&index, right_root, leaf).unwrap();
        (index, left, right)
    }

    #[test]
    fn aligns_and_skips_an_exponential_shared_subtree_before_resuming() {
        let (index, left, right) = pair(false);
        let Opening::Ready(state) = start(index, left, right) else {
            panic!("valid equal shape refused");
        };
        let paused = advance(state, 3);
        assert_eq!(paused.steps, 3);
        let Decision::Pending(state) = paused.decision else {
            panic!("expected leading fronts to align");
        };
        let (l, r) = remaining(&state);
        assert_eq!(l.path.length, (1 << 61) + 2);
        assert_eq!(r.path.length, l.path.length);
        let paused = advance(state, 1);
        assert_eq!(paused.steps, 1);
        let Decision::Pending(state) = paused.decision else {
            panic!("expected common subtree to be skipped");
        };
        let (l, r) = remaining(&state);
        assert_eq!((l.path.start, l.path.length), (1 << 61, 2));
        assert_eq!((r.path.start, r.path.length), (1 << 61, 2));
        let decided = advance(state, 16);
        assert!(matches!(decided.decision, Decision::Equal(_)));
        assert!(decided.steps < 16);
    }

    #[test]
    fn compares_prefixes_and_preserves_the_distinction_between_pause_and_mismatch() {
        let (index, left, right) = pair(true);
        let front = context_index::split(&index, left, (1 << 61) + 1)
            .unwrap()
            .prefix;
        let Opening::Ready(state) = start_prefix(index, front, right) else {
            panic!("valid prefix refused");
        };
        let Report { decision, steps } = advance(state, 0);
        assert_eq!(steps, 0);
        let Decision::Pending(state) = decision else {
            panic!("zero allowance must preserve the unresolved pair");
        };
        let (l, r) = remaining(&state);
        assert_eq!(l.path.length, front.length);
        assert_eq!(r.path.length, front.length);
        let checked = advance(state, 16);
        let Decision::Equal(index) = checked.decision else {
            panic!("clash outside the requested prefix was seen");
        };
        let Opening::Ready(state) = start(index, left, right) else {
            panic!("equal dimensions should reach the actual comparison");
        };
        let checked = advance(state, 16);
        let Decision::Different(index) = checked.decision else {
            panic!("the final constructors differ");
        };
        let other = View {
            leaf: Leaf::Variable(ScopedVar { scope: 6, slot: 2 }),
            ..left
        };
        assert!(matches!(start(index, left, other), Opening::Different(_)));
    }

    #[test]
    fn equal_root_does_not_skip_different_offsets() {
        let (index, whole, _) = pair(false);
        let left = View {
            path: Segment {
                length: 2,
                ..whole.path
            },
            ..whole
        };
        let other = View {
            path: Segment {
                start: 1,
                ..left.path
            },
            ..left
        };
        let Opening::Ready(state) = start(index, left, other) else {
            panic!("both windows are valid");
        };
        let Decision::Different(index) = advance(state, 128).decision else {
            panic!("different offsets must compare their symbols");
        };
        let too_long = View {
            path: Segment {
                length: u64::MAX,
                ..left.path
            },
            ..left
        };
        assert!(matches!(
            start(index, left, too_long),
            Opening::InvalidView(_)
        ));
    }
}
