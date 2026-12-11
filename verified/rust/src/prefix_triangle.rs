//! Finite ground triangle recognition using the checked positional prefix index.

use crate::{
    eval::{Answers, Expr},
    finite_closure::{adjacency, empty_membership, fits_capacity, mark_closing_facts, Fact},
    finite_plan::{make_answers, read_facts},
    prefix_join::{Check, Final, Frame, Index, Node, Seal, SeekWork, Start, Test, TestWork},
    producer_streams::MAX_SLOTS,
    store::{Node as TermNode, Store, Tbl, TermId},
};

pub enum Outcome {
    Complete {
        answers: Answers,
        indexed_prefixes: usize,
        filter_checks: usize,
        seeks: SeekWork,
        tests: TestWork,
    },
    Unsupported,
    CapacityLimit,
}

struct GroundInput {
    vertices: Vec<TermId>,
    left: Vec<Fact>,
    middle: Vec<Fact>,
    closing: Vec<Fact>,
}

fn read_ground(arena: &mut Store, left: &Expr, middle: &Expr, right: &Expr) -> Option<GroundInput> {
    arena.clear(Tbl::A);
    let mut vertices = Vec::new();
    let mut ab = Vec::new();
    let mut bc = Vec::new();
    let mut ac = Vec::new();
    if !read_facts(arena, &mut vertices, &mut ab, left)
        || !read_facts(arena, &mut vertices, &mut bc, middle)
        || !read_facts(arena, &mut vertices, &mut ac, right)
    {
        return None;
    }
    Some(GroundInput {
        vertices,
        left: ab,
        middle: bc,
        closing: ac,
    })
}

struct Headers {
    nodes: Vec<Node>,
    front: Vec<usize>,
    indexed: usize,
}

/// Reserve the prefix records and assign every compatible row its final
/// range. A record cap is checked before growing an index or its payload.
fn headers(left: &[Fact], adjacency: &[Vec<usize>], cap: usize) -> Option<Headers> {
    if left.len() >= cap {
        return None;
    }
    let first_leaf = left.len() + 1;
    let mut nodes = Vec::new();
    nodes.push(Node {
        parent: 0,
        first_child: 1,
        end_child: first_leaf,
        accept: false,
    });
    let mut front = Vec::new();
    let mut next = first_leaf;
    let mut index = 0;
    while index < left.len() {
        let width = adjacency[left[index].1].len();
        if width > cap - next {
            break;
        }
        front.push(index + 1);
        let end = next + width;
        nodes.push(Node {
            parent: 0,
            first_child: next,
            end_child: end,
            accept: false,
        });
        next = end;
        index += 1;
    }
    if index == left.len() {
        Some(Headers {
            nodes,
            front,
            indexed: next,
        })
    } else {
        None
    }
}

fn add_leaf_row(
    nodes: &mut Vec<Node>,
    payload: &mut Vec<Fact>,
    parent: usize,
    edge_start: usize,
    targets: &[usize],
    closing: &[bool],
    size: usize,
    indexed: usize,
) {
    let mut next = 0;
    while next < targets.len() {
        let target = targets[next];
        let keep = closing[edge_start * size + target];
        nodes.push(Node {
            parent,
            first_child: indexed,
            end_child: indexed,
            accept: keep,
        });
        payload.push((edge_start, target));
        next += 1;
    }
}

fn fill_leaves(
    nodes: &mut Vec<Node>,
    left: &[Fact],
    adjacency: &[Vec<usize>],
    closing: &[bool],
    size: usize,
    indexed: usize,
) -> Vec<Fact> {
    let mut payload = Vec::new();
    let mut index = 0;
    while index < left.len() {
        let (source, key) = left[index];
        add_leaf_row(
            nodes,
            &mut payload,
            index + 1,
            source,
            &adjacency[key],
            closing,
            size,
            indexed,
        );
        index += 1;
    }
    payload
}

fn collect(mut cursor: Final, payload: &[Fact], offset: usize) -> (Vec<Fact>, TestWork) {
    let mut projected = Vec::new();
    loop {
        match cursor.test_next() {
            Test::Complete => break,
            Test::Candidate { position, accepted } => {
                if accepted {
                    projected.push(payload[position - offset]);
                }
            }
        }
    }
    (projected, cursor.work())
}

fn solve(
    arena: &mut Store,
    input: GroundInput,
    pair_capacity: usize,
    record_capacity: usize,
) -> Outcome {
    let GroundInput {
        vertices,
        left,
        middle,
        closing,
    } = input;
    let size = vertices.len();
    if pair_capacity > MAX_SLOTS
        || record_capacity > MAX_SLOTS
        || !fits_capacity(size, pair_capacity)
    {
        return Outcome::CapacityLimit;
    }
    let rows = adjacency(size, &middle);
    let Some(Headers {
        mut nodes,
        front,
        indexed,
    }) = headers(&left, &rows, record_capacity)
    else {
        return Outcome::CapacityLimit;
    };
    let slots = size * size;
    let mut contains = empty_membership(slots);
    mark_closing_facts(size, &closing, &mut contains);
    let offset = nodes.len();
    let payload = fill_leaves(&mut nodes, &left, &rows, &contains, size, indexed);
    let Check::Ready(index) = Index::check(nodes) else {
        return Outcome::Unsupported;
    };
    let seek_budget = front.len();
    let Start::Ready(frame) = Frame::start(index, front) else {
        return Outcome::Unsupported;
    };
    let frame = frame.advance(seek_budget);
    let seeks = frame.work();
    let Seal::Ready(cursor) = frame.seal() else {
        return Outcome::Unsupported;
    };
    let (facts, tests) = collect(cursor, &payload, offset);
    let nil = arena.alloc(TermNode::Nil);
    Outcome::Complete {
        answers: make_answers(&facts, &vertices, nil),
        indexed_prefixes: indexed,
        filter_checks: payload.len(),
        seeks,
        tests,
    }
}

/// Recognize `(AB ; BC) ∩ AC` over finite unconstrained ground relations.
/// Only matching middle positions become leaf candidates. The index stores
/// one checked closing-membership bit per leaf.
pub fn try_join(
    arena: &mut Store,
    query: &Expr,
    pair_capacity: usize,
    record_capacity: usize,
) -> Outcome {
    let Expr::And(sequential, right) = query else {
        return Outcome::Unsupported;
    };
    let Expr::Seq(left, middle) = &**sequential else {
        return Outcome::Unsupported;
    };
    let Some(input) = read_ground(arena, left, middle, right) else {
        return Outcome::Unsupported;
    };
    solve(arena, input, pair_capacity, record_capacity)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::Span;

    fn span(l: TermId, r: TermId, c: TermId) -> Expr {
        Expr::Span(Span { l, r, c })
    }

    #[test]
    fn ground_triangle_seeks_sparse_rows_and_tests_their_actual_candidates() {
        let mut arena = Store::new();
        let x = arena.alloc(TermNode::Sym(0));
        let middle = arena.alloc(TermNode::Sym(1));
        let dead = arena.alloc(TermNode::Sym(2));
        let z = arena.alloc(TermNode::Sym(3));
        let rejected = arena.alloc(TermNode::Sym(4));
        let nil = arena.alloc(TermNode::Nil);
        let left = Expr::Or(Box::new(span(x, dead, nil)), Box::new(span(x, middle, nil)));
        let middle = Expr::Or(
            Box::new(span(middle, z, nil)),
            Box::new(span(middle, rejected, nil)),
        );
        let query = Expr::And(
            Box::new(Expr::Seq(Box::new(left), Box::new(middle))),
            Box::new(span(x, z, nil)),
        );
        assert!(matches!(
            try_join(&mut arena, &query, 25, 4),
            Outcome::CapacityLimit
        ));
        let Outcome::Complete {
            answers: Answers::Cons(answer, rest),
            indexed_prefixes,
            filter_checks,
            seeks,
            tests,
        } = try_join(&mut arena, &query, 25, 5)
        else {
            panic!("the five-record trie should complete");
        };
        assert!(arena.same(x, answer.l) && arena.same(z, answer.r));
        assert!(matches!(*rest, Answers::Nil));
        assert_eq!(indexed_prefixes, 5);
        assert_eq!(filter_checks, 2);
        assert_eq!(
            seeks,
            SeekWork {
                seeks: 2,
                empty_seeks: 1,
                returned: 2
            }
        );
        assert_eq!(
            tests,
            TestWork {
                tested: 2,
                failed: 1
            }
        );
    }
}
