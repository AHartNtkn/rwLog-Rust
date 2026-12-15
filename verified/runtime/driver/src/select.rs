//! Detect finite recursive demands in one forward pass over the checked graph.
//! A call to a body we have yet to visit carries no bound. A meet can still
//! bound the demand through its other input.
use crate::closure::{admissible, Extent};
use crate::family::{leaf, Cell, Record, Source};

fn marked(bits: &[bool], index: usize) -> bool {
    crate::closure::marked(bits, index)
}

fn bounded(bits: &[bool], record: Record, ground: bool) -> bool {
    let (op, x, y, _, _) = record;
    match op {
        0 => true,
        1 => ground,
        2 | 4 => marked(bits, x) && marked(bits, y),
        3 => marked(bits, x) || marked(bits, y),
        5 | 6 => marked(bits, x),
        _ => false,
    }
}

fn supported<S: Source>(source: &S, record: Record) -> bool {
    let (op, x, y, first, end) = record;
    if op != 1 {
        return true;
    }
    first == end && !matches!(leaf(source.terms(), source.ground(), x, y), Cell::Open)
}

fn right_leaf<S: Source>(source: &S, record: Record) -> bool {
    record.0 != 4 || matches!(source.record(record.2), Some((1, _, _, _, _)))
}

pub fn recursive<S: Source + Extent>(source: &S, root: usize) -> bool {
    let n = source.nodes();
    let d = source.terms().len();
    if d == usize::MAX {
        return false;
    }
    let w = d + 1;
    if n > usize::MAX / w / w / w / 32 {
        return false;
    }
    let mut bits = Vec::new();
    let mut cycle = false;
    let mut all_ground = true;
    let mut right_leaves = true;
    let mut i = 0;
    while i < n {
        let Some(record) = source.record(i) else {
            cycle = false;
            break;
        };
        if !supported(source, record) {
            cycle = false;
            break;
        }
        if record.0 == 6 && record.1 >= i {
            cycle = true;
        }
        let ground = admissible(source.ground(), record);
        all_ground = all_ground && ground;
        right_leaves = right_leaves && right_leaf(source, record);
        let bit = bounded(&bits, record, ground);
        bits.push(bit);
        i += 1;
    }
    cycle && (all_ground || (right_leaves && marked(&bits, root)))
}
