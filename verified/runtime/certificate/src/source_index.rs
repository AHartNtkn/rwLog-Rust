//! Check the ordered descriptor index and ground flags of the source term DAG.

use crate::source::{TermRecord, APPLICATION, SYMBOL, VARIABLE};

fn less(left: TermRecord, right: TermRecord) -> bool {
    if left.0 != right.0 {
        left.0 < right.0
    } else if left.1 != right.1 {
        left.1 < right.1
    } else {
        left.2 < right.2
    }
}

pub(crate) fn check_order(terms: &[TermRecord], order: &[usize]) -> bool {
    if terms.len() != order.len() {
        return false;
    }
    let mut previous = None;
    let mut index = 0;
    while index < order.len() {
        let Some(&record) = terms.get(order[index]) else {
            return false;
        };
        if let Some(before) = previous {
            if !less(before, record) {
                return false;
            }
        }
        previous = Some(record);
        index += 1;
    }
    true
}

pub(crate) fn check_ground(terms: &[TermRecord], ground: &[bool], symbol_count: usize) -> bool {
    if terms.len() != ground.len() {
        return false;
    }
    let mut index = 0;
    while index < terms.len() {
        let expected = match terms[index] {
            (VARIABLE, _, 0) => false,
            (SYMBOL, symbol, 0) if symbol < symbol_count => true,
            (APPLICATION, left, right) if left < index && right < index => {
                ground[left] && ground[right]
            }
            _ => return false,
        };
        if expected != ground[index] {
            return false;
        }
        index += 1;
    }
    true
}
