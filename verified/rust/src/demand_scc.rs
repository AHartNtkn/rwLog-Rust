//! Bounded completion of a seedless reachable group of dense definition keys.

use crate::{eval::Expr, finite_closure::empty_membership};

pub enum Refusal {
    Unsupported,
    InvalidName,
    WorkLimit,
}

pub enum Outcome {
    Empty(Vec<usize>),
    Refused(Refusal),
    CapacityLimit,
}

pub struct Observation {
    pub outcome: Outcome,
    pub inspected: usize,
}

struct Walk {
    seen: Vec<bool>,
    keys: Vec<usize>,
    inspected: usize,
}

fn refuse(reason: Refusal, inspected: usize) -> Observation {
    Observation {
        outcome: Outcome::Refused(reason),
        inspected,
    }
}

fn enqueue(walk: &mut Walk, key: usize) {
    if !walk.seen[key] {
        walk.seen[key] = true;
        walk.keys.push(key);
    }
}

fn scan(expr: &Expr, fuel: usize, mut walk: Walk) -> (Option<Refusal>, Walk) {
    if walk.inspected == fuel {
        return (Some(Refusal::WorkLimit), walk);
    }
    walk.inspected += 1;
    match expr {
        Expr::Zero => (None, walk),
        Expr::Call(key) => {
            if *key >= walk.seen.len() {
                return (Some(Refusal::InvalidName), walk);
            }
            enqueue(&mut walk, *key);
            (None, walk)
        }
        Expr::Or(left, right) => {
            let (reason, walk) = scan(left, fuel, walk);
            match reason {
                None => scan(right, fuel, walk),
                Some(reason) => (Some(reason), walk),
            }
        }
        Expr::Span(_) | Expr::Seq(_, _) | Expr::And(_, _) | Expr::Conv(_) => {
            (Some(Refusal::Unsupported), walk)
        }
    }
}

fn traverse(definitions: &[Expr], fuel: usize, mut walk: Walk) -> Observation {
    let mut cursor = 0;
    while cursor < walk.keys.len() {
        let key = walk.keys[cursor];
        let (reason, next) = scan(&definitions[key], fuel, walk);
        walk = next;
        if let Some(reason) = reason {
            return refuse(reason, walk.inspected);
        }
        cursor += 1;
    }
    Observation {
        outcome: Outcome::Empty(walk.keys),
        inspected: walk.inspected,
    }
}

/// Try to close all the call's reachable keys together. The capacity bounds
/// the dense index, and fuel charges one visited body node, including each
/// duplicate call and each visited sibling under a union.
pub fn try_close(definitions: &[Expr], query: &Expr, capacity: usize, fuel: usize) -> Observation {
    let Expr::Call(key) = *query else {
        return refuse(Refusal::Unsupported, 0);
    };
    if definitions.len() > capacity {
        return Observation {
            outcome: Outcome::CapacityLimit,
            inspected: 0,
        };
    }
    if key >= definitions.len() {
        return refuse(Refusal::InvalidName, 0);
    }

    let mut walk = Walk {
        seen: empty_membership(definitions.len()),
        keys: Vec::new(),
        inspected: 0,
    };
    enqueue(&mut walk, key);
    traverse(definitions, fuel, walk)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn union(left: Expr, right: Expr) -> Expr {
        Expr::Or(Box::new(left), Box::new(right))
    }

    #[test]
    fn closes_a_mutual_cycle_and_its_zero_exit() {
        let defs = [
            union(Expr::Call(1), Expr::Call(2)),
            union(Expr::Call(0), Expr::Zero),
            Expr::Zero,
            Expr::Conv(Box::new(Expr::Zero)),
        ];
        let closed = try_close(&defs, &Expr::Call(0), 4, 7);
        let Outcome::Empty(keys) = closed.outcome else {
            panic!("every reachable key is seedless");
        };
        assert_eq!(closed.inspected, 7);
        assert_eq!(keys, [0, 1, 2]);
        let short = try_close(&defs, &Expr::Call(0), 4, 6);
        assert_eq!(short.inspected, 6);
        assert!(matches!(
            short.outcome,
            Outcome::Refused(Refusal::WorkLimit)
        ));
    }

    #[test]
    fn pays_both_duplicate_siblings_but_scans_the_target_once() {
        let defs = [union(Expr::Call(1), Expr::Call(1)), Expr::Zero];
        let closed = try_close(&defs, &Expr::Call(0), 2, 4);
        assert_eq!(closed.inspected, 4);
        assert!(matches!(closed.outcome, Outcome::Empty(keys) if keys == [0, 1]));
    }

    #[test]
    fn sibling_refusals_record_actual_work() {
        let defs = [
            union(Expr::Call(0), Expr::Conv(Box::new(Expr::Zero))),
            union(Expr::Zero, Expr::Call(2)),
        ];
        let short = try_close(&defs, &Expr::Call(0), 2, 2);
        assert_eq!(short.inspected, 2);
        assert!(matches!(
            short.outcome,
            Outcome::Refused(Refusal::WorkLimit)
        ));

        let unsupported = try_close(&defs, &Expr::Call(0), 2, 8);
        assert_eq!(unsupported.inspected, 3);
        assert!(matches!(
            unsupported.outcome,
            Outcome::Refused(Refusal::Unsupported)
        ));

        let invalid = try_close(&defs, &Expr::Call(1), 2, 8);
        assert_eq!(invalid.inspected, 3);
        assert!(matches!(
            invalid.outcome,
            Outcome::Refused(Refusal::InvalidName)
        ));

        let cap = try_close(&defs, &Expr::Call(0), 1, 8);
        assert_eq!(cap.inspected, 0);
        assert!(matches!(cap.outcome, Outcome::CapacityLimit));
    }
}
