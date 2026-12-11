//! Match a fixed unary prefix over a checked nonuniform context index.

use crate::{
    context_grammar::{Head, Leaf},
    context_index::{self, Index, NavigationError, View},
    term_view::ScopedVar,
};

pub struct Binding {
    pub variable: ScopedVar,
    pub value: View,
}

pub enum Outcome {
    Bound(Binding),
    NoMatch,
    Unsupported,
    InvalidView,
    ComparisonLimit,
    VisitLimit,
}

pub struct Report {
    pub outcome: Outcome,
    pub compared: usize,
    pub visited: usize,
}

enum Comparison {
    Same,
    Different,
    VisitLimit,
    InvalidView,
}

struct Scan {
    status: Comparison,
    compared: usize,
    remaining: usize,
}

fn shares_hole(hole: ScopedVar, leaf: Leaf) -> bool {
    match leaf {
        Leaf::Atom(_) => false,
        Leaf::Variable(rigid) => rigid.scope == hole.scope && rigid.slot == hole.slot,
    }
}

fn scan(index: &Index, target: View, prefix: &[u32], mut remaining: usize) -> Scan {
    let mut compared = 0;
    while compared < prefix.len() {
        let probe = context_index::at_rank(index, target, compared as u64, remaining);
        remaining -= probe.visited;
        let symbol = match probe.head {
            Ok(Some(Head::Constructor(symbol))) => symbol,
            Err(NavigationError::VisitLimit) => {
                return Scan {
                    status: Comparison::VisitLimit,
                    compared,
                    remaining,
                };
            }
            _ => {
                return Scan {
                    status: Comparison::InvalidView,
                    compared,
                    remaining,
                };
            }
        };
        let expected = prefix[compared];
        compared += 1;
        if symbol != expected {
            return Scan {
                status: Comparison::Different,
                compared,
                remaining,
            };
        }
    }
    Scan {
        status: Comparison::Same,
        compared,
        remaining,
    }
}

/// Match the literal constructor prefix around an open scoped hole. The
/// returned suffix uses the original target index and keeps the rigid leaf.
/// Comparison capacity is checked before probing. All comparisons share
/// one grammar-visit budget, and probing never expands a rule.
pub fn match_prefix(
    index: &Index,
    prefix: &[u32],
    hole: ScopedVar,
    target: View,
    comparison_limit: usize,
    visit_limit: usize,
) -> Report {
    if shares_hole(hole, target.leaf) {
        return Report {
            outcome: Outcome::Unsupported,
            compared: 0,
            visited: 0,
        };
    }
    let parts = match context_index::split(index, target, prefix.len() as u64) {
        Ok(parts) => parts,
        Err(error) => {
            let outcome = match error {
                NavigationError::OutsideView => Outcome::NoMatch,
                NavigationError::InvalidView => Outcome::InvalidView,
                NavigationError::VisitLimit => Outcome::VisitLimit,
            };
            return Report {
                outcome,
                compared: 0,
                visited: 0,
            };
        }
    };
    if prefix.len() > comparison_limit {
        return Report {
            outcome: Outcome::ComparisonLimit,
            compared: 0,
            visited: 0,
        };
    }
    let result = scan(index, target, prefix, visit_limit);
    let outcome = match result.status {
        Comparison::Same => Outcome::Bound(Binding {
            variable: hole,
            value: parts.suffix,
        }),
        Comparison::Different => Outcome::NoMatch,
        Comparison::VisitLimit => Outcome::VisitLimit,
        Comparison::InvalidView => Outcome::InvalidView,
    };
    Report {
        outcome,
        compared: result.compared,
        visited: visit_limit - result.remaining,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::context_grammar::Rule;

    fn power(rules: &mut Vec<Rule>, symbols: Vec<u32>, log: usize) -> usize {
        let mut row = rules.len();
        rules.push(Rule::Literal { phase: 0, symbols });
        for _ in 0..log {
            let next = rules.len();
            rules.push(Rule::Join {
                left: row,
                right: row,
            });
            row = next;
        }
        row
    }

    fn seam() -> (Index, View) {
        let mut rules = Vec::new();
        let left = power(&mut rules, vec![1, 2], 60);
        let right = power(&mut rules, vec![3, 1], 59);
        let seam = rules.len();
        rules.push(Rule::Literal {
            phase: 0,
            symbols: vec![4, 3, 2],
        });
        let flank = rules.len();
        rules.push(Rule::Join { left: seam, right });
        let root = rules.len();
        rules.push(Rule::Join { left, right: flank });
        let Ok(index) = context_index::compile(rules, 128) else {
            panic!("nonuniform grammar should compile");
        };
        let leaf = Leaf::Variable(ScopedVar { scope: 6, slot: 2 });
        let whole = context_index::span(&index, root, leaf).unwrap();
        let window = context_index::split(&index, whole, (1 << 61) - 1)
            .unwrap()
            .suffix;
        (index, window)
    }

    #[test]
    fn fixed_prefix_crosses_a_nonuniform_seam_and_keeps_the_scoped_suffix() {
        let (index, target) = seam();
        let hole = ScopedVar { scope: 4, slot: 2 };
        let report = match_prefix(&index, &[2, 4, 3, 2, 3], hole, target, 5, 160);
        let Outcome::Bound(binding) = report.outcome else {
            panic!("expected a prefix match across the seam");
        };
        assert_eq!((binding.variable.scope, binding.variable.slot), (4, 2));
        assert_eq!(binding.value.path.root, target.path.root);
        assert_eq!(binding.value.path.start, (1 << 61) + 4);
        assert_eq!(binding.value.path.length, (1 << 60) - 1);
        assert_eq!(report.compared, 5);
        assert_eq!(report.visited, 133);
        assert!(matches!(
            context_index::root(&index, binding.value, 65).head,
            Ok(Some(Head::Constructor(1)))
        ));
        assert!(matches!(
            context_index::at_rank(&index, binding.value, binding.value.path.length, 0).head,
            Ok(Some(Head::Leaf(Leaf::Variable(ScopedVar {
                scope: 6,
                slot: 2
            }))))
        ));
    }

    #[test]
    fn distinguishes_comparison_cap_visit_cap_mismatch_and_invalid_windows() {
        let (index, target) = seam();
        let hole = ScopedVar { scope: 4, slot: 2 };
        let short = match_prefix(&index, &[2, 4, 3], hole, target, 2, 160);
        assert!(matches!(short.outcome, Outcome::ComparisonLimit));
        assert_eq!((short.compared, short.visited), (0, 0));
        let work = match_prefix(&index, &[2, 4, 3], hole, target, 3, 63);
        assert!(matches!(work.outcome, Outcome::VisitLimit));
        assert_eq!((work.compared, work.visited), (1, 63));
        let different = match_prefix(&index, &[2, 1], hole, target, 2, 160);
        assert!(matches!(different.outcome, Outcome::NoMatch));
        assert_eq!(different.compared, 2);
        let unknown = match_prefix(&index, &[], ScopedVar { scope: 6, slot: 2 }, target, 0, 0);
        assert!(matches!(unknown.outcome, Outcome::Unsupported));
        let empty = match_prefix(&index, &[], hole, target, 0, 0);
        assert!(matches!(empty.outcome, Outcome::Bound(binding)
            if binding.value.path.start == target.path.start));
        assert_eq!((empty.compared, empty.visited), (0, 0));
        let leaf = context_index::split(&index, target, target.path.length)
            .unwrap()
            .suffix;
        let too_long = match_prefix(&index, &[2], hole, leaf, 0, 0);
        assert!(matches!(too_long.outcome, Outcome::NoMatch));
        let invalid = View {
            path: context_index::Segment {
                length: u64::MAX,
                ..target.path
            },
            ..target
        };
        assert!(matches!(
            match_prefix(&index, &[2], hole, invalid, 1, 0).outcome,
            Outcome::InvalidView
        ));
    }
}
