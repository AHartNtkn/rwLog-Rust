//! One-hole matching over checked periodic unary contexts.

use crate::{
    context_grammar::{prefix_residual, Leaf, Residual, View},
    term_view::ScopedVar,
};

pub struct Binding {
    pub variable: ScopedVar,
    pub value: View,
}

pub enum Outcome {
    Unsupported,
    NoMatch,
    ComparisonLimit,
    EmptyPeriod,
    Bound(Binding),
}

fn shares_hole(variable: ScopedVar, target: Leaf) -> bool {
    match target {
        Leaf::Atom(_) => false,
        Leaf::Variable(rigid) => variable.scope == rigid.scope && variable.slot == rigid.slot,
    }
}

/// Match a periodic prefix around an unbound scoped hole against a target
/// with an atomic or rigidly scoped leaf. The returned value uses the original
/// target period, and its leaf is copied unchanged.
pub fn match_periodic(
    pattern_period: &[u32],
    pattern: View,
    target_period: &[u32],
    target: View,
    comparison_limit: u64,
) -> Outcome {
    let Leaf::Variable(variable) = pattern.leaf else {
        return Outcome::Unsupported;
    };
    if shares_hole(variable, target.leaf) {
        return Outcome::Unsupported;
    }

    match prefix_residual(
        pattern_period,
        pattern.path,
        target_period,
        target,
        comparison_limit,
    ) {
        Residual::Match(value) => Outcome::Bound(Binding { variable, value }),
        Residual::NoMatch => Outcome::NoMatch,
        Residual::ComparisonLimit => Outcome::ComparisonLimit,
        Residual::EmptyPeriod => Outcome::EmptyPeriod,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::context_grammar::{at_rank, lower, Head, Rule, Window};

    #[test]
    fn mixed_doubling_binds_a_scoped_hole_without_expansion() {
        let period = [8, 3, 8, 3];
        let mut rules = vec![Rule::Literal {
            phase: 1,
            symbols: vec![3, 8, 3, 8],
        }];
        for index in 0..61 {
            rules.push(Rule::Join {
                left: index,
                right: index,
            });
        }
        let Ok(rows) = lower(&period, &rules, 62) else {
            panic!("expected a compressed target");
        };
        assert_eq!(rows[61].length, 1 << 63);
        let variable = ScopedVar { scope: 4, slot: 2 };
        let pattern = View {
            path: Window {
                phase: 0,
                length: (1 << 62) + 1,
            },
            leaf: Leaf::Variable(variable),
        };
        let target = View {
            path: rows[61],
            leaf: Leaf::Variable(ScopedVar { scope: 6, slot: 2 }),
        };
        let Outcome::Bound(binding) = match_periodic(&[3, 8], pattern, &period, target, 8) else {
            panic!("expected a compressed residual binding");
        };
        assert_eq!(binding.variable.scope, 4);
        assert_eq!(binding.variable.slot, 2);
        assert_eq!(binding.value.path.phase, 2);
        assert_eq!(binding.value.path.length, (1 << 62) - 1);
        assert!(matches!(
            at_rank(&period, binding.value, 0),
            Ok(Some(Head::Constructor(8)))
        ));
        assert!(matches!(
            at_rank(&period, binding.value, binding.value.path.length),
            Ok(Some(Head::Leaf(Leaf::Variable(ScopedVar {
                scope: 6,
                slot: 2
            }))))
        ));
    }

    #[test]
    fn refusal_and_mismatch_are_distinct() {
        let pattern = View {
            path: Window {
                phase: 0,
                length: 4,
            },
            leaf: Leaf::Variable(ScopedVar { scope: 7, slot: 3 }),
        };
        let target = View {
            path: Window {
                phase: 0,
                length: 8,
            },
            leaf: Leaf::Atom(17),
        };
        assert!(matches!(
            match_periodic(&[3, 8], pattern, &[8, 3], target, 4),
            Outcome::NoMatch
        ));
        assert!(matches!(
            match_periodic(&[3, 8], pattern, &[3, 8], target, 3),
            Outcome::ComparisonLimit
        ));
        assert!(matches!(
            match_periodic(&[], pattern, &[3, 8], target, 4),
            Outcome::EmptyPeriod
        ));
        assert!(matches!(
            match_periodic(&[3, 8], target, &[3, 8], target, 4),
            Outcome::Unsupported
        ));
        assert!(matches!(
            match_periodic(
                &[3, 8],
                pattern,
                &[3, 8],
                View {
                    leaf: pattern.leaf,
                    ..target
                },
                4
            ),
            Outcome::Unsupported
        ));
        assert!(matches!(
            match_periodic(&[3, 8], pattern, &[3, 8], target, 4),
            Outcome::Bound(Binding {
                value: View {
                    leaf: Leaf::Atom(17),
                    ..
                },
                ..
            })
        ));
    }
}
