//! Periodic unary contexts with one hole and topologically ordered rules.
//!
//! An immutable period supplies the unary constructor at each rank. A window
//! is a phase and a length into its periodic sequence. All operations leave
//! the leaf and the period unexpanded.

use crate::term_view::ScopedVar;

#[derive(Clone, Copy)]
pub struct Window {
    pub phase: u64,
    pub length: u64,
}

pub enum Rule {
    Hole,
    Literal { phase: u64, symbols: Vec<u32> },
    Join { left: usize, right: usize },
}

pub enum LowerError {
    EmptyPeriod,
    RecordLimit,
    InvalidReference,
    NonPeriodic,
    LengthOverflow,
}

#[derive(Clone, Copy)]
pub enum Leaf {
    Atom(u32),
    Variable(ScopedVar),
}

#[derive(Clone, Copy)]
pub struct View {
    pub path: Window,
    pub leaf: Leaf,
}

pub enum Head {
    Constructor(u32),
    Leaf(Leaf),
}

pub enum PeriodError {
    EmptyPeriod,
}

pub enum Comparison {
    Equal,
    Different,
    ComparisonLimit,
    EmptyPeriod,
}

pub enum Residual {
    Match(View),
    NoMatch,
    ComparisonLimit,
    EmptyPeriod,
}

// Reducing both summands before the addition gives an overflow-free wrapped
// sum even when the supplied phase or displacement uses the full word.
fn advance_phase(width: u64, phase: u64, distance: u64) -> u64 {
    let phase = phase % width;
    let distance = distance % width;
    if distance >= width - phase {
        distance - (width - phase)
    } else {
        phase + distance
    }
}

fn read(period: &[u32], phase: u64, rank: u64) -> u32 {
    let index = advance_phase(period.len() as u64, phase, rank);
    period[index as usize]
}

fn join(width: u64, left: Window, right: Window) -> Result<Window, LowerError> {
    if left.length == 0 {
        return Ok(right);
    }
    if right.length == 0 {
        return Ok(left);
    }
    if advance_phase(width, left.phase, left.length) != right.phase % width {
        return Err(LowerError::NonPeriodic);
    }
    if left.length > u64::MAX - right.length {
        return Err(LowerError::LengthOverflow);
    }
    Ok(Window {
        phase: left.phase,
        length: left.length + right.length,
    })
}

fn lower_row(period: &[u32], row: &Rule, earlier: &[Window]) -> Result<Window, LowerError> {
    match row {
        Rule::Hole => Ok(Window {
            phase: 0,
            length: 0,
        }),
        Rule::Literal { phase, symbols } => {
            let mut rank = 0;
            while rank < symbols.len() {
                if symbols[rank] != read(period, *phase, rank as u64) {
                    return Err(LowerError::NonPeriodic);
                }
                rank += 1;
            }
            Ok(Window {
                phase: *phase % period.len() as u64,
                length: symbols.len() as u64,
            })
        }
        Rule::Join { left, right } => {
            if *left >= earlier.len() || *right >= earlier.len() {
                return Err(LowerError::InvalidReference);
            }
            join(period.len() as u64, earlier[*left], earlier[*right])
        }
    }
}

/// Validate and lower the grammar in source row order. The result uses one
/// record per rule and only literal rows inspect constructor symbols.
pub fn lower(
    period: &[u32],
    rules: &[Rule],
    record_limit: usize,
) -> Result<Vec<Window>, LowerError> {
    if period.is_empty() {
        return Err(LowerError::EmptyPeriod);
    }
    if rules.len() > record_limit {
        return Err(LowerError::RecordLimit);
    }
    let mut earlier = Vec::new();
    let mut index = 0;
    while index < rules.len() {
        let row = lower_row(period, &rules[index], &earlier)?;
        earlier.push(row);
        index += 1;
    }
    Ok(earlier)
}

/// Read a constructor or the leaf at its rank. Ranks beyond the leaf are absent.
pub fn at_rank(period: &[u32], view: View, rank: u64) -> Result<Option<Head>, PeriodError> {
    if period.is_empty() {
        return Err(PeriodError::EmptyPeriod);
    }
    if rank < view.path.length {
        Ok(Some(Head::Constructor(read(period, view.path.phase, rank))))
    } else if rank == view.path.length {
        Ok(Some(Head::Leaf(view.leaf)))
    } else {
        Ok(None)
    }
}

pub fn root(period: &[u32], view: View) -> Result<Option<Head>, PeriodError> {
    at_rank(period, view, 0)
}

fn drop_prefix(width: u64, target: View, length: u64) -> View {
    View {
        path: Window {
            phase: advance_phase(width, target.path.phase, length),
            length: target.path.length - length,
        },
        leaf: target.leaf,
    }
}

pub fn child(period: &[u32], view: View) -> Result<Option<View>, PeriodError> {
    if period.is_empty() {
        return Err(PeriodError::EmptyPeriod);
    }
    if view.path.length == 0 {
        Ok(None)
    } else {
        Ok(Some(drop_prefix(period.len() as u64, view, 1)))
    }
}

pub fn in_scope(view: View, scope: usize) -> View {
    match view.leaf {
        Leaf::Atom(_) => view,
        Leaf::Variable(name) => View {
            path: view.path,
            leaf: Leaf::Variable(ScopedVar {
                scope,
                slot: name.slot,
            }),
        },
    }
}

fn same_leaf(left: Leaf, right: Leaf) -> bool {
    match (left, right) {
        (Leaf::Atom(a), Leaf::Atom(b)) => a == b,
        (Leaf::Variable(a), Leaf::Variable(b)) => a.scope == b.scope && a.slot == b.slot,
        _ => false,
    }
}

fn comparison_count(left_width: u64, right_width: u64, length: u64) -> u64 {
    if left_width <= length / right_width {
        left_width * right_width
    } else {
        length
    }
}

fn compare_paths(
    left_period: &[u32],
    left: Window,
    right_period: &[u32],
    right: Window,
    comparison_limit: u64,
) -> Comparison {
    if left.length != right.length {
        return Comparison::Different;
    }
    // Both periods divide their product. Every remaining index has the same
    // pair of symbols as the index given by its remainder modulo that product.
    let count = comparison_count(
        left_period.len() as u64,
        right_period.len() as u64,
        left.length,
    );
    if count > comparison_limit {
        return Comparison::ComparisonLimit;
    }
    let mut rank = 0;
    while rank < count {
        if read(left_period, left.phase, rank) != read(right_period, right.phase, rank) {
            return Comparison::Different;
        }
        rank += 1;
    }
    Comparison::Equal
}

pub fn same(
    left_period: &[u32],
    left: View,
    right_period: &[u32],
    right: View,
    comparison_limit: u64,
) -> Comparison {
    if left_period.is_empty() || right_period.is_empty() {
        return Comparison::EmptyPeriod;
    }
    if !same_leaf(left.leaf, right.leaf) {
        return Comparison::Different;
    }
    compare_paths(
        left_period,
        left.path,
        right_period,
        right.path,
        comparison_limit,
    )
}

/// Consume the matching prefix of a view, keeping the target's scoped leaf.
pub fn prefix_residual(
    prefix_period: &[u32],
    prefix: Window,
    target_period: &[u32],
    target: View,
    comparison_limit: u64,
) -> Residual {
    if prefix_period.is_empty() || target_period.is_empty() {
        return Residual::EmptyPeriod;
    }
    if prefix.length > target.path.length {
        return Residual::NoMatch;
    }
    let path = Window {
        phase: target.path.phase,
        length: prefix.length,
    };
    match compare_paths(prefix_period, prefix, target_period, path, comparison_limit) {
        Comparison::Equal => Residual::Match(drop_prefix(
            target_period.len() as u64,
            target,
            prefix.length,
        )),
        Comparison::Different => Residual::NoMatch,
        Comparison::ComparisonLimit => Residual::ComparisonLimit,
        Comparison::EmptyPeriod => Residual::EmptyPeriod,
    }
}

/// Source conversion needs one node for the leaf and two per constructor.
/// Reserve that charge before any caller requests expansion.
pub fn conversion_charge(view: View, node_limit: u64) -> Option<u64> {
    if node_limit == 0 || view.path.length > (node_limit - 1) / 2 {
        None
    } else {
        Some(2 * view.path.length + 1)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn powers(doublings: usize) -> Vec<Rule> {
        let mut rules = vec![Rule::Literal {
            phase: 0,
            symbols: vec![3, 8],
        }];
        for index in 0..doublings {
            rules.push(Rule::Join {
                left: index,
                right: index,
            });
        }
        rules
    }

    #[test]
    fn mixed_symbols_remain_compressed_through_equality_navigation_and_matching() {
        let period = [3, 8];
        let shifted = [8, 3, 8, 3];
        let rules = powers(62);
        let Ok(table) = lower(&period, &rules, 63) else {
            panic!("expected an aligned grammar");
        };
        assert_eq!(table.len(), 63);
        assert_eq!(table[62].length, 1 << 63);

        let view = View {
            path: table[62],
            leaf: Leaf::Variable(ScopedVar { scope: 4, slot: 2 }),
        };
        let other = View {
            path: Window {
                phase: 1,
                length: 1 << 63,
            },
            leaf: view.leaf,
        };
        assert!(matches!(
            same(&period, view, &shifted, other, 8),
            Comparison::Equal
        ));
        assert!(matches!(
            same(&period, view, &shifted, other, 7),
            Comparison::ComparisonLimit
        ));
        assert!(matches!(
            same(&period, in_scope(view, 5), &shifted, other, 0),
            Comparison::Different
        ));
        assert!(matches!(
            root(&period, view),
            Ok(Some(Head::Constructor(3)))
        ));
        let Ok(Some(child)) = child(&period, view) else {
            panic!("expected a compressed child");
        };
        assert!(matches!(
            root(&period, child),
            Ok(Some(Head::Constructor(8)))
        ));
        assert!(matches!(
            at_rank(&period, view, 1 << 63),
            Ok(Some(Head::Leaf(Leaf::Variable(ScopedVar {
                scope: 4,
                slot: 2
            }))))
        ));
        assert!(matches!(at_rank(&period, view, (1 << 63) + 1), Ok(None)));

        let prefix = Window {
            phase: 0,
            length: (1 << 62) + 1,
        };
        let Residual::Match(tail) = prefix_residual(&period, prefix, &shifted, other, 8) else {
            panic!("expected a compressed residual");
        };
        assert_eq!(tail.path.length, (1 << 62) - 1);
        assert!(matches!(
            root(&shifted, tail),
            Ok(Some(Head::Constructor(8)))
        ));
        assert!(matches!(
            tail.leaf,
            Leaf::Variable(ScopedVar { scope: 4, slot: 2 })
        ));
        assert_eq!(conversion_charge(view, u64::MAX), None);
        assert_eq!(conversion_charge(child, u64::MAX), Some(u64::MAX));
    }

    #[test]
    fn bounds_and_unsupported_inputs_have_distinct_results() {
        let period = [3, 8];
        assert!(matches!(
            lower(&period, &powers(63), 64),
            Err(LowerError::LengthOverflow)
        ));
        assert!(matches!(
            lower(&period, &powers(50), 50),
            Err(LowerError::RecordLimit)
        ));
        assert!(matches!(
            lower(&[], &[Rule::Hole], 1),
            Err(LowerError::EmptyPeriod)
        ));
        assert!(matches!(
            lower(&period, &[Rule::Join { left: 0, right: 0 }], 1),
            Err(LowerError::InvalidReference)
        ));
        let unaligned = [
            Rule::Literal {
                phase: 0,
                symbols: vec![3],
            },
            Rule::Join { left: 0, right: 0 },
        ];
        assert!(matches!(
            lower(&period, &unaligned, 2),
            Err(LowerError::NonPeriodic)
        ));
        assert_eq!(
            advance_phase(u64::MAX, u64::MAX - 1, u64::MAX - 1),
            u64::MAX - 2
        );
        assert_eq!(comparison_count(u64::MAX, u64::MAX, 299), 299);
        assert_eq!(comparison_count(u64::MAX, 1, u64::MAX), u64::MAX);
    }
}
