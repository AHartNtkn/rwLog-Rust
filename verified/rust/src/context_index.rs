//! Direct navigation of nonuniform unary straight-line context grammars.

use crate::context_grammar::{Head, Leaf, Rule};

pub struct Index {
    pub(crate) rules: Vec<Rule>,
    pub(crate) lengths: Vec<u64>,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum CompileError {
    RecordLimit,
    InvalidReference,
    LengthOverflow,
}

#[derive(Clone, Copy)]
pub struct Segment {
    pub root: usize,
    pub start: u64,
    pub length: u64,
}

#[derive(Clone, Copy)]
pub struct View {
    pub path: Segment,
    pub leaf: Leaf,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum NavigationError {
    InvalidView,
    OutsideView,
    VisitLimit,
}

pub struct Split {
    pub prefix: Segment,
    pub suffix: View,
}

pub struct Probe {
    pub head: Result<Option<Head>, NavigationError>,
    pub visited: usize,
}

pub(crate) const MAX_RECORDS: usize = isize::MAX as usize / 128;

fn row_length(row: &Rule, prior: &[u64]) -> Result<u64, CompileError> {
    match row {
        Rule::Hole => Ok(0),
        Rule::Literal { symbols, .. } => Ok(symbols.len() as u64),
        Rule::Join { left, right } => {
            if *left >= prior.len() || *right >= prior.len() {
                return Err(CompileError::InvalidReference);
            }
            let left = prior[*left];
            let right = prior[*right];
            if left > u64::MAX - right {
                return Err(CompileError::LengthOverflow);
            }
            Ok(left + right)
        }
    }
}

/// Build one length per original rule. Literal vectors are retained as supplied.
/// The phase annotation is relevant to periodic lowering only.
pub fn compile(rules: Vec<Rule>, record_limit: usize) -> Result<Index, CompileError> {
    if record_limit > MAX_RECORDS || rules.len() > record_limit {
        return Err(CompileError::RecordLimit);
    }
    let mut lengths = Vec::new();
    let mut row = 0;
    while row < rules.len() {
        match row_length(&rules[row], &lengths) {
            Ok(length) => lengths.push(length),
            Err(error) => return Err(error),
        }
        row += 1;
    }
    Ok(Index { rules, lengths })
}

pub fn span(index: &Index, root: usize, leaf: Leaf) -> Result<View, NavigationError> {
    if root >= index.lengths.len() {
        return Err(NavigationError::InvalidView);
    }
    Ok(View {
        path: Segment {
            root,
            start: 0,
            length: index.lengths[root],
        },
        leaf,
    })
}

pub(crate) fn valid(index: &Index, path: Segment) -> bool {
    if path.root >= index.lengths.len() {
        return false;
    }
    let full = index.lengths[path.root];
    if path.start > full {
        return false;
    }
    path.length <= full - path.start
}

/// Split a view into a prefix path and a suffix view with the original leaf.
pub fn split(index: &Index, view: View, count: u64) -> Result<Split, NavigationError> {
    if !valid(index, view.path) {
        return Err(NavigationError::InvalidView);
    }
    if count > view.path.length {
        return Err(NavigationError::OutsideView);
    }
    Ok(Split {
        prefix: Segment {
            length: count,
            ..view.path
        },
        suffix: View {
            path: Segment {
                start: view.path.start + count,
                length: view.path.length - count,
                ..view.path
            },
            leaf: view.leaf,
        },
    })
}

fn locate(
    index: &Index,
    mut row: usize,
    mut rank: u64,
    mut remaining: usize,
) -> (Result<u32, NavigationError>, usize) {
    loop {
        if remaining == 0 {
            return (Err(NavigationError::VisitLimit), remaining);
        }
        remaining -= 1;
        match &index.rules[row] {
            Rule::Hole => return (Err(NavigationError::InvalidView), remaining),
            Rule::Literal { symbols, .. } => return (Ok(symbols[rank as usize]), remaining),
            Rule::Join { left, right } => {
                let boundary = index.lengths[*left];
                if rank < boundary {
                    row = *left;
                } else {
                    rank -= boundary;
                    row = *right;
                }
            }
        }
    }
}

/// Probe one rank. Each visit opens one rule and may read its cached child
/// length. The leaf and ranks past it require no rule visits.
pub fn at_rank(index: &Index, view: View, rank: u64, visit_limit: usize) -> Probe {
    if !valid(index, view.path) {
        return Probe {
            head: Err(NavigationError::InvalidView),
            visited: 0,
        };
    }
    if rank == view.path.length {
        return Probe {
            head: Ok(Some(Head::Leaf(view.leaf))),
            visited: 0,
        };
    }
    if rank > view.path.length {
        return Probe {
            head: Ok(None),
            visited: 0,
        };
    }
    let absolute = view.path.start + rank;
    let (symbol, remaining) = locate(index, view.path.root, absolute, visit_limit);
    let head = match symbol {
        Ok(symbol) => Ok(Some(Head::Constructor(symbol))),
        Err(error) => Err(error),
    };
    Probe {
        head,
        visited: visit_limit - remaining,
    }
}

pub fn root(index: &Index, view: View, visit_limit: usize) -> Probe {
    at_rank(index, view, 0, visit_limit)
}

/// Drop one constructor from a nonempty view without probing a grammar row.
pub fn child(index: &Index, view: View) -> Result<Option<View>, NavigationError> {
    if view.path.length == 0 {
        if !valid(index, view.path) {
            return Err(NavigationError::InvalidView);
        }
        return Ok(None);
    }
    match split(index, view, 1) {
        Ok(parts) => Ok(Some(parts.suffix)),
        Err(error) => Err(error),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term_view::ScopedVar;

    fn power(rules: &mut Vec<Rule>, symbols: Vec<u32>, log: usize) -> usize {
        let mut row = rules.len();
        rules.push(Rule::Literal {
            phase: u64::MAX,
            symbols,
        });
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

    fn constructor(probe: Probe, expected: u32, bound: usize) {
        assert!(matches!(probe.head, Ok(Some(Head::Constructor(actual))) if actual == expected));
        assert!(probe.visited > 0 && probe.visited <= bound);
    }

    #[test]
    fn probes_and_splits_a_nonuniform_concatenation_at_exponential_ranks() {
        let mut rules = Vec::new();
        let left = power(&mut rules, vec![1, 2], 60);
        let right = power(&mut rules, vec![3, 1], 59);
        let seam = rules.len();
        rules.push(Rule::Literal {
            phase: 9,
            symbols: vec![4, 3, 2],
        });
        let flank = rules.len();
        rules.push(Rule::Join { left: seam, right });
        let top = rules.len();
        rules.push(Rule::Join { left, right: flank });
        let Ok(index) = compile(rules, 128) else {
            panic!("arbitrary unequal branches should compile");
        };
        assert_eq!(index.rules.len(), 124);
        assert_eq!(index.lengths.len(), 124);
        let leaf = Leaf::Variable(ScopedVar { scope: 7, slot: 2 });
        let view = span(&index, top, leaf).unwrap();
        let left_length = 1 << 61;
        let right_length = 1 << 60;
        assert_eq!(view.path.length, left_length + 3 + right_length);
        constructor(at_rank(&index, view, left_length - 1, 65), 2, 62);
        constructor(at_rank(&index, view, left_length, 4), 4, 3);
        constructor(at_rank(&index, view, left_length + 2, 4), 2, 3);
        constructor(at_rank(&index, view, left_length + 3, 65), 3, 62);
        let short = at_rank(&index, view, left_length - 1, 1);
        assert!(matches!(short.head, Err(NavigationError::VisitLimit)));
        assert_eq!(short.visited, 1);

        let parts = split(&index, view, left_length + 3).unwrap();
        assert_eq!(parts.prefix.length, left_length + 3);
        assert_eq!(parts.suffix.path.start, parts.prefix.length);
        assert_eq!(parts.suffix.path.length, right_length);
        constructor(root(&index, parts.suffix, 65), 3, 62);
        let child = child(&index, parts.suffix).unwrap().unwrap();
        constructor(root(&index, child, 65), 1, 62);
        let last = at_rank(&index, child, child.path.length, 0);
        assert!(
            matches!(last.head, Ok(Some(Head::Leaf(Leaf::Variable(v)))) if v.scope == 7 && v.slot == 2)
        );
        assert_eq!(last.visited, 0);
        assert!(matches!(
            at_rank(&index, child, child.path.length + 1, 0).head,
            Ok(None)
        ));
    }

    #[test]
    fn rejects_forward_references_overflow_and_bad_windows() {
        assert!(matches!(
            compile(vec![Rule::Join { left: 0, right: 0 }], 8),
            Err(CompileError::InvalidReference)
        ));
        let mut too_long = Vec::new();
        power(&mut too_long, vec![1], 64);
        assert!(matches!(
            compile(too_long, 80),
            Err(CompileError::LengthOverflow)
        ));
        assert!(matches!(
            compile(vec![Rule::Hole], 0),
            Err(CompileError::RecordLimit)
        ));
        let Ok(index) = compile(vec![Rule::Hole], 1) else {
            panic!("empty context should compile");
        };
        let view = span(&index, 0, Leaf::Atom(21)).unwrap();
        assert!(matches!(
            root(&index, view, 0).head,
            Ok(Some(Head::Leaf(Leaf::Atom(21))))
        ));
        assert!(matches!(child(&index, view), Ok(None)));
        assert!(matches!(
            split(&index, view, 1),
            Err(NavigationError::OutsideView)
        ));
        let bad = View {
            path: Segment {
                length: 1,
                ..view.path
            },
            ..view
        };
        assert!(matches!(
            at_rank(&index, bad, 0, 1).head,
            Err(NavigationError::InvalidView)
        ));
    }
}
