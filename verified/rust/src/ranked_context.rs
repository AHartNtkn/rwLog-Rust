//! Straight-line application contexts with a single live hole.

use crate::{
    context_grammar::{Head as PathHead, Leaf as PathLeaf, Rule as PathRule},
    context_index::{self, CompileError, NavigationError, Segment},
    term_view::ScopedVar,
};

#[derive(Clone, Copy)]
pub enum GroundNode {
    Atom(u32),
    App(usize, usize),
}

#[derive(Clone, Copy)]
pub enum Rule {
    Hole,
    KeepLeft(usize),
    KeepRight(usize),
    Join(usize, usize),
}

pub struct Index {
    ground: Vec<GroundNode>,
    rules: Vec<Rule>,
    paths: context_index::Index,
}

#[derive(Clone, Copy)]
pub enum Tail {
    Ground(usize),
    Variable(ScopedVar),
}

#[derive(Clone, Copy)]
pub enum View {
    Ground(usize),
    Context { path: Segment, tail: Tail },
}

pub enum Head {
    Atom(u32),
    Variable(ScopedVar),
    App(View, View),
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum BuildError {
    RecordLimit,
    BadGroundReference,
    BadSibling,
    BadJoin,
    LengthOverflow,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum ReadError {
    InvalidView,
    VisitLimit,
}

pub struct Read {
    pub result: Result<Head, ReadError>,
    pub visited: usize,
}

fn check_ground(ground: &[GroundNode]) -> bool {
    let mut row = 0;
    while row < ground.len() {
        if let GroundNode::App(left, right) = &ground[row] {
            if *left >= row || *right >= row {
                return false;
            }
        }
        row += 1;
    }
    true
}

fn frame_rule(sibling: usize, ground_count: usize, row: usize) -> Option<PathRule> {
    if sibling >= ground_count {
        return None;
    }
    let mut labels = Vec::new();
    labels.push(row as u32);
    Some(PathRule::Literal {
        phase: 0,
        symbols: labels,
    })
}

fn lower(rules: &[Rule], ground_count: usize) -> Option<Vec<PathRule>> {
    let mut lowered = Vec::new();
    let mut row = 0;
    while row < rules.len() {
        let output = match &rules[row] {
            Rule::Hole => PathRule::Hole,
            Rule::Join(left, right) => PathRule::Join {
                left: *left,
                right: *right,
            },
            Rule::KeepLeft(sibling) | Rule::KeepRight(sibling) => {
                let Some(frame) = frame_rule(*sibling, ground_count, row) else {
                    return None;
                };
                frame
            }
        };
        lowered.push(output);
        row += 1;
    }
    Some(lowered)
}

/// Check ground references and index the path to the one hole. The limit
/// applies to each input table. Expanded ground sizes need no machine integer.
pub fn compile(
    ground: Vec<GroundNode>,
    rules: Vec<Rule>,
    record_limit: usize,
) -> Result<Index, BuildError> {
    if record_limit > context_index::MAX_RECORDS
        || ground.len() > record_limit
        || rules.len() > record_limit
        || rules.len() > u32::MAX as usize
    {
        return Err(BuildError::RecordLimit);
    }
    if !check_ground(&ground) {
        return Err(BuildError::BadGroundReference);
    }
    let Some(lowered) = lower(&rules, ground.len()) else {
        return Err(BuildError::BadSibling);
    };
    match context_index::compile(lowered, record_limit) {
        Ok(paths) => Ok(Index {
            ground,
            rules,
            paths,
        }),
        Err(CompileError::RecordLimit) => Err(BuildError::RecordLimit),
        Err(CompileError::InvalidReference) => Err(BuildError::BadJoin),
        Err(CompileError::LengthOverflow) => Err(BuildError::LengthOverflow),
    }
}

fn valid_tail(index: &Index, tail: Tail) -> bool {
    match tail {
        Tail::Variable(_) => true,
        Tail::Ground(id) => id < index.ground.len(),
    }
}

/// Plug a ground handle or a scoped variable into one checked rule.
pub fn instantiate(index: &Index, root: usize, tail: Tail) -> Option<View> {
    if !valid_tail(index, tail) {
        return None;
    }
    match context_index::span(&index.paths, root, PathLeaf::Atom(0)) {
        Ok(view) => Some(View::Context {
            path: view.path,
            tail,
        }),
        Err(_) => None,
    }
}

fn read_ground(index: &Index, id: usize) -> Result<Head, ReadError> {
    if id >= index.ground.len() {
        return Err(ReadError::InvalidView);
    }
    match index.ground[id] {
        GroundNode::Atom(symbol) => Ok(Head::Atom(symbol)),
        GroundNode::App(left, right) => Ok(Head::App(View::Ground(left), View::Ground(right))),
    }
}

fn read_frame(
    index: &Index,
    path: context_index::View,
    tail: Tail,
    frame: u32,
) -> Result<Head, ReadError> {
    let row = frame as usize;
    if row >= index.rules.len() {
        return Err(ReadError::InvalidView);
    }
    let Ok(Some(residual)) = context_index::child(&index.paths, path) else {
        return Err(ReadError::InvalidView);
    };
    let live = View::Context {
        path: residual.path,
        tail,
    };
    match index.rules[row] {
        Rule::KeepLeft(sibling) => Ok(Head::App(live, View::Ground(sibling))),
        Rule::KeepRight(sibling) => Ok(Head::App(View::Ground(sibling), live)),
        _ => Err(ReadError::InvalidView),
    }
}

/// Read one application head. The result retains both child descriptors.
/// Only the path to the hole is probed, and the probe count excludes a
/// constant number of ground and rule lookups.
pub fn read(index: &Index, view: View, allowance: usize) -> Read {
    match view {
        View::Ground(id) => Read {
            result: read_ground(index, id),
            visited: 0,
        },
        View::Context { path, tail } => {
            if !valid_tail(index, tail) {
                return Read {
                    result: Err(ReadError::InvalidView),
                    visited: 0,
                };
            }
            let path = context_index::View {
                path,
                leaf: PathLeaf::Atom(0),
            };
            let probe = context_index::root(&index.paths, path, allowance);
            let result = match probe.head {
                Err(NavigationError::VisitLimit) => Err(ReadError::VisitLimit),
                Ok(Some(PathHead::Constructor(frame))) => read_frame(index, path, tail, frame),
                Ok(Some(PathHead::Leaf(_))) => match tail {
                    Tail::Ground(id) => read_ground(index, id),
                    Tail::Variable(variable) => Ok(Head::Variable(variable)),
                },
                _ => Err(ReadError::InvalidView),
            };
            Read {
                result,
                visited: probe.visited,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_one_ranked_frame_and_reuses_the_exponential_ground_sibling() {
        let mut ground = vec![GroundNode::Atom(5)];
        for id in 0..62 {
            ground.push(GroundNode::App(id, id));
        }
        let mut rules = vec![Rule::KeepLeft(62), Rule::KeepRight(61), Rule::Join(0, 1)];
        for id in 2..62 {
            rules.push(Rule::Join(id, id));
        }
        let index = compile(ground, rules, 64).unwrap();
        let tail = Tail::Variable(ScopedVar { scope: 19, slot: 5 });
        let view = instantiate(&index, 62, tail).unwrap();
        let refused = read(&index, view, 0);
        assert!(matches!(refused.result, Err(ReadError::VisitLimit)));
        assert_eq!(refused.visited, 0);
        let found = read(&index, view, 64);
        let Ok(Head::App(live, View::Ground(62))) = found.result else {
            panic!("expected an application holding the same large ground DAG handle");
        };
        assert!(found.visited <= 63);
        let View::Context { path, tail: kept } = live else {
            panic!("expected compressed live child");
        };
        assert_eq!(path.length, (1u64 << 61) - 1);
        let Tail::Variable(var) = kept else {
            panic!("expected variable tail");
        };
        assert_eq!((var.scope, var.slot), (19, 5));
        let other = read(&index, View::Ground(62), 0);
        assert!(matches!(
            other.result,
            Ok(Head::App(View::Ground(61), View::Ground(61)))
        ));
        assert_eq!(other.visited, 0);
        let terminal = View::Context {
            path: Segment {
                root: path.root,
                start: 1u64 << 61,
                length: 0,
            },
            tail: kept,
        };
        assert!(matches!(
            read(&index, terminal, 0).result,
            Ok(Head::Variable(ScopedVar { scope: 19, slot: 5 }))
        ));
    }

    #[test]
    fn validates_forward_edges_ground_siblings_and_boundaries() {
        assert!(matches!(
            compile(vec![GroundNode::App(0, 0)], vec![Rule::Hole], 3),
            Err(BuildError::BadGroundReference)
        ));
        assert!(matches!(
            compile(vec![], vec![Rule::KeepLeft(0)], 3),
            Err(BuildError::BadSibling)
        ));
        assert!(matches!(
            compile(vec![GroundNode::Atom(0)], vec![Rule::Join(0, 0)], 3),
            Err(BuildError::BadJoin)
        ));
        let mut overflowing = vec![Rule::KeepLeft(0)];
        for row in 0..64 {
            overflowing.push(Rule::Join(row, row));
        }
        assert!(matches!(
            compile(vec![GroundNode::Atom(5)], overflowing, 65),
            Err(BuildError::LengthOverflow)
        ));
        let index = compile(vec![GroundNode::Atom(5)], vec![Rule::KeepRight(0)], 2).unwrap();
        let view = instantiate(&index, 0, Tail::Ground(0)).unwrap();
        let Ok(Head::App(View::Ground(0), right)) = read(&index, view, 1).result else {
            panic!("expected a left sibling and the plugged right child");
        };
        assert!(matches!(read(&index, right, 0).result, Ok(Head::Atom(5))));
        assert!(instantiate(&index, 0, Tail::Ground(1)).is_none());
    }
}
