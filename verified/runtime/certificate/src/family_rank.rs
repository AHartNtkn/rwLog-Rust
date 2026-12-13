//! Rank observations on the finite fragment of a checked family circuit.

use crate::family::{self, FamilyClaim, FamilyId, FamilyNode};
use crate::family_cardinality::Cardinality;
use crate::table::Pair;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RankRead {
    Pair(Pair),
    End,
    Pending,
    Unsupported,
}

#[derive(Clone, Copy)]
enum Axis {
    Left,
    Right,
}

impl Axis {
    fn swap(self) -> Self {
        match self {
            Self::Left => Self::Right,
            Self::Right => Self::Left,
        }
    }

    fn select(self, pair: Pair) -> usize {
        match self {
            Self::Left => pair.0,
            Self::Right => pair.1,
        }
    }
}

enum Coordinate {
    Term(usize),
    Pending,
    Unsupported,
}

fn finite_size(sizes: &[Cardinality], id: FamilyId) -> Option<u128> {
    match sizes.get(id.0) {
        Some(&Cardinality::Finite(size)) => Some(size),
        _ => None,
    }
}

fn coordinate(
    claim: &FamilyClaim,
    sizes: &[Cardinality],
    mut id: FamilyId,
    mut index: u128,
    mut axis: Axis,
    mut work: usize,
) -> (Coordinate, usize) {
    while work > 0 {
        work -= 1;
        let Some(entry) = claim.entries.get(id.0) else {
            return (Coordinate::Unsupported, work);
        };
        match entry.node {
            FamilyNode::Pair { .. } | FamilyNode::Table(_) => {
                if index > usize::MAX as u128 {
                    return (Coordinate::Unsupported, work);
                }
                return match family::ground_pair(claim, id, index as usize) {
                    Some(pair) => (Coordinate::Term(axis.select(pair)), work),
                    None => (Coordinate::Unsupported, work),
                };
            }
            FamilyNode::Alias(child) => id = child,
            FamilyNode::Converse(child) => {
                id = child;
                axis = axis.swap();
            }
            FamilyNode::Union(left, right) => {
                if left.0 == right.0 {
                    id = left;
                } else {
                    let Some(left_size) = finite_size(sizes, left) else {
                        return (Coordinate::Unsupported, work);
                    };
                    if index < left_size {
                        id = left;
                    } else {
                        id = right;
                        index -= left_size;
                    }
                }
            }
            FamilyNode::Meet(left, right) if left.0 == right.0 => id = left,
            FamilyNode::Join { left, right, .. } => {
                let Some(right_size) = finite_size(sizes, right) else {
                    return (Coordinate::Unsupported, work);
                };
                if right_size == 0 {
                    return (Coordinate::Unsupported, work);
                }
                match axis {
                    Axis::Left => {
                        id = left;
                        index /= right_size;
                    }
                    Axis::Right => {
                        id = right;
                        index %= right_size;
                    }
                }
            }
            _ => return (Coordinate::Unsupported, work),
        }
    }
    (Coordinate::Pending, work)
}

pub(crate) fn pair_at(
    claim: &FamilyClaim,
    sizes: &[Cardinality],
    root: FamilyId,
    index: u128,
    work: usize,
) -> RankRead {
    match sizes.get(root.0) {
        None => return RankRead::Pending,
        Some(&Cardinality::Finite(size)) if index >= size => return RankRead::End,
        Some(&Cardinality::Finite(_)) => (),
        _ => return RankRead::Unsupported,
    }

    let (left, work) = coordinate(claim, sizes, root, index, Axis::Left, work);
    let left = match left {
        Coordinate::Term(term) => term,
        Coordinate::Pending => return RankRead::Pending,
        Coordinate::Unsupported => return RankRead::Unsupported,
    };
    let (right, _) = coordinate(claim, sizes, root, index, Axis::Right, work);
    match right {
        Coordinate::Term(term) => RankRead::Pair((left, term)),
        Coordinate::Pending => RankRead::Pending,
        Coordinate::Unsupported => RankRead::Unsupported,
    }
}
