//! Budgeted cardinality observations on the checked family circuit.

use crate::family::{ClaimEntry, FamilyClaim, FamilyId, FamilyNode};
use crate::family_rank::{self, RankRead};
use crate::table;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Cardinality {
    Finite(u128),
    Infinite,
    Unknown,
}

impl Cardinality {
    /// An exact emptiness decision when the family cardinality is known.
    pub fn is_empty(self) -> Option<bool> {
        match self {
            Self::Finite(size) => Some(size == 0),
            Self::Infinite => Some(false),
            Self::Unknown => None,
        }
    }
}

fn different(left: Option<usize>, right: Option<usize>) -> bool {
    match (left, right) {
        (Some(a), Some(b)) => a != b,
        _ => false,
    }
}

fn fixed(column: Option<usize>, key: usize) -> bool {
    match column {
        Some(value) => value == key,
        None => false,
    }
}

fn union(left: Cardinality, right: Cardinality, disjoint: bool) -> Cardinality {
    use Cardinality::*;
    match (left, right) {
        (Infinite, _) | (_, Infinite) => Infinite,
        (Finite(0), other) | (other, Finite(0)) => other,
        (Finite(a), Finite(b)) if disjoint => match a.checked_add(b) {
            Some(total) => Finite(total),
            None => Unknown,
        },
        _ => Unknown,
    }
}

fn product(left: Cardinality, right: Cardinality) -> Cardinality {
    use Cardinality::*;
    match (left, right) {
        (Finite(0), _) | (_, Finite(0)) => Finite(0),
        (Finite(a), Finite(b)) => match a.checked_mul(b) {
            Some(total) => Finite(total),
            None => Unknown,
        },
        (Infinite, Infinite) | (Infinite, Finite(_)) | (Finite(_), Infinite) => Infinite,
        _ => Unknown,
    }
}

fn disjoint(left: ClaimEntry, right: ClaimEntry) -> bool {
    different(left.keys.left, right.keys.left) || different(left.keys.right, right.keys.right)
}

fn operand(
    claim: &FamilyClaim,
    sizes: &[Cardinality],
    child: FamilyId,
) -> Option<(ClaimEntry, Cardinality)> {
    let Some(&entry) = claim.entries.get(child.0) else {
        return None;
    };
    let Some(&size) = sizes.get(child.0) else {
        return None;
    };
    Some((entry, size))
}

fn size_at(claim: &FamilyClaim, sizes: &[Cardinality], node: FamilyNode) -> Cardinality {
    use Cardinality::*;
    match node {
        FamilyNode::Empty => Finite(0),
        FamilyNode::Pair { .. } => Finite(1),
        FamilyNode::Span(_) => Unknown,
        FamilyNode::Recurrence(..) => Infinite,
        FamilyNode::Table(demand) => {
            let Some(snapshot) = &claim.table else {
                return Unknown;
            };
            match table::rows(snapshot, demand) {
                Some(rows) if table::first_span(rows) == rows.len() => Finite(rows.len() as u128),
                Some(_) => Unknown,
                None => Unknown,
            }
        }
        FamilyNode::Converse(child) | FamilyNode::Alias(child) => match sizes.get(child.0) {
            Some(&size) => size,
            None => Unknown,
        },
        FamilyNode::Union(left, right) => {
            let Some((left_entry, left_size)) = operand(claim, sizes, left) else {
                return Unknown;
            };
            let Some((right_entry, right_size)) = operand(claim, sizes, right) else {
                return Unknown;
            };
            if left.0 == right.0 {
                left_size
            } else {
                union(left_size, right_size, disjoint(left_entry, right_entry))
            }
        }
        FamilyNode::Meet(left, right) => {
            let Some((left_entry, left_size)) = operand(claim, sizes, left) else {
                return Unknown;
            };
            let Some((right_entry, right_size)) = operand(claim, sizes, right) else {
                return Unknown;
            };
            if left.0 == right.0 {
                left_size
            } else if disjoint(left_entry, right_entry)
                || matches!(left_size, Finite(0))
                || matches!(right_size, Finite(0))
            {
                Finite(0)
            } else {
                Unknown
            }
        }
        FamilyNode::Join { left, right, key } => {
            let Some(key) = key else {
                return Unknown;
            };
            let Some((left_entry, left_size)) = operand(claim, sizes, left) else {
                return Unknown;
            };
            let Some((right_entry, right_size)) = operand(claim, sizes, right) else {
                return Unknown;
            };
            let lhs = left_entry.keys.right;
            let rhs = right_entry.keys.left;
            if different(lhs, Some(key))
                || different(rhs, Some(key))
                || matches!(left_size, Finite(0))
                || matches!(right_size, Finite(0))
            {
                Finite(0)
            } else if fixed(lhs, key) && fixed(rhs, key) {
                product(left_size, right_size)
            } else {
                Unknown
            }
        }
    }
}

/// A resumable observation of one family, retaining completed child counts.
pub struct FamilyCount<'a> {
    claim: &'a FamilyClaim,
    root: FamilyId,
    sizes: Vec<Cardinality>,
}

impl<'a> FamilyCount<'a> {
    pub(crate) fn new(claim: &'a FamilyClaim, root: FamilyId) -> Option<Self> {
        if root.0 >= claim.entries.len() {
            return None;
        }
        Some(Self {
            claim,
            root,
            sizes: Vec::new(),
        })
    }

    /// Read a zero-based rank from a completed finite count. Each visited
    /// circuit entry costs one credit, shared by the two endpoint lookups.
    pub fn pair_at(&self, index: u128, work: usize) -> RankRead {
        family_rank::pair_at(self.claim, &self.sizes, self.root, index, work)
    }

    /// Process at most one circuit entry per credit. `None` means more service
    /// is required. A finished `Unknown` leaves the exact family available.
    pub fn advance(&mut self, mut work: usize) -> Option<Cardinality> {
        while work > 0 && self.sizes.len() <= self.root.0 {
            let entry = self.claim.entries[self.sizes.len()];
            let size = size_at(self.claim, &self.sizes, entry.node);
            self.sizes.push(size);
            work -= 1;
        }
        match self.sizes.get(self.root.0) {
            Some(&size) => Some(size),
            None => None,
        }
    }
}
