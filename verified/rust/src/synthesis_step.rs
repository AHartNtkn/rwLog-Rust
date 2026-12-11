//! One bounded addition step over immutable synthesis behavior buckets.

use crate::{
    synthesis_buckets::{self, Bucket},
    synthesis_index::{self, Index, Node},
};

#[derive(Clone, Copy)]
pub struct Limits {
    pub pairs: usize,
    pub values: usize,
    pub grouping: synthesis_buckets::Limits,
    pub count: u128,
}

pub struct Step {
    pub nodes: Vec<Node>,
    pub buckets: Vec<Bucket>,
    pub values: Vec<u128>,
    pub index: Index,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Error {
    InvalidBucket,
    PairLimit,
    NodeLimit,
    ValueLimit,
    ValueOverflow,
    Group(synthesis_buckets::Error),
    Provenance(synthesis_index::Error),
}

struct Products {
    nodes: Vec<Node>,
    buckets: Vec<Bucket>,
    values: Vec<u128>,
}

const MAX_CELLS: usize = isize::MAX as usize / 128;

fn span(size: usize, start: usize, width: usize) -> bool {
    if start > size {
        return false;
    }
    width <= size - start
}

fn sum_values(
    input: &[u128],
    left: usize,
    right: usize,
    width: usize,
    output: &mut Vec<u128>,
    limit: usize,
) -> Result<(), Error> {
    if !span(input.len(), left, width) || !span(input.len(), right, width) {
        return Err(Error::InvalidBucket);
    }
    let mut i = 0;
    while i < width {
        if output.len() == limit {
            return Err(Error::ValueLimit);
        }
        let a = input[left + i];
        let b = input[right + i];
        if b > u128::MAX - a {
            return Err(Error::ValueOverflow);
        }
        output.push(a + b);
        i += 1;
    }
    Ok(())
}

fn add_pair(
    output: &mut Products,
    base: usize,
    left: Bucket,
    right: Bucket,
    values: &[u128],
    width: usize,
    limits: Limits,
) -> Result<(), Error> {
    if left.root >= base || right.root >= base {
        return Err(Error::InvalidBucket);
    }
    if output.buckets.len() == limits.pairs {
        return Err(Error::PairLimit);
    }
    let root = base + output.nodes.len();
    if root == limits.grouping.nodes {
        return Err(Error::NodeLimit);
    }
    let start = output.values.len();
    sum_values(
        values,
        left.start,
        right.start,
        width,
        &mut output.values,
        limits.values,
    )?;
    output.nodes.push(Node::Product(left.root, right.root));
    output.buckets.push(Bucket { start, root });
    Ok(())
}

fn add_right(
    output: &mut Products,
    base: usize,
    left: Bucket,
    right: &[Bucket],
    values: &[u128],
    width: usize,
    limits: Limits,
) -> Result<(), Error> {
    let mut i = 0;
    while i < right.len() {
        add_pair(output, base, left, right[i], values, width, limits)?;
        i += 1;
    }
    Ok(())
}

fn products(
    base: usize,
    left: &[Bucket],
    right: &[Bucket],
    values: &[u128],
    width: usize,
    limits: Limits,
) -> Result<Products, Error> {
    if limits.grouping.nodes > MAX_CELLS || base > limits.grouping.nodes {
        return Err(Error::NodeLimit);
    }
    if limits.pairs > MAX_CELLS {
        return Err(Error::PairLimit);
    }
    if limits.values > MAX_CELLS {
        return Err(Error::ValueLimit);
    }
    let mut output = Products {
        nodes: Vec::new(),
        buckets: Vec::new(),
        values: Vec::new(),
    };
    if right.len() == 0 {
        return Ok(output);
    }
    let mut i = 0;
    while i < left.len() {
        add_right(&mut output, base, left[i], right, values, width, limits)?;
        i += 1;
    }
    Ok(output)
}

fn copy_nodes(output: &mut Vec<Node>, input: &[Node]) {
    let mut i = 0;
    while i < input.len() {
        output.push(input[i]);
        i += 1;
    }
}

/// Create one product per pair of behavior buckets, then group the sums.
/// The source DAG and bucket buffers are borrowed. Only a checked candidate
/// index is returned, so a refusal leaves the original snapshot available.
pub fn add(
    base: &[Node],
    left: &[Bucket],
    right: &[Bucket],
    values: &[u128],
    width: usize,
    slots: usize,
    limits: Limits,
) -> Result<Step, Error> {
    let product = products(base.len(), left, right, values, width, limits)?;
    let mut nodes = Vec::new();
    copy_nodes(&mut nodes, base);
    copy_nodes(&mut nodes, &product.nodes);
    let grouped = match synthesis_buckets::group(
        &nodes,
        &product.buckets,
        &product.values,
        width,
        limits.grouping,
    ) {
        Ok(grouped) => grouped,
        Err(error) => return Err(Error::Group(error)),
    };
    copy_nodes(&mut nodes, &grouped.appended);
    let index = match synthesis_index::compile(&nodes, slots, limits.grouping.nodes, limits.count) {
        Ok(index) => index,
        Err(error) => return Err(Error::Provenance(error)),
    };
    Ok(Step {
        nodes,
        buckets: grouped.buckets,
        values: product.values,
        index,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::synthesis_index::{Atom, Read, ReadLimits, Token};

    const LIMITS: Limits = Limits {
        pairs: 16,
        values: 64,
        grouping: synthesis_buckets::Limits {
            buckets: 16,
            nodes: 32,
            work: 256,
        },
        count: 64,
    };
    const READ_LIMITS: ReadLimits = ReadLimits {
        depth: 20,
        visits: 256,
        tokens: 256,
    };

    #[test]
    fn combines_classes_and_preserves_both_equal_sum_programs() {
        let base = [Node::Atom(Atom::Argument), Node::Atom(Atom::Environment(0))];
        let buckets = [Bucket { start: 0, root: 0 }, Bucket { start: 1, root: 1 }];
        let result = add(&base, &buckets, &buckets, &[1, 2], 1, 1, LIMITS).unwrap();
        let mut keys: Vec<_> = result
            .buckets
            .iter()
            .map(|row| result.values[row.start])
            .collect();
        keys.sort_unstable();
        assert_eq!(keys, vec![2, 3, 4]);
        let overlap = result
            .buckets
            .iter()
            .find(|row| result.values[row.start] == 3)
            .unwrap();
        assert_eq!(result.index.count(overlap.root), Ok(2));
        assert_eq!(
            result.index.read(overlap.root, 0, READ_LIMITS),
            Ok(Read::Witness {
                prefix: vec![
                    Token::Add,
                    Token::Atom(Atom::Argument),
                    Token::Atom(Atom::Environment(0))
                ],
                next: 1,
                visited: 4,
            })
        );
        assert_eq!(
            result.index.read(overlap.root, 1, READ_LIMITS),
            Ok(Read::Witness {
                prefix: vec![
                    Token::Add,
                    Token::Atom(Atom::Environment(0)),
                    Token::Atom(Atom::Argument)
                ],
                next: 2,
                visited: 4,
            })
        );
    }

    #[test]
    fn product_uses_packed_children_and_checks_counts_and_values() {
        let mut base = vec![
            Node::Atom(Atom::Zero),
            Node::Atom(Atom::Argument),
            Node::Sum(0, 1),
        ];
        for child in 2..8 {
            base.push(Node::Product(child, child));
        }
        let left = [Bucket { start: 0, root: 8 }];
        let two = [Bucket { start: 0, root: 2 }];
        let large = Limits {
            count: u128::MAX,
            ..LIMITS
        };
        let product = add(&base, &left, &two, &[0], 1, 0, large).unwrap();
        assert_eq!(product.nodes.len(), base.len() + 1);
        assert_eq!(
            product.index.count(product.buckets[0].root),
            Ok(1u128 << 65)
        );
        assert!(matches!(
            add(&base, &left, &left, &[0], 1, 0, large),
            Err(Error::Provenance(synthesis_index::Error::CountLimit))
        ));
        assert!(matches!(
            add(&base, &two, &two, &[u128::MAX], 1, 0, LIMITS),
            Err(Error::ValueOverflow)
        ));
        assert!(matches!(
            add(&base, &two, &two, &[0], 1, 0, Limits { pairs: 0, ..LIMITS }),
            Err(Error::PairLimit)
        ));
        assert!(matches!(
            add(
                &base,
                &two,
                &two,
                &[0],
                1,
                0,
                Limits {
                    values: 0,
                    ..LIMITS
                }
            ),
            Err(Error::ValueLimit)
        ));
        assert_eq!(base.len(), 9);
    }
}
