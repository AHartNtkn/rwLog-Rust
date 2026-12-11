//! Group and restrict immutable synthesis buckets by exact observation vectors.

use crate::synthesis_index::Node;

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct Bucket {
    /// Start of this bucket's fixed-width vector in the shared observation buffer.
    pub start: usize,
    pub root: usize,
}

#[derive(Clone, Copy)]
pub struct Limits {
    pub buckets: usize,
    pub nodes: usize,
    pub work: usize,
}

pub struct Grouped {
    pub buckets: Vec<Bucket>,
    /// Append to the original provenance slice to read the generated roots.
    pub appended: Vec<Node>,
    pub spent: usize,
}

pub struct Restricted {
    pub buckets: Vec<Bucket>,
    pub spent: usize,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Error {
    InvalidBucket,
    BucketLimit,
    NodeLimit,
    WorkLimit,
}

const MAX_CELLS: usize = isize::MAX as usize / 128;

fn valid_span(size: usize, start: usize, width: usize) -> bool {
    if start > size {
        return false;
    }
    width <= size - start
}

fn charge(work: &mut usize) -> Result<(), Error> {
    if *work == 0 {
        return Err(Error::WorkLimit);
    }
    *work -= 1;
    Ok(())
}

fn same(
    values: &[u128],
    left: usize,
    right: usize,
    width: usize,
    work: &mut usize,
) -> Result<bool, Error> {
    let mut position = 0;
    while position < width {
        charge(work)?;
        if values[left + position] != values[right + position] {
            return Ok(false);
        }
        position += 1;
    }
    Ok(true)
}

fn find(
    buckets: &[Bucket],
    values: &[u128],
    wanted: usize,
    width: usize,
    work: &mut usize,
) -> Result<usize, Error> {
    let mut position = 0;
    while position < buckets.len() {
        charge(work)?;
        if same(values, buckets[position].start, wanted, width, work)? {
            return Ok(position);
        }
        position += 1;
    }
    Ok(position)
}

fn check(base: &[Node], limits: Limits) -> Result<(), Error> {
    if limits.nodes > MAX_CELLS || base.len() > limits.nodes {
        return Err(Error::NodeLimit);
    }
    if limits.buckets > MAX_CELLS {
        return Err(Error::BucketLimit);
    }
    Ok(())
}

fn check_bucket(bucket: Bucket, base: &[Node], values: &[u128], width: usize) -> Result<(), Error> {
    if bucket.root >= base.len() || !valid_span(values.len(), bucket.start, width) {
        return Err(Error::InvalidBucket);
    }
    Ok(())
}

/// The input buffers remain available after every result. One unit of work
/// buys an input visit, an existing-bucket probe, or one signature comparison.
pub fn group(
    base: &[Node],
    input: &[Bucket],
    values: &[u128],
    width: usize,
    limits: Limits,
) -> Result<Grouped, Error> {
    check(base, limits)?;
    let mut buckets = Vec::new();
    let mut appended = Vec::new();
    let mut remaining = input.len();
    let mut work = limits.work;
    while remaining != 0 {
        charge(&mut work)?;
        remaining -= 1;
        let next = input[remaining];
        check_bucket(next, base, values, width)?;
        let position = find(&buckets, values, next.start, width, &mut work)?;
        if position == buckets.len() {
            if buckets.len() == limits.buckets {
                return Err(Error::BucketLimit);
            }
            buckets.push(next);
        } else {
            let old = buckets[position];
            let root = base.len() + appended.len();
            if root == limits.nodes {
                return Err(Error::NodeLimit);
            }
            appended.push(Node::Sum(next.root, old.root));
            buckets[position] = Bucket {
                start: old.start,
                root,
            };
        }
    }
    Ok(Grouped {
        buckets,
        appended,
        spent: limits.work - work,
    })
}

/// Select all buckets with the requested vector, preserving their order and
/// their provenance roots. The requested vector also lives in `values`.
pub fn restrict(
    base: &[Node],
    input: &[Bucket],
    values: &[u128],
    width: usize,
    wanted: usize,
    limits: Limits,
) -> Result<Restricted, Error> {
    check(base, limits)?;
    if !valid_span(values.len(), wanted, width) {
        return Err(Error::InvalidBucket);
    }
    let mut buckets = Vec::new();
    let mut position = 0;
    let mut work = limits.work;
    while position < input.len() {
        charge(&mut work)?;
        let row = input[position];
        check_bucket(row, base, values, width)?;
        if same(values, row.start, wanted, width, &mut work)? {
            if buckets.len() == limits.buckets {
                return Err(Error::BucketLimit);
            }
            buckets.push(row);
        }
        position += 1;
    }
    Ok(Restricted {
        buckets,
        spent: limits.work - work,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::synthesis_index::{compile, Atom, Read, ReadLimits, Token};

    const LIMITS: Limits = Limits {
        buckets: 8,
        nodes: 8,
        work: 64,
    };
    const READ_LIMITS: ReadLimits = ReadLimits {
        depth: 8,
        visits: 8,
        tokens: 8,
    };
    const BASE: [Node; 2] = [Node::Atom(Atom::Zero), Node::Atom(Atom::Argument)];

    #[test]
    fn equal_behavior_preserves_distinct_witnesses_and_refines_on_new_observation() {
        let input = [Bucket { start: 0, root: 0 }, Bucket { start: 1, root: 1 }];
        let grouped = group(&BASE, &input, &[0, 0], 1, LIMITS).unwrap();
        assert_eq!(grouped.buckets, vec![Bucket { start: 1, root: 2 }]);
        assert_eq!(grouped.spent, 4);
        let mut rows = BASE.to_vec();
        rows.extend(grouped.appended);
        let index = compile(&rows, 0, 8, 8).unwrap();
        assert_eq!(index.count(2), Ok(2));
        assert_eq!(
            index.read(2, 0, READ_LIMITS),
            Ok(Read::Witness {
                prefix: vec![Token::Atom(Atom::Zero)],
                next: 1,
                visited: 2
            })
        );
        assert_eq!(
            index.read(2, 1, READ_LIMITS),
            Ok(Read::Witness {
                prefix: vec![Token::Atom(Atom::Argument)],
                next: 2,
                visited: 2
            })
        );

        // At input 7, zero and the argument now occupy separate classes.
        let refined_input = [Bucket { start: 0, root: 0 }, Bucket { start: 2, root: 1 }];
        let values = [0, 0, 0, 7];
        let refined = group(&BASE, &refined_input, &values, 2, LIMITS).unwrap();
        assert_eq!(refined.buckets, vec![refined_input[1], refined_input[0]]);
        assert!(refined.appended.is_empty());
        let kept = restrict(&BASE, &refined.buckets, &values, 2, 2, LIMITS).unwrap();
        assert_eq!(kept.buckets, vec![Bucket { start: 2, root: 1 }]);
    }

    #[test]
    fn node_bucket_work_and_bad_span_leave_the_input_available() {
        let input = [Bucket { start: 0, root: 0 }, Bucket { start: 1, root: 1 }];
        let values = [0, 0];
        assert!(matches!(
            group(&BASE, &input, &values, 1, Limits { nodes: 2, ..LIMITS }),
            Err(Error::NodeLimit)
        ));
        assert!(matches!(
            group(
                &BASE,
                &input,
                &values,
                1,
                Limits {
                    buckets: 0,
                    ..LIMITS
                }
            ),
            Err(Error::BucketLimit)
        ));
        assert!(matches!(
            group(&BASE, &input, &values, 1, Limits { work: 3, ..LIMITS }),
            Err(Error::WorkLimit)
        ));
        assert!(matches!(
            group(&BASE, &input, &values, 2, LIMITS),
            Err(Error::InvalidBucket)
        ));
        assert_eq!(
            group(&BASE, &input, &values, 1, LIMITS).unwrap().buckets[0].root,
            2
        );
    }
}
