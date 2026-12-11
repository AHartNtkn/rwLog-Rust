//! Indexed finite prefix joins over immutable positional records.

use crate::producer_streams::MAX_SLOTS;

/// Row addresses are half-open ranges in the immutable node table.
pub struct Node {
    pub parent: usize,
    pub first_child: usize,
    pub end_child: usize,
    pub accept: bool,
}

struct Range {
    first: usize,
    end: usize,
}

pub struct Index {
    nodes: Vec<Node>,
}

pub enum Check {
    Ready(Index),
    Invalid,
    CapacityLimit,
}

fn parents_match(nodes: &[Node], parent: usize, first: usize, end: usize) -> bool {
    let mut child = first;
    while child < end {
        if nodes[child].parent != parent {
            return false;
        }
        child += 1;
    }
    true
}

fn valid_nodes(nodes: &[Node]) -> bool {
    if nodes.is_empty() || nodes[0].parent != 0 {
        return false;
    }
    let mut next = 1;
    let mut parent = 0;
    while parent < nodes.len() {
        let row = &nodes[parent];
        if row.first_child != next
            || next <= parent
            || row.end_child < next
            || row.end_child > nodes.len()
        {
            return false;
        }
        if !parents_match(nodes, parent, next, row.end_child) {
            return false;
        }
        next = row.end_child;
        parent += 1;
    }
    next == nodes.len()
}

impl Index {
    /// The child rows partition all non-root positions in parent order.
    /// Every non-root record names its earlier parent.
    pub fn check(nodes: Vec<Node>) -> Check {
        if nodes.len() > MAX_SLOTS {
            return Check::CapacityLimit;
        }
        if !valid_nodes(&nodes) {
            return Check::Invalid;
        }
        Check::Ready(Index { nodes })
    }
}

fn valid_front(front: &[usize], width: usize) -> bool {
    let mut index = 0;
    while index < front.len() {
        if front[index] >= width {
            return false;
        }
        index += 1;
    }
    true
}

pub enum Start {
    Ready(Frame),
    InvalidFront(Index),
    CapacityLimit(Index),
}

pub struct Frame {
    index: Index,
    front: Vec<usize>,
    next: usize,
    ranges: Vec<Range>,
    empty_seeks: usize,
    returned: u128,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct SeekWork {
    pub seeks: usize,
    pub empty_seeks: usize,
    pub returned: u128,
}

pub enum Seal {
    Pending(Frame),
    Ready(Final),
}

impl Frame {
    /// Keep this prefix sequence in its supplied order. Repeated positions
    /// represent repeated input demands and are each charged for their seek.
    pub fn start(index: Index, front: Vec<usize>) -> Start {
        if front.len() > MAX_SLOTS {
            return Start::CapacityLimit(index);
        }
        if !valid_front(&front, index.nodes.len()) {
            return Start::InvalidFront(index);
        }
        Start::Ready(Frame {
            index,
            front,
            next: 0,
            ranges: Vec::new(),
            empty_seeks: 0,
            returned: 0,
        })
    }

    /// Retain a nonempty child row by its range. This step reads none of the
    /// child records and keeps all previously found ranges in order.
    fn seek(&mut self) {
        let parent = self.front[self.next];
        let row = &self.index.nodes[parent];
        let returned = row.end_child - row.first_child;
        if returned == 0 {
            self.empty_seeks += 1;
        } else {
            self.ranges.push(Range {
                first: row.first_child,
                end: row.end_child,
            });
            self.returned += returned as u128;
        }
        self.next += 1;
    }

    /// Spend one unit per indexed parent lookup.
    pub fn advance(mut self, fuel: usize) -> Self {
        let mut used = 0;
        while used < fuel && self.next < self.front.len() {
            self.seek();
            used += 1;
        }
        self
    }

    pub fn work(&self) -> SeekWork {
        SeekWork {
            seeks: self.next,
            empty_seeks: self.empty_seeks,
            returned: self.returned,
        }
    }

    /// Test only the completed frontier. An open frame is returned unchanged.
    pub fn seal(self) -> Seal {
        if self.next < self.front.len() {
            return Seal::Pending(self);
        }
        let position = if self.ranges.is_empty() {
            0
        } else {
            self.ranges[0].first
        };
        Seal::Ready(Final {
            index: self.index,
            ranges: self.ranges,
            range: 0,
            position,
            tested: 0,
            failed: 0,
        })
    }
}

pub struct Final {
    index: Index,
    ranges: Vec<Range>,
    range: usize,
    position: usize,
    tested: u128,
    failed: u128,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Test {
    Candidate { position: usize, accepted: bool },
    Complete,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub struct TestWork {
    pub tested: u128,
    pub failed: u128,
}

impl Final {
    /// Read one retained candidate and run its final positional test.
    pub fn test_next(&mut self) -> Test {
        if self.range >= self.ranges.len() {
            return Test::Complete;
        }
        let position = self.position;
        let accepted = self.index.nodes[position].accept;
        self.tested += 1;
        if !accepted {
            self.failed += 1;
        }
        self.position += 1;
        if self.position >= self.ranges[self.range].end {
            self.range += 1;
            self.position = if self.range < self.ranges.len() {
                self.ranges[self.range].first
            } else {
                0
            };
        }
        Test::Candidate { position, accepted }
    }

    pub fn work(&self) -> TestWork {
        TestWork {
            tested: self.tested,
            failed: self.failed,
        }
    }

    pub fn into_index(self) -> Index {
        self.index
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn node(parent: usize, first_child: usize, end_child: usize, accept: bool) -> Node {
        Node {
            parent,
            first_child,
            end_child,
            accept,
        }
    }

    #[test]
    fn sparse_prefixes_resume_with_only_the_returned_rows_and_count_failures() {
        let mut nodes = vec![node(0, 1, 101, false)];
        for parent in 1..=100 {
            let (first, end) = if parent < 81 {
                (101, 101)
            } else if parent == 81 {
                (101, 103)
            } else {
                (103, 103)
            };
            nodes.push(node(0, first, end, false));
        }
        nodes.push(node(81, 103, 103, false));
        nodes.push(node(81, 103, 103, true));
        let Check::Ready(index) = Index::check(nodes) else {
            panic!("the index is a checked sparse trie");
        };
        let Start::Ready(frame) = Frame::start(index, (1..=100).collect()) else {
            panic!("all front positions are in the snapshot");
        };
        let frame = frame.advance(75);
        assert_eq!(
            frame.work(),
            SeekWork {
                seeks: 75,
                empty_seeks: 75,
                returned: 0
            }
        );
        let Seal::Pending(frame) = frame.seal() else {
            panic!("unvisited prefixes still have an unresolved row");
        };
        let frame = frame.advance(500);
        assert_eq!(
            frame.work(),
            SeekWork {
                seeks: 100,
                empty_seeks: 99,
                returned: 2
            }
        );
        let Seal::Ready(mut final_pass) = frame.seal() else {
            panic!("the frame is exhausted");
        };
        assert_eq!(
            final_pass.test_next(),
            Test::Candidate {
                position: 101,
                accepted: false
            }
        );
        assert_eq!(
            final_pass.work(),
            TestWork {
                tested: 1,
                failed: 1
            }
        );
        assert_eq!(
            final_pass.test_next(),
            Test::Candidate {
                position: 102,
                accepted: true
            }
        );
        assert_eq!(final_pass.test_next(), Test::Complete);
        assert_eq!(
            final_pass.work(),
            TestWork {
                tested: 2,
                failed: 1
            }
        );
        assert!(matches!(
            Frame::start(final_pass.into_index(), vec![103]),
            Start::InvalidFront(_)
        ));
    }

    #[test]
    fn invalid_parent_and_uncovered_position_are_rejected() {
        assert!(matches!(
            Index::check(vec![node(0, 1, 2, false), node(1, 2, 2, true)]),
            Check::Invalid
        ));
        assert!(matches!(
            Index::check(vec![node(0, 1, 1, false), node(0, 1, 1, true)]),
            Check::Invalid
        ));
    }
}
