//! A bounded partition of a finite carrier by explicit equivalence edges.

pub type Edge = (usize, usize);

#[derive(Clone, Copy)]
pub struct Limits {
    pub vertices: usize,
    pub work: usize,
}

pub struct Partition {
    representatives: Vec<usize>,
}

pub enum Status {
    Complete(Partition),
    InvalidVertex(usize),
    VertexLimit,
    WorkLimit,
}

pub struct Report {
    pub status: Status,
    pub charged: usize,
}

pub enum Members {
    Complete(Vec<usize>),
    InvalidVertex,
    WorkLimit,
}

// One indexed scalar per vertex, plus room for geometric growth.
const MAX_VERTICES: usize = isize::MAX as usize / 16;

fn singletons(vertices: usize) -> Vec<usize> {
    let mut representatives = Vec::new();
    let mut index = 0;
    while index < vertices {
        representatives.push(index);
        index += 1;
    }
    representatives
}

fn relabel(previous: &[usize], from: usize, to: usize) -> Vec<usize> {
    let mut representatives = Vec::new();
    let mut index = 0;
    while index < previous.len() {
        let key = previous[index];
        let value = if key == from { to } else { key };
        representatives.push(value);
        index += 1;
    }
    representatives
}

fn apply_edges(mut representatives: Vec<usize>, edges: &[Edge], limit: usize) -> Report {
    let vertices = representatives.len();
    let mut work = vertices;
    let mut index = 0;
    while index < edges.len() {
        if work == limit {
            return Report {
                status: Status::WorkLimit,
                charged: work,
            };
        }
        work += 1;
        let (source, target) = edges[index];
        if source >= vertices || target >= vertices {
            return Report {
                status: Status::InvalidVertex(index),
                charged: work,
            };
        }
        let a = representatives[source];
        let b = representatives[target];
        if a != b {
            if vertices > limit - work {
                return Report {
                    status: Status::WorkLimit,
                    charged: work,
                };
            }
            work += vertices;
            representatives = if a < b {
                relabel(&representatives, b, a)
            } else {
                relabel(&representatives, a, b)
            };
        }
        index += 1;
    }
    Report {
        status: Status::Complete(Partition { representatives }),
        charged: work,
    }
}

/// Initialize one slot per vertex, visit each edge once, and scan the
/// carrier only when the endpoints belong to distinct classes.
pub fn compile(vertices: usize, edges: &[Edge], limits: Limits) -> Report {
    if vertices > limits.vertices || vertices > MAX_VERTICES {
        return Report {
            status: Status::VertexLimit,
            charged: 0,
        };
    }
    if vertices > limits.work {
        return Report {
            status: Status::WorkLimit,
            charged: 0,
        };
    }
    apply_edges(singletons(vertices), edges, limits.work)
}

fn member_indices(representatives: &[usize], key: usize) -> Vec<usize> {
    let mut members = Vec::new();
    let mut index = 0;
    while index < representatives.len() {
        if representatives[index] == key {
            members.push(index);
        }
        index += 1;
    }
    members
}

impl Partition {
    /// Compare two representatives in constant work.
    pub fn same_class(&self, left: usize, right: usize) -> Option<bool> {
        if left >= self.representatives.len() || right >= self.representatives.len() {
            return None;
        }
        Some(self.representatives[left] == self.representatives[right])
    }

    /// Return the class of `root` in vertex order after one carrier scan.
    pub fn members(&self, root: usize, scan_budget: usize) -> Members {
        let vertices = self.representatives.len();
        if root >= vertices {
            return Members::InvalidVertex;
        }
        if vertices > scan_budget {
            return Members::WorkLimit;
        }
        Members::Complete(member_indices(
            &self.representatives,
            self.representatives[root],
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn edges_merge_classes_and_redundant_edges_do_not_scan() {
        let report = compile(
            5,
            &[(0, 1), (2, 1), (0, 2), (3, 3)],
            Limits {
                vertices: 5,
                work: 19,
            },
        );
        assert_eq!(report.charged, 19);
        let Status::Complete(partition) = report.status else {
            panic!("exactly two merges fit the allowance");
        };
        assert_eq!(partition.same_class(2, 0), Some(true));
        assert_eq!(partition.same_class(3, 3), Some(true));
        assert_eq!(partition.same_class(2, 4), Some(false));
        assert_eq!(partition.same_class(2, 5), None);
        assert!(matches!(partition.members(2, 4), Members::WorkLimit));
        let Members::Complete(members) = partition.members(2, 5) else {
            panic!("one scan should enumerate one class");
        };
        assert_eq!(members, vec![0, 1, 2]);
    }

    #[test]
    fn resource_limits_and_malformed_endpoints_are_distinct() {
        let cap = compile(
            2,
            &[(0, 1)],
            Limits {
                vertices: 1,
                work: 10,
            },
        );
        assert!(matches!(cap.status, Status::VertexLimit));
        assert_eq!(cap.charged, 0);
        let paused = compile(
            2,
            &[(0, 1)],
            Limits {
                vertices: 2,
                work: 3,
            },
        );
        assert!(matches!(paused.status, Status::WorkLimit));
        assert_eq!(paused.charged, 3);
        let invalid = compile(
            2,
            &[(0, 2)],
            Limits {
                vertices: 2,
                work: 3,
            },
        );
        assert!(matches!(invalid.status, Status::InvalidVertex(0)));
        assert_eq!(invalid.charged, 3);
        let empty = compile(
            0,
            &[],
            Limits {
                vertices: 0,
                work: 0,
            },
        );
        assert!(matches!(empty.status, Status::Complete(_)));
    }
}
