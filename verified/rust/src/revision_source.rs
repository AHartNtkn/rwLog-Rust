//! Repair a finite atomic source relation across immutable revisions.

use crate::{
    eval::{Answers, Expr, Unfolding},
    finite_closure::Fact,
    parallel_source::Graph,
    revision_closure::{self, Error, Limits, Prepared},
    search::Search,
    store::{Node, TermId},
};

pub enum Decline {
    Unsupported,
    LayoutChanged,
    CapacityLimit,
}

pub struct Source {
    unfolding: Unfolding,
    query: Expr,
}

impl Source {
    pub fn resume(self) -> Search {
        Search::new(self.unfolding, self.query)
    }

    pub fn into_unfolding(self) -> Unfolding {
        self.unfolding
    }
}

struct Input {
    source: Source,
    vertices: Vec<TermId>,
    labels: Vec<u32>,
    left: usize,
    seeds: Vec<usize>,
    edges: Vec<Fact>,
}

enum Read {
    Ready(Input),
    Invalid(Unfolding),
    Declined(Source, Decline),
}

pub struct SourceRevision {
    source: Source,
    vertices: Vec<TermId>,
    labels: Vec<u32>,
    left: usize,
    state: Prepared,
}

pub enum Outcome {
    Complete(SourceRevision, Option<revision_closure::Report>),
    Invalid(Unfolding),
    Declined(Source, Decline),
}

/// Every answer pairs the left vertex with one of the right vertices. All
/// indices refer to the ordered atomic symbols of this exact revision.
pub struct GroundReport<'a> {
    pub labels: &'a [u32],
    pub left: usize,
    pub right: &'a [usize],
}

fn read_labels(unfolding: &mut Unfolding, vertices: &[TermId]) -> Option<Vec<u32>> {
    let mut labels = Vec::new();
    let mut index = 0;
    while index < vertices.len() {
        let Some(Node::Sym(label)) = unfolding.inspect(vertices[index]) else {
            return None;
        };
        labels.push(label);
        index += 1;
    }
    Some(labels)
}

fn find_label(labels: &[u32], label: u32) -> Option<usize> {
    let mut index = 0;
    while index < labels.len() {
        if labels[index] == label {
            return Some(index);
        }
        index += 1;
    }
    None
}

fn seed_targets(seeds: &[Fact], left: usize) -> Option<Vec<usize>> {
    let mut out = Vec::new();
    let mut index = 0;
    while index < seeds.len() {
        let (source, target) = seeds[index];
        if source != left {
            return None;
        }
        out.push(target);
        index += 1;
    }
    Some(out)
}

fn read_graph(mut source: Source, graph: Graph, anchor: u32, limits: Limits) -> Read {
    if graph.vertices.len() > limits.vertices || graph.edges.len() > limits.edges {
        return Read::Declined(source, Decline::CapacityLimit);
    }
    let Some(labels) = read_labels(&mut source.unfolding, &graph.vertices) else {
        return Read::Declined(source, Decline::Unsupported);
    };
    let Some(left) = find_label(&labels, anchor) else {
        return Read::Declined(source, Decline::Unsupported);
    };
    let Some(seeds) = seed_targets(&graph.seeds, left) else {
        return Read::Declined(source, Decline::Unsupported);
    };
    Read::Ready(Input {
        source,
        vertices: graph.vertices,
        labels,
        left,
        seeds,
        edges: graph.edges,
    })
}

fn read_source(unfolding: Unfolding, query: Expr, anchor: u32, limits: Limits) -> Read {
    let (valid, unfolding) = unfolding.validate_source(&query);
    if !valid {
        return Read::Invalid(unfolding);
    }
    let (graph, unfolding) = unfolding.recognize_parallel(&query);
    let source = Source { unfolding, query };
    match graph {
        Some(graph) => read_graph(source, graph, anchor, limits),
        None => Read::Declined(source, Decline::Unsupported),
    }
}

fn same_layout(previous: &[u32], current: &[u32]) -> bool {
    if previous.len() != current.len() {
        return false;
    }
    let mut index = 0;
    while index < previous.len() {
        if previous[index] != current[index] {
            return false;
        }
        index += 1;
    }
    true
}

fn complete(input: Input, state: Prepared, repair: Option<revision_closure::Report>) -> Outcome {
    Outcome::Complete(
        SourceRevision {
            source: input.source,
            vertices: input.vertices,
            labels: input.labels,
            left: input.left,
            state,
        },
        repair,
    )
}

fn decline(source: Source, error: Error) -> Outcome {
    match error {
        Error::InvalidVertex => Outcome::Declined(source, Decline::Unsupported),
        Error::InsufficientCapacity => Outcome::Declined(source, Decline::CapacityLimit),
    }
}

fn report_pairs(left: usize, right: &[usize]) -> Vec<Fact> {
    let mut facts = Vec::new();
    let mut index = 0;
    while index < right.len() {
        facts.push((left, right[index]));
        index += 1;
    }
    facts
}

impl SourceRevision {
    /// Prepare a checked right-linear query whose finite seeds share one
    /// atomic left coordinate. The anchor must occur in the ground carrier.
    pub fn start(unfolding: Unfolding, query: Expr, anchor: u32, limits: Limits) -> Outcome {
        match read_source(unfolding, query, anchor, limits) {
            Read::Ready(input) => {
                let prepared = revision_closure::prepare(
                    input.labels.len(),
                    &input.seeds,
                    &input.edges,
                    limits,
                );
                match prepared {
                    Ok(state) => complete(input, state, None),
                    Err(error) => decline(input.source, error),
                }
            }
            Read::Invalid(unfolding) => Outcome::Invalid(unfolding),
            Read::Declined(source, reason) => Outcome::Declined(source, reason),
        }
    }

    /// Repair only a revision with the same ordered atomic carrier and left
    /// coordinate. Each revision retains its own query, arena, and report.
    pub fn revise(
        &self,
        unfolding: Unfolding,
        query: Expr,
        anchor: u32,
        limits: Limits,
    ) -> Outcome {
        match read_source(unfolding, query, anchor, limits) {
            Read::Ready(input) => {
                if self.left != input.left || !same_layout(&self.labels, &input.labels) {
                    return Outcome::Declined(input.source, Decline::LayoutChanged);
                }
                let repaired =
                    revision_closure::repair(&self.state, &input.seeds, &input.edges, limits);
                match repaired {
                    Ok(update) => complete(input, update.state, Some(update.report)),
                    Err(error) => decline(input.source, error),
                }
            }
            Read::Invalid(unfolding) => Outcome::Invalid(unfolding),
            Read::Declined(source, reason) => Outcome::Declined(source, reason),
        }
    }

    pub fn report(&self) -> GroundReport<'_> {
        GroundReport {
            labels: &self.labels,
            left: self.left,
            right: self.state.known(),
        }
    }

    /// Render the exact answers in this revision's own retained source arena.
    pub fn finish(self) -> (Answers, Source) {
        let pairs = report_pairs(self.left, self.state.known());
        let (answers, unfolding) = self
            .source
            .unfolding
            .render_parallel(&pairs, &self.vertices);
        (
            answers,
            Source {
                unfolding,
                query: self.source.query,
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{span::Span, store::Store};

    fn cycle(seeded: bool, reversed: bool, reordered: bool) -> (Unfolding, Expr) {
        let mut arena = Store::new();
        let (a, b) = if reversed {
            let b = arena.alloc(Node::Sym(20));
            let a = arena.alloc(Node::Sym(10));
            (a, b)
        } else {
            let a = arena.alloc(Node::Sym(10));
            let b = arena.alloc(Node::Sym(20));
            (a, b)
        };
        let c = arena.alloc(Node::Nil);
        let span = |l, r| Box::new(Expr::Span(Span { l, r, c }));
        let seed = if seeded {
            span(a, a)
        } else {
            Box::new(Expr::Zero)
        };
        let edge = if reordered {
            Expr::Or(span(b, a), span(a, b))
        } else {
            Expr::Or(span(a, b), span(b, a))
        };
        let step = Expr::Seq(Box::new(Expr::Call(0)), Box::new(edge));
        (
            Unfolding::new(arena, vec![Expr::Or(seed, Box::new(step))]),
            Expr::Call(0),
        )
    }

    const LIMITS: Limits = Limits {
        vertices: 2,
        edges: 2,
    };

    #[test]
    fn deletion_of_the_only_source_seed_retracts_the_cycle() {
        let (source, query) = cycle(true, false, false);
        let Outcome::Complete(previous, None) = SourceRevision::start(source, query, 10, LIMITS)
        else {
            panic!("the seeded cycle is a finite unary source plan");
        };
        let old_report = previous.report();
        assert_eq!(
            (old_report.labels, old_report.left, old_report.right),
            (&[10, 20][..], 0, &[0, 1][..])
        );

        let (source, query) = cycle(false, true, false);
        let Outcome::Complete(current, Some(delta)) = previous.revise(source, query, 10, LIMITS)
        else {
            panic!("the current arena has the same ordered atom carrier");
        };
        assert!(current.report().right.is_empty());
        assert_eq!(delta.affected.len(), 2);
        assert!(delta.rebuilt.is_empty());
        assert_eq!(old_report.right, &[0, 1]);

        let (source, query) = cycle(true, true, false);
        let Outcome::Complete(restored, Some(delta)) = current.revise(source, query, 10, LIMITS)
        else {
            panic!("the reinserted seed uses the same labelled cycle");
        };
        assert_eq!(restored.report().right, &[0, 1]);
        assert_eq!(delta.rebuilt.len(), 2);
        assert!(matches!(current.finish().0, Answers::Nil));
    }

    #[test]
    fn a_changed_layout_or_capacity_returns_the_current_source() {
        let (source, query) = cycle(true, false, false);
        let Outcome::Complete(previous, _) = SourceRevision::start(source, query, 10, LIMITS)
        else {
            panic!("the initial revision fits");
        };
        let (source, query) = cycle(false, true, true);
        let Outcome::Declined(fallback, Decline::LayoutChanged) =
            previous.revise(source, query, 10, LIMITS)
        else {
            panic!("reordered codes cannot reuse index-based evidence");
        };
        let _ = fallback.resume().advance_pinned();
        let (source, query) = cycle(false, false, false);
        let reduced = Limits {
            vertices: 2,
            edges: 1,
        };
        assert!(matches!(
            previous.revise(source, query, 10, reduced),
            Outcome::Declined(_, Decline::CapacityLimit)
        ));
        assert_eq!(previous.report().right, &[0, 1]);
    }
}
