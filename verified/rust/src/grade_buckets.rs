//! An incremental table of exact source proof weights.

use crate::{
    eval::{append, converse, copy_answers, product, Answers, Expr, Operation},
    span::Span,
    store::Store,
};

enum Expression {
    Zero,
    Span(Span),
    Or(usize, usize),
    Seq(usize, usize),
    And(usize, usize),
    Conv(usize),
    Call(usize),
}

struct Graph {
    nodes: Vec<Expression>,
    definitions: Vec<usize>,
    query: usize,
}

fn lower(nodes: &mut Vec<Expression>, expr: &Expr) -> usize {
    let node = match expr {
        Expr::Zero => Expression::Zero,
        Expr::Span(span) => Expression::Span(*span),
        Expr::Or(a, b) => Expression::Or(lower(nodes, a), lower(nodes, b)),
        Expr::Seq(a, b) => Expression::Seq(lower(nodes, a), lower(nodes, b)),
        Expr::And(a, b) => Expression::And(lower(nodes, a), lower(nodes, b)),
        Expr::Conv(inner) => Expression::Conv(lower(nodes, inner)),
        Expr::Call(index) => Expression::Call(*index),
    };
    let index = nodes.len();
    nodes.push(node);
    index
}

fn lower_graph(definitions: &[Expr], query: &Expr) -> Graph {
    let mut nodes = Vec::new();
    let mut roots = Vec::new();
    let mut index = 0;
    while index < definitions.len() {
        roots.push(lower(&mut nodes, &definitions[index]));
        index += 1;
    }
    let query_root = lower(&mut nodes, query);
    Graph {
        nodes,
        definitions: roots,
        query: query_root,
    }
}

fn join(
    arena: &mut Store,
    history: &[Vec<Answers>],
    weight: usize,
    op: Operation,
    left: usize,
    right: usize,
) -> Answers {
    let mut split = weight;
    let mut out = Answers::Nil;
    while split > 1 {
        split -= 1;
        let row = product(
            arena,
            op,
            &history[split][left],
            &history[weight - split][right],
        );
        out = append(row, out);
    }
    out
}

fn span_at(span: Span, weight: usize) -> Answers {
    if weight == 1 {
        Answers::Cons(span, Box::new(Answers::Nil))
    } else {
        Answers::Nil
    }
}

fn call_at(graph: &Graph, history: &[Vec<Answers>], weight: usize, name: usize) -> Answers {
    if weight == 0 || name >= graph.definitions.len() {
        Answers::Nil
    } else {
        let root = graph.definitions[name];
        copy_answers(&history[weight - 1][root])
    }
}

fn calculate_bucket(arena: &mut Store, graph: &Graph, history: &[Vec<Answers>]) -> Vec<Answers> {
    let weight = history.len();
    let mut current = Vec::new();
    let mut node = 0;
    while node < graph.nodes.len() {
        let answers = match &graph.nodes[node] {
            Expression::Zero => Answers::Nil,
            Expression::Span(span) => span_at(*span, weight),
            Expression::Or(left, right) => append(
                copy_answers(&current[*left]),
                copy_answers(&current[*right]),
            ),
            Expression::Seq(left, right) => {
                join(arena, history, weight, Operation::Compose, *left, *right)
            }
            Expression::And(left, right) => {
                join(arena, history, weight, Operation::Meet, *left, *right)
            }
            Expression::Conv(inner) => converse(copy_answers(&current[*inner])),
            Expression::Call(name) => call_at(graph, history, weight, *name),
        };
        current.push(answers);
        node += 1;
    }
    current
}

pub struct GradedBuckets {
    arena: Store,
    graph: Graph,
    history: Vec<Vec<Answers>>,
    max_budget: usize,
}

impl GradedBuckets {
    pub fn new(arena: Store, definitions: &[Expr], query: &Expr, max_budget: usize) -> Self {
        Self {
            arena,
            graph: lower_graph(definitions, query),
            history: Vec::new(),
            max_budget,
        }
    }

    /// Extend the table through `budget`. A rejected request leaves the
    /// existing table unchanged. Every previous bucket remains available.
    pub fn extend_to(&mut self, budget: usize) -> bool {
        if budget > self.max_budget || budget == usize::MAX {
            return false;
        }
        while self.history.len() <= budget {
            let bucket = calculate_bucket(&mut self.arena, &self.graph, &self.history);
            self.history.push(bucket);
        }
        true
    }

    /// `None` is a pending weight. `Some(Answers::Nil)` is an exact empty
    /// weight. The slice at a smaller budget reuses the same old records.
    pub fn at_weight(&self, weight: usize) -> Option<&Answers> {
        if weight < self.history.len() {
            Some(&self.history[weight][self.graph.query])
        } else {
            None
        }
    }

    pub fn ticks(&self) -> u64 {
        self.arena.ticks()
    }

    pub fn into_arena(self) -> Store {
        self.arena
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::Node;

    #[test]
    fn recursive_query_extends_without_recomputing_smaller_weights() {
        let mut arena = Store::new();
        let z = arena.alloc(Node::Sym(0));
        let s = arena.alloc(Node::Sym(1));
        let nil = arena.alloc(Node::Nil);
        let var = arena.root();
        let next = arena.alloc(Node::App(s, var));
        let seed = Expr::Span(Span { l: z, r: z, c: nil });
        let step = Expr::Span(Span {
            l: var,
            r: next,
            c: nil,
        });
        let body = Expr::Or(
            Box::new(seed),
            Box::new(Expr::Seq(Box::new(Expr::Call(0)), Box::new(step))),
        );
        let mut buckets = GradedBuckets::new(arena, &[body], &Expr::Call(0), 8);
        assert!(buckets.at_weight(0).is_none());
        assert!(buckets.extend_to(2));
        assert!(matches!(buckets.at_weight(1), Some(Answers::Nil)));
        assert!(matches!(buckets.at_weight(2), Some(Answers::Cons(..))));
        assert!(buckets.at_weight(3).is_none());
        assert!(buckets.extend_to(6));
        assert!(matches!(buckets.at_weight(3), Some(Answers::Nil)));
        assert!(matches!(buckets.at_weight(4), Some(Answers::Cons(..))));
        assert!(matches!(buckets.at_weight(6), Some(Answers::Cons(..))));
        let ticks = buckets.ticks();
        assert!(buckets.extend_to(3));
        assert_eq!(buckets.ticks(), ticks);
        assert!(!buckets.extend_to(9));
        assert_eq!(buckets.ticks(), ticks);
    }
}
