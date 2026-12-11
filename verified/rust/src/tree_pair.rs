//! Bounded circuits of ranked-tree pair relations.

mod empty;
pub use empty::Emptiness;

use crate::{
    store::{Store, TermId},
    tree_automata::{self, Machine, OwnedMachine, TermError},
};

pub enum Mode {
    Independent,
    Linked,
}

enum Operation {
    Union,
    Intersection,
}

enum Expr {
    Empty,
    Leaf(Mode, OwnedMachine, OwnedMachine),
    Gate(Operation, Box<Expr>, Box<Expr>),
}

/// Endpoint checks retain immutable snapshots of validated tree-automaton tables.
/// Relation gates preserve the scope of every leaf's equality rule.
pub struct Report<'a> {
    expression: Expr,
    // Retain the public lifetime without storing a borrow in the circuit.
    scope: [&'a (); 0],
    nodes: usize,
    depth: usize,
}

pub enum Limit {
    Nodes,
    Depth,
}

pub enum Combination<'a> {
    Exact(Report<'a>),
    Refused(Report<'a>, Report<'a>, Limit),
}

impl<'a> Report<'a> {
    pub fn empty() -> Self {
        Self {
            expression: Expr::Empty,
            scope: [],
            nodes: 1,
            depth: 1,
        }
    }

    /// Retain one snapshot of each endpoint table for this clause.
    pub fn clause(mode: Mode, left: Machine<'a>, right: Machine<'a>) -> Self {
        Self {
            expression: Expr::Leaf(
                mode,
                OwnedMachine::snapshot(left),
                OwnedMachine::snapshot(right),
            ),
            scope: [],
            nodes: 1,
            depth: 1,
        }
    }

    fn combine(self, other: Self, operation: Operation, capacity: usize) -> Combination<'a> {
        if self.nodes >= capacity || other.nodes >= capacity - self.nodes {
            return Combination::Refused(self, other, Limit::Nodes);
        }
        let depth = if self.depth >= other.depth {
            self.depth
        } else {
            other.depth
        };
        // Keep evaluation and destruction of the circuit on a bounded native stack.
        if depth >= 64 {
            return Combination::Refused(self, other, Limit::Depth);
        }
        Combination::Exact(Self {
            scope: self.scope,
            nodes: 1 + self.nodes + other.nodes,
            depth: 1 + depth,
            expression: Expr::Gate(
                operation,
                Box::new(self.expression),
                Box::new(other.expression),
            ),
        })
    }

    pub fn union(self, other: Self, capacity: usize) -> Combination<'a> {
        self.combine(other, Operation::Union, capacity)
    }

    pub fn intersection(self, other: Self, capacity: usize) -> Combination<'a> {
        self.combine(other, Operation::Intersection, capacity)
    }

    /// Test two ground source handles. Work pays for the shared equality
    /// check, each visited circuit node, and the tree-machine arena reads.
    pub fn contains(
        &self,
        arena: &mut Store,
        left: TermId,
        right: TermId,
        work: usize,
    ) -> (Result<bool, TermError>, usize) {
        if work == 0 {
            return (Err(TermError::VisitLimit), work);
        }
        let equal = arena.same(left, right);
        evaluate(&self.expression, arena, left, right, equal, work - 1)
    }
}

fn allows(mode: &Mode, equal: bool) -> bool {
    match mode {
        Mode::Independent => true,
        Mode::Linked => equal,
    }
}

fn decided(operation: &Operation, accepted: bool) -> bool {
    match operation {
        Operation::Union => accepted,
        Operation::Intersection => !accepted,
    }
}

fn accepts_clause(
    mode: &Mode,
    left_domain: Machine<'_>,
    right_domain: Machine<'_>,
    arena: &mut Store,
    left: TermId,
    right: TermId,
    equal: bool,
    work: usize,
) -> (Result<bool, TermError>, usize) {
    if !allows(mode, equal) {
        return (Ok(false), work);
    }
    let (accepted, work) = tree_automata::accepts(left_domain, arena, left, work);
    match accepted {
        Ok(true) => tree_automata::accepts(right_domain, arena, right, work),
        _ => (accepted, work),
    }
}

fn evaluate(
    expression: &Expr,
    arena: &mut Store,
    left: TermId,
    right: TermId,
    equal: bool,
    work: usize,
) -> (Result<bool, TermError>, usize) {
    if work == 0 {
        return (Err(TermError::VisitLimit), work);
    }
    let work = work - 1;
    match expression {
        Expr::Empty => (Ok(false), work),
        Expr::Leaf(mode, l, r) => accepts_clause(mode, l.view(), r.view(), arena, left, right, equal, work),
        Expr::Gate(operation, a, b) => {
            let (result, work) = evaluate(a, arena, left, right, equal, work);
            let Ok(accepted) = result else {
                return (result, work);
            };
            if decided(operation, accepted) {
                (Ok(accepted), work)
            } else {
                evaluate(b, arena, left, right, equal, work)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::Node;
    use crate::tree_automata::{validate, SymbolRow};

    fn all_trees() -> Machine<'static> {
        validate(&[], 0, &[0], &[true], 0, 1).unwrap()
    }

    #[test]
    fn diagonal_and_square_have_the_same_endpoints_but_different_pairs() {
        let mut arena = Store::new();
        let atom = arena.alloc(Node::Sym(17));
        let application = arena.alloc(Node::App(atom, atom));
        let all = all_trees();
        let diagonal = Report::clause(Mode::Linked, all, all);
        let square = Report::clause(Mode::Independent, all, all);
        for term in [atom, application] {
            assert_eq!(diagonal.contains(&mut arena, term, term, 32).0, Ok(true));
            assert_eq!(square.contains(&mut arena, term, term, 32).0, Ok(true));
        }
        assert_eq!(
            diagonal.contains(&mut arena, atom, application, 2),
            (Ok(false), 0)
        );
        assert_eq!(
            square.contains(&mut arena, atom, application, 32).0,
            Ok(true)
        );
        let Combination::Refused(diagonal, square, Limit::Nodes) = diagonal.intersection(square, 2)
        else {
            panic!("the intersection needs three circuit nodes");
        };
        let Combination::Exact(intersection) = diagonal.intersection(square, 3) else {
            panic!("three slots hold the same two operands and their intersection");
        };
        assert_eq!(
            intersection.contains(&mut arena, atom, application, 32).0,
            Ok(false)
        );
        assert_eq!(
            intersection
                .contains(&mut arena, application, application, 32)
                .0,
            Ok(true)
        );
        assert_eq!(
            intersection.contains(&mut arena, atom, application, 1),
            (Err(TermError::VisitLimit), 0)
        );
    }

    #[test]
    fn only_the_linked_alternative_requires_the_endpoints_to_agree() {
        let mut arena = Store::new();
        let a = arena.alloc(Node::Sym(1));
        let b = arena.alloc(Node::Sym(2));
        let a_rows = [SymbolRow {
            symbol: 1,
            destination: 1,
        }];
        let b_rows = [SymbolRow {
            symbol: 2,
            destination: 1,
        }];
        let application = [0, 0, 0, 0];
        let accepting = [false, true];
        let only_a = validate(&a_rows, 0, &application, &accepting, 1, 2).unwrap();
        let only_b = validate(&b_rows, 0, &application, &accepting, 1, 2).unwrap();
        let all = all_trees();
        let diagonal = Report::clause(Mode::Linked, all, all);
        let cross = Report::clause(Mode::Independent, only_a, only_b);
        let Combination::Exact(mixed) = diagonal.union(cross, 3) else {
            panic!("both alternatives fit the circuit");
        };
        assert_eq!(mixed.contains(&mut arena, a, b, 32).0, Ok(true));
        assert_eq!(mixed.contains(&mut arena, b, a, 32).0, Ok(false));
        assert_eq!(mixed.contains(&mut arena, b, b, 32).0, Ok(true));

        let cross = Report::clause(Mode::Independent, only_a, only_b);
        let Combination::Exact(restricted) = mixed.intersection(cross, 5) else {
            panic!("the common restriction fits the circuit");
        };
        assert_eq!(restricted.contains(&mut arena, a, b, 32).0, Ok(true));
        assert_eq!(restricted.contains(&mut arena, b, b, 32).0, Ok(false));
    }

    #[test]
    fn the_depth_limit_returns_both_operands() {
        let mut report = Report::empty();
        for _ in 1..64 {
            let Combination::Exact(next) = report.union(Report::empty(), 128) else {
                panic!("the circuit depth still fits");
            };
            report = next;
        }
        let Combination::Refused(report, other, Limit::Depth) = report.union(Report::empty(), 256)
        else {
            panic!("a larger node budget cannot enlarge the native recursion bound");
        };
        assert_eq!(report.depth, 64);
        assert_eq!(other.depth, 1);
    }
}
