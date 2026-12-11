//! Bounded source compilation for disjunctions of binary-word pair clauses.

use crate::{
    eval::Expr,
    store::Store,
    word_pair_source::{self, Report as Clause},
    word_pair_union::{self, Build, Report},
    word_plan::WordSymbols,
};

pub struct Limits {
    pub nodes: usize,
    pub clauses: usize,
    pub rows: usize,
    pub pairs: usize,
}

pub enum Refusal {
    Unsupported,
    TreeLimit,
    ClauseLimit,
    StateLimit,
    ProductLimit,
}

pub enum Compilation {
    Exact(Report),
    Refused(Refusal),
}

pub struct Work {
    pub visited: usize,
    pub attempted: usize,
}

struct Pending<'a> {
    expr: &'a Expr,
    previous: Option<usize>,
}

struct Stack<'a> {
    cells: Vec<Pending<'a>>,
    top: Option<usize>,
}

impl<'a> Stack<'a> {
    fn push(mut self, expr: &'a Expr) -> Self {
        let index = self.cells.len();
        self.cells.push(Pending {
            expr,
            previous: self.top,
        });
        self.top = Some(index);
        self
    }

    fn pop(mut self, index: usize) -> (Self, &'a Expr) {
        let cell = &self.cells[index];
        let expr = cell.expr;
        self.top = cell.previous;
        (self, expr)
    }
}

fn append_clause(
    arena: &mut Store,
    definitions: &[Expr],
    leaf: &Expr,
    states: &[usize],
    symbols: WordSymbols,
    limits: &Limits,
    mut clauses: Vec<Clause>,
    mut attempted: usize,
) -> (Vec<Clause>, usize, Option<Refusal>) {
    if clauses.len() >= limits.clauses {
        return (clauses, attempted, Some(Refusal::ClauseLimit));
    }
    attempted += 1;
    let refusal = match word_pair_source::try_report(
        arena,
        definitions,
        leaf,
        states,
        symbols,
        limits.rows,
        limits.pairs,
    ) {
        word_pair_source::Compilation::Exact(report) => {
            clauses.push(report);
            None
        }
        word_pair_source::Compilation::Unsupported => Some(Refusal::Unsupported),
        word_pair_source::Compilation::StateLimit => Some(Refusal::StateLimit),
        word_pair_source::Compilation::ProductLimit => Some(Refusal::ProductLimit),
    };
    (clauses, attempted, refusal)
}

/// Visit the union tree in source order. Every nonzero leaf must compile.
/// Each clause keeps its own automata and link. The row and reachable-pair
/// limits apply separately to each clause's compilation.
pub fn try_report(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    states: &[usize],
    symbols: WordSymbols,
    limits: Limits,
) -> (Compilation, Work) {
    let mut work = Work {
        visited: 0,
        attempted: 0,
    };
    if limits.nodes == 0 {
        return (Compilation::Refused(Refusal::TreeLimit), work);
    }
    let mut stack = Stack {
        cells: Vec::new(),
        top: None,
    }
    .push(query);
    let mut clauses = Vec::<Clause>::new();
    let mut refusal = None;
    while let Some(index) = stack.top {
        let (rest, next) = stack.pop(index);
        stack = rest;
        work.visited += 1;
        match next {
            Expr::Zero => {}
            Expr::Or(left, right) => {
                if limits.nodes - stack.cells.len() < 2 {
                    refusal = Some(Refusal::TreeLimit);
                    break;
                }
                stack = stack.push(right).push(left);
            }
            leaf => {
                let (next_clauses, attempted, reason) = append_clause(
                    arena,
                    definitions,
                    leaf,
                    states,
                    symbols,
                    &limits,
                    clauses,
                    work.attempted,
                );
                clauses = next_clauses;
                work.attempted = attempted;
                if let Some(reason) = reason {
                    refusal = Some(reason);
                    break;
                }
            }
        }
    }
    if let Some(reason) = refusal {
        return (Compilation::Refused(reason), work);
    }
    let result = match word_pair_union::from_reports(clauses, limits.clauses) {
        Build::Exact(report) => Compilation::Exact(report),
        Build::ClauseLimit(_) => Compilation::Refused(Refusal::ClauseLimit),
    };
    (result, work)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        span::Span,
        store::{Node, TermId},
    };

    const SYMBOLS: WordSymbols = WordSymbols {
        nil: 11,
        zero: 12,
        one: 13,
    };

    fn span(arena: &mut Store, l: TermId, r: TermId) -> Expr {
        let c = arena.alloc(Node::Nil);
        Expr::Span(Span { l, r, c })
    }

    fn extend(arena: &mut Store, tail: TermId, bit: u32) -> TermId {
        let head = arena.alloc(Node::Sym(bit));
        arena.alloc(Node::App(head, tail))
    }

    fn body(arena: &mut Store, accepting: bool, zero: usize, one: usize) -> Expr {
        let seed = if accepting {
            let nil = arena.alloc(Node::Sym(SYMBOLS.nil));
            span(arena, nil, nil)
        } else {
            Expr::Zero
        };
        let var = arena.root();
        let zero_word = extend(arena, var, SYMBOLS.zero);
        let one_word = extend(arena, var, SYMBOLS.one);
        let transition = |state, step| Expr::Seq(Box::new(Expr::Call(state)), Box::new(step));
        or(
            seed,
            or(
                transition(zero, span(arena, var, zero_word)),
                transition(one, span(arena, var, one_word)),
            ),
        )
    }

    fn or(left: Expr, right: Expr) -> Expr {
        Expr::Or(Box::new(left), Box::new(right))
    }

    fn clause(arena: &mut Store, left: usize, right: usize, linked: bool) -> Expr {
        let generator = |state| Expr::And(Box::new(Expr::Call(0)), Box::new(Expr::Call(state)));
        let pair = Expr::Seq(
            Box::new(Expr::Conv(Box::new(generator(left)))),
            Box::new(generator(right)),
        );
        if linked {
            let var = arena.root();
            Expr::And(Box::new(pair), Box::new(span(arena, var, var)))
        } else {
            pair
        }
    }

    fn limits(nodes: usize, clauses: usize, rows: usize, pairs: usize) -> Limits {
        Limits {
            nodes,
            clauses,
            rows,
            pairs,
        }
    }

    #[test]
    fn source_union_keeps_links_local_and_counts_nested_branches() {
        let mut arena = Store::new();
        let definitions = [
            body(&mut arena, true, 0, 0),
            body(&mut arena, true, 1, 2),
            body(&mut arena, false, 2, 1),
        ];
        let query = or(
            or(clause(&mut arena, 1, 1, true), Expr::Zero),
            clause(&mut arena, 2, 1, false),
        );
        let states = &[2, 1, 0];
        let (result, work) = try_report(
            &mut arena,
            &definitions,
            &query,
            states,
            SYMBOLS,
            limits(4, 2, 3, 2),
        );
        assert!(matches!(result, Compilation::Refused(Refusal::TreeLimit)));
        assert_eq!((work.visited, work.attempted), (2, 0));
        let (result, work) = try_report(
            &mut arena,
            &definitions,
            &query,
            states,
            SYMBOLS,
            limits(5, 1, 3, 2),
        );
        assert!(matches!(result, Compilation::Refused(Refusal::ClauseLimit)));
        assert_eq!((work.visited, work.attempted), (5, 1));
        let (result, work) = try_report(
            &mut arena,
            &definitions,
            &query,
            states,
            SYMBOLS,
            limits(5, 2, 3, 2),
        );
        let Compilation::Exact(report) = result else {
            panic!("both clauses fit");
        };
        assert_eq!((work.visited, work.attempted), (5, 2));
        let nil = arena.alloc(Node::Sym(SYMBOLS.nil));
        let zero = extend(&mut arena, nil, SYMBOLS.zero);
        let one = extend(&mut arena, nil, SYMBOLS.one);
        assert!(report.contains(&mut arena, nil, nil));
        assert!(report.contains(&mut arena, one, zero));
        assert!(!report.contains(&mut arena, nil, zero));
        assert_eq!(report.check_empty(2), Ok(false));
    }

    #[test]
    fn source_union_preserves_refusal_kind_and_left_to_right_order() {
        let mut arena = Store::new();
        let definitions = [body(&mut arena, true, 0, 0)];
        let known = clause(&mut arena, 0, 0, true);
        let ordered = or(Expr::Call(7), clause(&mut arena, 0, 0, true));
        let states = &[0];
        for (query, limits, expected) in [
            (&known, limits(1, 1, 0, 1), Refusal::StateLimit),
            (&known, limits(1, 1, 1, 0), Refusal::ProductLimit),
            (&ordered, limits(3, 2, 0, 0), Refusal::Unsupported),
        ] {
            let (result, work) =
                try_report(&mut arena, &definitions, query, states, SYMBOLS, limits);
            assert!(match (result, expected) {
                (Compilation::Refused(Refusal::StateLimit), Refusal::StateLimit)
                | (Compilation::Refused(Refusal::ProductLimit), Refusal::ProductLimit)
                | (Compilation::Refused(Refusal::Unsupported), Refusal::Unsupported) => true,
                _ => false,
            });
            assert_eq!(work.attempted, 1);
        }
        let (result, work) = try_report(
            &mut arena,
            &definitions,
            &Expr::Zero,
            states,
            SYMBOLS,
            limits(1, 0, 0, 0),
        );
        let Compilation::Exact(report) = result else {
            panic!("zero needs no clauses");
        };
        assert_eq!((work.visited, work.attempted), (1, 0));
        assert_eq!(report.check_empty(0), Ok(true));
    }
}
