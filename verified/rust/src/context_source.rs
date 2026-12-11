//! Read-only source dispatch for intersections of acyclic unary spans.

use crate::{
    context_compare::{self, Decision, Opening},
    context_grammar::{Leaf, Rule},
    context_index::{self, CompileError, Index, View},
    eval::Expr,
    span::Span,
    store::{Node, Store},
    term_view::ScopedVar,
};

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Refusal {
    Unsupported,
    RecordLimit,
    LengthOverflow,
}

pub struct Graph {
    pub index: Index,
    pub view: View,
}

pub struct Continuation {
    comparison: context_compare::State,
    result: View,
}

pub enum Outcome {
    Refused(Refusal),
    Pending(Continuation),
    Empty,
    Graph(Graph),
}

pub struct Report {
    pub outcome: Outcome,
    pub steps: usize,
}

fn span_rule(arena: &mut Store, value: Span) -> Option<Rule> {
    let Some(Node::Nil) = arena.inspect(value.c) else {
        return None;
    };
    let Some(Node::V0) = arena.inspect(value.l) else {
        return None;
    };
    match arena.inspect(value.r) {
        Some(Node::V0) => Some(Rule::Hole),
        Some(Node::App(head, tail)) => {
            let Some(Node::Sym(symbol)) = arena.inspect(head) else {
                return None;
            };
            let Some(Node::V0) = arena.inspect(tail) else {
                return None;
            };
            let mut symbols = Vec::new();
            symbols.push(symbol);
            Some(Rule::Literal { phase: 0, symbols })
        }
        _ => None,
    }
}

fn source_row(arena: &mut Store, definition: &Expr) -> Option<Rule> {
    match definition {
        Expr::Span(span) => span_rule(arena, *span),
        Expr::Seq(inner, outer) => match (&**inner, &**outer) {
            (Expr::Call(left), Expr::Call(right)) => Some(Rule::Join {
                left: *right,
                right: *left,
            }),
            _ => None,
        },
        _ => None,
    }
}

fn read_rows(arena: &mut Store, definitions: &[Expr]) -> Option<Vec<Rule>> {
    let mut rows = Vec::new();
    let mut index = 0;
    while index < definitions.len() {
        let Some(row) = source_row(arena, &definitions[index]) else {
            return None;
        };
        rows.push(row);
        index += 1;
    }
    Some(rows)
}

fn open(index: Index, left: usize, right: usize) -> Outcome {
    let tail = Leaf::Variable(ScopedVar { scope: 0, slot: 0 });
    let Ok(a) = context_index::span(&index, left, tail) else {
        return Outcome::Refused(Refusal::Unsupported);
    };
    let Ok(b) = context_index::span(&index, right, tail) else {
        return Outcome::Refused(Refusal::Unsupported);
    };
    match context_compare::start(index, a, b) {
        Opening::Ready(comparison) => Outcome::Pending(Continuation {
            comparison,
            result: a,
        }),
        Opening::Different(_) => Outcome::Empty,
        Opening::InvalidView(_) => Outcome::Refused(Refusal::Unsupported),
    }
}

/// Read an intersection of two calls over a checked acyclic table consisting
/// of identity, single-constructor spans, and compositions of earlier calls.
/// The source store is read only. Reads are charged to its existing ticks.
pub fn prepare(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    record_limit: usize,
) -> Outcome {
    let Expr::And(left, right) = query else {
        return Outcome::Refused(Refusal::Unsupported);
    };
    let (Expr::Call(left), Expr::Call(right)) = (&**left, &**right) else {
        return Outcome::Refused(Refusal::Unsupported);
    };
    if *left >= definitions.len() || *right >= definitions.len() {
        return Outcome::Refused(Refusal::Unsupported);
    }
    if record_limit > context_index::MAX_RECORDS || definitions.len() > record_limit {
        return Outcome::Refused(Refusal::RecordLimit);
    }
    let Some(rows) = read_rows(arena, definitions) else {
        return Outcome::Refused(Refusal::Unsupported);
    };
    match context_index::compile(rows, record_limit) {
        Ok(index) => open(index, *left, *right),
        Err(CompileError::InvalidReference) => Outcome::Refused(Refusal::Unsupported),
        Err(CompileError::RecordLimit) => Outcome::Refused(Refusal::RecordLimit),
        Err(CompileError::LengthOverflow) => Outcome::Refused(Refusal::LengthOverflow),
    }
}

/// Resume comparison without reopening the source or expanding its terms.
pub fn advance(job: Continuation, allowance: usize) -> Report {
    let report = context_compare::advance(job.comparison, allowance);
    let outcome = match report.decision {
        Decision::Equal(index) => Outcome::Graph(Graph {
            index,
            view: job.result,
        }),
        Decision::Different(_) => Outcome::Empty,
        Decision::Pending(comparison) => Outcome::Pending(Continuation {
            comparison,
            result: job.result,
        }),
        Decision::InvalidState(_) => Outcome::Refused(Refusal::Unsupported),
    };
    Report {
        outcome,
        steps: report.steps,
    }
}

pub fn run(
    arena: &mut Store,
    definitions: &[Expr],
    query: &Expr,
    record_limit: usize,
    allowance: usize,
) -> Report {
    match prepare(arena, definitions, query, record_limit) {
        Outcome::Pending(job) => advance(job, allowance),
        outcome => Report { outcome, steps: 0 },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::context_grammar::Head;

    fn wrapper(arena: &mut Store, symbol: u32) -> Expr {
        let x = arena.alloc(Node::V0);
        let head = arena.alloc(Node::Sym(symbol));
        let wrapped = arena.alloc(Node::App(head, x));
        let nil = arena.alloc(Node::Nil);
        Expr::Span(Span {
            l: x,
            r: wrapped,
            c: nil,
        })
    }

    fn calls(left: usize, right: usize, seq: bool) -> Expr {
        let left = Box::new(Expr::Call(left));
        let right = Box::new(Expr::Call(right));
        if seq {
            Expr::Seq(left, right)
        } else {
            Expr::And(left, right)
        }
    }

    #[test]
    fn source_doubling_publishes_an_exponential_context_after_resuming() {
        let mut arena = Store::new();
        let mut defs = vec![
            wrapper(&mut arena, 7),
            wrapper(&mut arena, 9),
            calls(0, 1, true),
        ];
        for root in 2..63 {
            defs.push(calls(root, root, true));
        }
        let upper = defs.len() - 1;
        let query = calls(upper, upper, false);
        let start = arena.ticks();
        let paused = run(&mut arena, &defs, &query, defs.len(), 0);
        assert_eq!(arena.ticks() - start, 10);
        assert_eq!(paused.steps, 0);
        let Outcome::Pending(job) = paused.outcome else {
            panic!("zero comparison allowance must retain the checked source query");
        };
        let replay = advance(job, 2);
        assert_eq!(replay.steps, 2);
        let Outcome::Graph(found) = replay.outcome else {
            panic!("identical source calls have their exact nonempty graph");
        };
        assert_eq!(found.view.path.length, 1u64 << 62);
        let head = context_index::root(&found.index, found.view, 100);
        assert!(matches!(head.head, Ok(Some(Head::Constructor(9)))));
        let inner = context_index::at_rank(&found.index, found.view, 1, 100);
        assert!(matches!(inner.head, Ok(Some(Head::Constructor(7)))));
        assert_eq!(arena.ticks() - start, 10);
    }

    #[test]
    fn source_order_and_refusal_do_not_become_unjustified_answers() {
        let mut arena = Store::new();
        let mut defs = vec![
            wrapper(&mut arena, 7),
            wrapper(&mut arena, 9),
            calls(0, 1, true),
            calls(1, 0, true),
        ];
        let query = calls(2, 3, false);
        let start = arena.ticks();
        let capped = run(&mut arena, &defs, &query, defs.len() - 1, 64);
        assert!(matches!(
            capped.outcome,
            Outcome::Refused(Refusal::RecordLimit)
        ));
        assert_eq!(arena.ticks(), start);
        let worked = run(&mut arena, &defs, &query, defs.len(), 64);
        assert!(matches!(worked.outcome, Outcome::Empty));
        defs.push(calls(4, 0, true));
        let unsupported = run(&mut arena, &defs, &query, defs.len(), 64);
        assert!(matches!(
            unsupported.outcome,
            Outcome::Refused(Refusal::Unsupported)
        ));
        assert_eq!(unsupported.steps, 0);
    }
}
