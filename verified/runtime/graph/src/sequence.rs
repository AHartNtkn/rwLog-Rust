//! Group finite factors of a composition before it enters the demand graph.

use crate::lowering::{stack_pop, stack_push, Stack};
use crate::Expr;

enum Connective {
    Union,
    Intersection,
}

enum Job {
    Visit(Expr),
    Binary(Connective),
    Converse,
    Sequence(usize),
}

struct Factor {
    expr: Expr,
    call_free: bool,
}

/// Walk only the maximal composition chain. Each factor becomes an ordinary
/// compiler operand, including any nested expressions under its boundary.
fn schedule_sequence(jobs: &mut Stack<Job>, left: Expr, right: Expr) {
    let mut pending = Stack {
        slots: Vec::new(),
        used: 0,
    };
    let mut factors = Stack {
        slots: Vec::new(),
        used: 0,
    };
    stack_push(&mut pending, right);
    stack_push(&mut pending, left);
    while let Some(expr) = stack_pop(&mut pending) {
        match expr {
            Expr::Seq(left, right) => {
                stack_push(&mut pending, *right);
                stack_push(&mut pending, *left);
            }
            factor => stack_push(&mut factors, factor),
        }
    }
    stack_push(jobs, Job::Sequence(factors.used));
    while let Some(expr) = stack_pop(&mut factors) {
        stack_push(jobs, Job::Visit(expr));
    }
}

fn append(first: Option<Expr>, second: Option<Expr>) -> Option<Expr> {
    match (first, second) {
        (Some(a), Some(b)) => Some(Expr::Seq(Box::new(a), Box::new(b))),
        (Some(a), None) => Some(a),
        (None, b) => b,
    }
}

fn group_sequence(results: &mut Stack<Factor>, count: usize) -> Factor {
    let mut run = None;
    let mut suffix = None;
    let mut call_free = true;
    let mut remaining = count;
    while remaining != 0 {
        let factor = stack_pop(results).expect("compiled sequence factor");
        if factor.call_free {
            run = append(Some(factor.expr), run);
        } else {
            suffix = append(Some(factor.expr), append(run, suffix));
            run = None;
            call_free = false;
        }
        remaining -= 1;
    }
    Factor {
        expr: append(run, suffix).expect("nonempty source composition"),
        call_free,
    }
}

/// Association leaves the order and scope of all factors intact. A finite
/// run gets its own demand, whose exhaustion can settle the surrounding
/// composition even if an adjacent recursive producer is still open.
pub(crate) fn group_finite_sequences(query: Expr) -> Expr {
    let mut jobs = Stack {
        slots: Vec::new(),
        used: 0,
    };
    let mut results: Stack<Factor> = Stack {
        slots: Vec::new(),
        used: 0,
    };
    stack_push(&mut jobs, Job::Visit(query));
    while let Some(job) = stack_pop(&mut jobs) {
        let factor = match job {
            Job::Visit(expr) => match expr {
                Expr::Seq(left, right) => {
                    schedule_sequence(&mut jobs, *left, *right);
                    continue;
                }
                Expr::Or(left, right) => {
                    stack_push(&mut jobs, Job::Binary(Connective::Union));
                    stack_push(&mut jobs, Job::Visit(*right));
                    stack_push(&mut jobs, Job::Visit(*left));
                    continue;
                }
                Expr::And(left, right) => {
                    stack_push(&mut jobs, Job::Binary(Connective::Intersection));
                    stack_push(&mut jobs, Job::Visit(*right));
                    stack_push(&mut jobs, Job::Visit(*left));
                    continue;
                }
                Expr::Conv(body) => {
                    stack_push(&mut jobs, Job::Converse);
                    stack_push(&mut jobs, Job::Visit(*body));
                    continue;
                }
                Expr::Call(_) => Factor {
                    expr,
                    call_free: false,
                },
                Expr::Zero | Expr::Span(_) => Factor {
                    expr,
                    call_free: true,
                },
            },
            Job::Binary(connective) => {
                let right = stack_pop(&mut results).expect("compiled right factor");
                let left = stack_pop(&mut results).expect("compiled left factor");
                let expr = match connective {
                    Connective::Union => Expr::Or(Box::new(left.expr), Box::new(right.expr)),
                    Connective::Intersection => {
                        Expr::And(Box::new(left.expr), Box::new(right.expr))
                    }
                };
                Factor {
                    expr,
                    call_free: left.call_free && right.call_free,
                }
            }
            Job::Converse => {
                let factor = stack_pop(&mut results).expect("compiled converse factor");
                Factor {
                    expr: Expr::Conv(Box::new(factor.expr)),
                    call_free: factor.call_free,
                }
            }
            Job::Sequence(count) => group_sequence(&mut results, count),
        };
        stack_push(&mut results, factor);
    }
    stack_pop(&mut results)
        .expect("compiled source expression")
        .expr
}
