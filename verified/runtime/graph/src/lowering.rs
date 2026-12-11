use rwlog_term::TermId;

use crate::{Expr, Instruction, Span};

pub(crate) const EMPTY: usize = 0;

pub(crate) fn emit(nodes: &mut Vec<Instruction>, instruction: Instruction) -> usize {
    let index = nodes.len();
    nodes.push(instruction);
    index
}

pub(crate) fn composition_slots(left: usize, right: usize) -> ((usize, usize), (usize, usize)) {
    ((left + 1, 0), (0, right + 1))
}

pub(crate) fn span_slots(left: usize, right: usize, locals: usize) -> (usize, usize) {
    (left + locals, right + locals)
}

pub(crate) fn resolved_call(target: Option<usize>, left: usize, right: usize) -> Instruction {
    let target = match target {
        Some(address) => address,
        None => EMPTY,
    };
    Instruction::Call {
        target,
        left,
        right,
    }
}

pub(crate) fn patch_call(
    nodes: &mut Vec<Instruction>,
    index: usize,
    target: Option<usize>,
) -> bool {
    let instruction = &mut nodes[index];
    match *instruction {
        Instruction::Call { left, right, .. } => {
            *instruction = resolved_call(target, left, right);
            true
        }
        _ => false,
    }
}

pub(crate) enum ExprJob {
    Visit(Expr, usize, usize),
    Choice,
    Both(usize),
    Hide,
}

pub(crate) enum Visit {
    Empty,
    Span(Span),
    Call(String),
    Descend,
}

pub(crate) fn schedule_expr(
    jobs: &mut Vec<ExprJob>,
    expr: Expr,
    left: usize,
    right: usize,
) -> Visit {
    match expr {
        Expr::Zero => Visit::Empty,
        Expr::Span(span) => Visit::Span(span),
        Expr::Call(name) => Visit::Call(name),
        Expr::Or(a, b) => {
            jobs.push(ExprJob::Choice);
            jobs.push(ExprJob::Visit(*b, left, right));
            jobs.push(ExprJob::Visit(*a, left, right));
            Visit::Descend
        }
        Expr::And(a, b) => {
            jobs.push(ExprJob::Both(left));
            jobs.push(ExprJob::Visit(*b, left, right));
            jobs.push(ExprJob::Visit(*a, left, right));
            Visit::Descend
        }
        Expr::Seq(a, b) => {
            let ((a_left, a_right), (b_left, b_right)) = composition_slots(left, right);
            jobs.push(ExprJob::Hide);
            jobs.push(ExprJob::Both(0));
            jobs.push(ExprJob::Visit(*b, b_left, b_right));
            jobs.push(ExprJob::Visit(*a, a_left, a_right));
            Visit::Descend
        }
        Expr::Conv(body) => {
            jobs.push(ExprJob::Visit(*body, right, left));
            Visit::Descend
        }
    }
}

pub(crate) fn emit_span(
    nodes: &mut Vec<Instruction>,
    left: (TermId, TermId),
    right: (TermId, TermId),
    constraints: &[TermId],
    locals: usize,
) -> usize {
    let left = emit(nodes, Instruction::Equation(left.0, left.1));
    let right = emit(nodes, Instruction::Equation(right.0, right.1));
    let mut tail = emit(nodes, Instruction::Unit);
    let mut remaining = constraints.len();
    while remaining > 0 {
        remaining -= 1;
        let domain = emit(nodes, Instruction::Domain(constraints[remaining]));
        tail = emit(
            nodes,
            Instruction::Both {
                left: domain,
                right: tail,
            },
        );
    }
    let rest = emit(
        nodes,
        Instruction::Both {
            left: right,
            right: tail,
        },
    );
    let body = emit(nodes, Instruction::Both { left, right: rest });
    emit(
        nodes,
        Instruction::Hide {
            count: locals,
            body,
        },
    )
}
