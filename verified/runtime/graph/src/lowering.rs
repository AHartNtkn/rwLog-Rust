use rwlog_term::TermId;

use crate::native_storage::unbox;
use crate::{Expr, Instruction, SourceTerm, Span};

pub(crate) const EMPTY: usize = 0;

pub(crate) fn emit<T>(nodes: &mut Vec<T>, instruction: T) -> usize {
    let index = nodes.len();
    nodes.push(instruction);
    index
}

pub(crate) trait TermSink {
    fn variable(&mut self, index: usize) -> TermId;
    fn symbol(&mut self, name: String) -> TermId;
    fn application(&mut self, function: TermId, argument: TermId) -> TermId;
}

enum TermJob {
    Visit(SourceTerm),
    App,
}

/// Occupied cells form a prefix. Reusing a vacated cell keeps storage bounded by peak depth.
pub(crate) struct Stack<T> {
    pub slots: Vec<Option<T>>,
    pub used: usize,
}

pub(crate) fn stack_push<T>(stack: &mut Stack<T>, value: T) {
    if stack.used == stack.slots.len() {
        stack.slots.push(Some(value));
    } else {
        stack.slots[stack.used] = Some(value);
    }
    stack.used += 1;
}

pub(crate) fn stack_pop<T>(stack: &mut Stack<T>) -> Option<T> {
    if stack.used == 0 {
        return None;
    }
    stack.used -= 1;
    std::mem::replace(&mut stack.slots[stack.used], None)
}

fn schedule_term<S: TermSink>(
    sink: &mut S,
    jobs: &mut Stack<TermJob>,
    results: &mut Stack<TermId>,
    term: SourceTerm,
) {
    match term {
        SourceTerm::Var(index) => stack_push(results, sink.variable(index)),
        SourceTerm::Sym(name) => stack_push(results, sink.symbol(name)),
        SourceTerm::App(function, argument) => {
            stack_push(jobs, TermJob::App);
            stack_push(jobs, TermJob::Visit(unbox(argument)));
            stack_push(jobs, TermJob::Visit(unbox(function)));
        }
    }
}

pub(crate) fn compile_term<S: TermSink>(sink: &mut S, term: SourceTerm) -> TermId {
    let mut jobs = Stack {
        slots: Vec::new(),
        used: 0,
    };
    let mut results = Stack {
        slots: Vec::new(),
        used: 0,
    };
    stack_push(&mut jobs, TermJob::Visit(term));
    while let Some(job) = stack_pop(&mut jobs) {
        match job {
            TermJob::Visit(term) => schedule_term(sink, &mut jobs, &mut results, term),
            TermJob::App => {
                let argument = stack_pop(&mut results).expect("compiled argument");
                let function = stack_pop(&mut results).expect("compiled function");
                stack_push(&mut results, sink.application(function, argument));
            }
        }
    }
    stack_pop(&mut results).expect("compiled term")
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

pub(crate) struct CallFixup {
    pub index: usize,
    pub relation: String,
}

pub(crate) trait DefinitionLookup {
    fn definition(&self, relation: &String) -> Option<usize>;
}

pub(crate) fn patch_calls<D: DefinitionLookup>(
    nodes: &mut Vec<Instruction>,
    calls: &[CallFixup],
    definitions: &D,
) -> bool {
    let mut position = 0;
    while position < calls.len() {
        let call = &calls[position];
        if !patch_call(nodes, call.index, definitions.definition(&call.relation)) {
            return false;
        }
        position += 1;
    }
    true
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
    jobs: &mut Stack<ExprJob>,
    expr: Expr,
    left: usize,
    right: usize,
) -> Visit {
    match expr {
        Expr::Zero => Visit::Empty,
        Expr::Span(span) => Visit::Span(span),
        Expr::Call(name) => Visit::Call(name),
        Expr::Or(a, b) => {
            stack_push(jobs, ExprJob::Choice);
            stack_push(jobs, ExprJob::Visit(unbox(b), left, right));
            stack_push(jobs, ExprJob::Visit(unbox(a), left, right));
            Visit::Descend
        }
        Expr::And(a, b) => {
            stack_push(jobs, ExprJob::Both(left));
            stack_push(jobs, ExprJob::Visit(unbox(b), left, right));
            stack_push(jobs, ExprJob::Visit(unbox(a), left, right));
            Visit::Descend
        }
        Expr::Seq(a, b) => {
            let ((a_left, a_right), (b_left, b_right)) = composition_slots(left, right);
            stack_push(jobs, ExprJob::Hide);
            stack_push(jobs, ExprJob::Both(0));
            stack_push(jobs, ExprJob::Visit(unbox(b), b_left, b_right));
            stack_push(jobs, ExprJob::Visit(unbox(a), a_left, a_right));
            Visit::Descend
        }
        Expr::Conv(body) => {
            stack_push(jobs, ExprJob::Visit(unbox(body), right, left));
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
