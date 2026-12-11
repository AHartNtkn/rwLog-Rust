use rwlog_term::TermId;

use crate::lowering::{
    compile_term, emit, emit_span, patch_calls, schedule_expr, span_slots, stack_pop, stack_push,
    CallFixup, DefinitionLookup, ExprJob, Stack, TermSink, Visit, EMPTY,
};
use crate::{Expr, Instruction, SourceTerm, Span};

pub(crate) trait PlanAdapter: TermSink + DefinitionLookup {
    fn begin_span(&mut self);
    fn local_count(&self) -> usize;
    fn endpoint(&mut self, slot: usize) -> TermId;
    fn insert_definition(&mut self, name: String, root: usize);
    fn note_span(&mut self, root: usize, left: usize, right: usize);
    fn note_join(&mut self, node: usize, slot: usize);
}

struct Tape {
    nodes: Vec<Instruction>,
    calls: Vec<CallFixup>,
}

fn compile_span<A: PlanAdapter>(
    adapter: &mut A,
    nodes: &mut Vec<Instruction>,
    span: Span,
    left: usize,
    right: usize,
) -> usize {
    let Span { l, r, mut c } = span;
    adapter.begin_span();
    let left_pattern = compile_term(adapter, l);
    let right_pattern = compile_term(adapter, r);
    let mut constraints = Vec::new();
    let mut position = 0;
    while position < c.len() {
        let constraint = std::mem::replace(&mut c[position], SourceTerm::Var(0));
        constraints.push(compile_term(adapter, constraint));
        position += 1;
    }
    let count = adapter.local_count();
    let (scoped_left, scoped_right) = span_slots(left, right, count);
    let left_slot = adapter.endpoint(scoped_left);
    let right_slot = adapter.endpoint(scoped_right);
    let root = emit_span(
        nodes,
        (left_slot, left_pattern),
        (right_slot, right_pattern),
        &constraints,
        count,
    );
    adapter.note_span(root, left, right);
    root
}

fn pop_operands(results: &mut Stack<usize>) -> (usize, usize) {
    let right = stack_pop(results).expect("compiled right child");
    let left = stack_pop(results).expect("compiled left child");
    (left, right)
}

fn compile_expression<A: PlanAdapter>(adapter: &mut A, tape: &mut Tape, query: Expr) -> usize {
    let mut jobs = Stack {
        slots: Vec::new(),
        used: 0,
    };
    let mut results = Stack {
        slots: Vec::new(),
        used: 0,
    };
    stack_push(&mut jobs, ExprJob::Visit(query, 0, 1));
    while let Some(job) = stack_pop(&mut jobs) {
        match job {
            ExprJob::Visit(expr, left, right) => {
                match schedule_expr(&mut jobs, expr, left, right) {
                    Visit::Empty => stack_push(&mut results, EMPTY),
                    Visit::Span(span) => stack_push(
                        &mut results,
                        compile_span(adapter, &mut tape.nodes, span, left, right),
                    ),
                    Visit::Call(name) => {
                        let node = emit(
                            &mut tape.nodes,
                            Instruction::Call {
                                target: EMPTY,
                                left,
                                right,
                            },
                        );
                        tape.calls.push(CallFixup {
                            index: node,
                            relation: name,
                        });
                        stack_push(&mut results, node);
                    }
                    Visit::Descend => (),
                }
            }
            ExprJob::Choice => {
                let (left, right) = pop_operands(&mut results);
                let root = emit(&mut tape.nodes, Instruction::Choice { left, right });
                stack_push(&mut results, root);
            }
            ExprJob::Both(slot) => {
                let (left, right) = pop_operands(&mut results);
                let root = emit(&mut tape.nodes, Instruction::Both { left, right });
                adapter.note_join(root, slot);
                stack_push(&mut results, root);
            }
            ExprJob::Hide => {
                let body = stack_pop(&mut results).expect("compiled composition");
                stack_push(
                    &mut results,
                    emit(&mut tape.nodes, Instruction::Hide { count: 1, body }),
                );
            }
        }
    }
    stack_pop(&mut results).expect("compiled expression")
}

pub(crate) fn compile_program<A: PlanAdapter>(
    adapter: &mut A,
    definitions: &mut [Option<(String, Expr)>],
    query: Expr,
) -> (Vec<Instruction>, usize) {
    let mut tape = Tape {
        nodes: Vec::new(),
        calls: Vec::new(),
    };
    tape.nodes.push(Instruction::Empty);
    let mut position = 0;
    while position < definitions.len() {
        let (name, body) = std::mem::replace(&mut definitions[position], None)
            .expect("each source definition is taken once");
        let root = compile_expression(adapter, &mut tape, body);
        adapter.insert_definition(name, root);
        position += 1;
    }
    let root = compile_expression(adapter, &mut tape, query);
    assert!(
        patch_calls(&mut tape.nodes, &tape.calls, adapter),
        "only call instructions record a fixup"
    );
    (tape.nodes, root)
}
