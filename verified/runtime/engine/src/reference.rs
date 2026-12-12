//! Protected epoch-1 reference work. Each round supplies candidates for checking.

use crate::source_tape::{CheckedSource, Tape};
use rwlog_answers::{Answer, AnswerError, AnswerJob, JobStep};
use rwlog_certificate::source::{Instruction, APPLICATION, SYMBOL, VARIABLE};
use rwlog_graph::Arena;
use rwlog_term::{Node, TermId};
use std::collections::HashMap;
use std::sync::Arc;

/// Positions are zero-based in the surviving normalized round products.
pub(crate) enum ReferenceStep {
    Pending,
    Emit(Arc<Answer>),
    Complete,
}

/// Normalization needs only a chain's two boundary factors and whether the
/// entire chain consists of one span. Every other normalized product has a call.
#[derive(Clone)]
enum Product {
    Closed(Arc<Answer>),
    Open {
        first: Option<Arc<Answer>>,
        last: Option<Arc<Answer>>,
    },
}

type Products = Vec<Product>;

impl Product {
    fn call() -> Self {
        Self::Open {
            first: None,
            last: None,
        }
    }

    fn first(&self) -> Option<&Arc<Answer>> {
        match self {
            Self::Closed(span) => Some(span),
            Self::Open { first, .. } => first.as_ref(),
        }
    }

    fn last(&self) -> Option<&Arc<Answer>> {
        match self {
            Self::Closed(span) => Some(span),
            Self::Open { last, .. } => last.as_ref(),
        }
    }

    fn concatenate(left: &Self, right: &Self) -> Self {
        Self::Open {
            first: left.first().cloned(),
            last: right.last().cloned(),
        }
    }

    fn compose(left: &Self, right: &Self, fused: Arc<Answer>) -> Self {
        match (left, right) {
            (Self::Closed(_), Self::Closed(_)) => Self::Closed(fused),
            (Self::Closed(_), _) => Self::Open {
                first: Some(fused),
                last: right.last().cloned(),
            },
            (_, Self::Closed(_)) => Self::Open {
                first: left.first().cloned(),
                last: Some(fused),
            },
            _ => Self::concatenate(left, right),
        }
    }
}

#[derive(Clone, Copy)]
enum Binary {
    Union,
    Compose,
    Meet,
}

#[derive(Clone, Copy)]
struct Visit {
    expression: usize,
    depth: usize,
    converse: bool,
}

struct ReadLeaf {
    expression: usize,
    converse: bool,
    pending: Vec<usize>,
    handles: HashMap<usize, TermId>,
    locals: HashMap<usize, usize>,
    endpoint: [TermId; 2],
    guards: Vec<TermId>,
    next: usize,
    visible_width: usize,
}

impl ReadLeaf {
    fn new(expression: usize, converse: bool) -> Self {
        Self {
            expression,
            converse,
            pending: Vec::new(),
            handles: HashMap::new(),
            locals: HashMap::new(),
            endpoint: [0, 0],
            guards: Vec::new(),
            next: 0,
            visible_width: 0,
        }
    }

    fn queue(&mut self, term: usize) -> Result<(), AnswerError> {
        push(&mut self.pending, term)
    }

    fn term_step(
        &mut self,
        tape: &Tape,
        arena: &mut Arena,
        term: usize,
    ) -> Result<(), AnswerError> {
        let &(tag, first, second) = tape.terms.get(term).ok_or(AnswerError::Malformed)?;
        let node = match tag {
            VARIABLE => {
                let slot = if let Some(&slot) = self.locals.get(&first) {
                    slot
                } else {
                    self.locals
                        .try_reserve(1)
                        .map_err(|_| AnswerError::Capacity)?;
                    let slot = self.locals.len();
                    self.locals.insert(first, slot);
                    slot
                };
                Node::Var(slot)
            }
            SYMBOL => {
                let name = tape.symbols.get(first).ok_or(AnswerError::Malformed)?;
                let symbol = arena.intern_symbol(name);
                if arena.symbol(symbol) != Some(name.as_str()) {
                    return Err(AnswerError::Malformed);
                }
                Node::Sym(symbol)
            }
            APPLICATION if first < term && second < term => {
                let Some(&function) = self.handles.get(&first) else {
                    return self.queue(first);
                };
                let Some(&argument) = self.handles.get(&second) else {
                    return self.queue(second);
                };
                Node::App(function, argument)
            }
            _ => return Err(AnswerError::Malformed),
        };
        self.handles
            .try_reserve(1)
            .map_err(|_| AnswerError::Capacity)?;
        self.handles.insert(term, arena.intern(node));
        self.pending.pop();
        Ok(())
    }
}

/// A composition renames its common endpoint to column zero and then hides
/// it. All term matching, occurs checking, and residual readback are shared.
enum FusionStage {
    LeftPorts,
    RightPorts(Arc<Answer>),
    Join(Arc<Answer>, Arc<Answer>),
    Hide(Arc<Answer>),
}

struct Fusion {
    operation: Binary,
    left: Arc<Answer>,
    right: Arc<Answer>,
    stage: FusionStage,
    job: Option<AnswerJob>,
}

enum FusionResult {
    Pending,
    Ready(Option<Arc<Answer>>),
}

impl Fusion {
    fn new(operation: Binary, left: Arc<Answer>, right: Arc<Answer>) -> Self {
        let stage = match operation {
            Binary::Compose => FusionStage::LeftPorts,
            Binary::Meet => FusionStage::Join(left.clone(), right.clone()),
            Binary::Union => unreachable!("union does not fuse spans"),
        };
        Self {
            operation,
            left,
            right,
            stage,
            job: None,
        }
    }

    fn step(&mut self, arena: &mut Arena) -> Result<FusionResult, AnswerError> {
        // A failing job owns its step. Retaining the input rows and phase
        // restarts only that job on retry, at the same product pair.
        let job = self.job.take().unwrap_or_else(|| match &self.stage {
            FusionStage::LeftPorts => AnswerJob::start_transport(self.left.clone(), 1, 0),
            FusionStage::RightPorts(_) => AnswerJob::start_transport(self.right.clone(), 0, 2),
            FusionStage::Join(left, right) => AnswerJob::start_join(left.clone(), right.clone()),
            FusionStage::Hide(row) => AnswerJob::start_hide_prefix(row.clone(), 1),
        });
        let answer = match job.step(arena)? {
            JobStep::Pending(next) => {
                self.job = Some(next);
                return Ok(FusionResult::Pending);
            }
            JobStep::Ready(answer) => answer,
        };
        match (&self.stage, self.operation) {
            (FusionStage::LeftPorts, _) => {
                self.stage =
                    FusionStage::RightPorts(Arc::new(answer.ok_or(AnswerError::Malformed)?));
            }
            (FusionStage::RightPorts(left), _) => {
                self.stage = FusionStage::Join(
                    left.clone(),
                    Arc::new(answer.ok_or(AnswerError::Malformed)?),
                );
            }
            (FusionStage::Join(..), Binary::Compose) => {
                let Some(answer) = answer else {
                    return Ok(FusionResult::Ready(None));
                };
                self.stage = FusionStage::Hide(Arc::new(answer));
            }
            (FusionStage::Join(..), Binary::Meet) | (FusionStage::Hide(_), Binary::Compose) => {
                if matches!(self.stage, FusionStage::Hide(_)) && answer.is_none() {
                    return Err(AnswerError::Malformed);
                }
                return Ok(FusionResult::Ready(answer.map(Arc::new)));
            }
            _ => unreachable!("fusion operation and phase agree"),
        }
        Ok(FusionResult::Pending)
    }
}

fn push<T>(items: &mut Vec<T>, item: T) -> Result<(), AnswerError> {
    items.try_reserve(1).map_err(|_| AnswerError::Capacity)?;
    items.push(item);
    Ok(())
}

struct Cross {
    operation: Binary,
    left: Products,
    right: Products,
    i: usize,
    j: usize,
    output: Products,
    fusion: Option<Fusion>,
}

impl Cross {
    fn new(operation: Binary, left: Products, right: Products) -> Self {
        Self {
            operation,
            left,
            right,
            i: 0,
            j: 0,
            output: Vec::new(),
            fusion: None,
        }
    }

    fn finished(&self) -> bool {
        self.i == self.left.len() || self.right.is_empty()
    }

    fn step(&mut self, arena: &mut Arena) -> Result<(), AnswerError> {
        let left = &self.left[self.i];
        let right = &self.right[self.j];
        let product = if let Some(fusion) = &mut self.fusion {
            match fusion.step(arena)? {
                FusionResult::Pending => return Ok(()),
                FusionResult::Ready(result) => result.map(|span| match self.operation {
                    Binary::Compose => Product::compose(left, right, span),
                    Binary::Meet => Product::Closed(span),
                    Binary::Union => unreachable!("union does not form pairs"),
                }),
            }
        } else {
            let operands = match self.operation {
                Binary::Compose => left.last().zip(right.first()),
                Binary::Meet => match (left, right) {
                    (Product::Closed(left), Product::Closed(right)) => Some((left, right)),
                    _ => None,
                },
                Binary::Union => unreachable!("union does not form pairs"),
            };
            if let Some((left, right)) = operands {
                self.fusion = Some(Fusion::new(self.operation, left.clone(), right.clone()));
                return Ok(());
            }
            Some(match self.operation {
                Binary::Compose => Product::concatenate(left, right),
                Binary::Meet => Product::call(),
                Binary::Union => unreachable!("union does not form pairs"),
            })
        };
        if let Some(product) = product {
            push(&mut self.output, product)?;
        }
        self.fusion = None;
        self.j += 1;
        if self.j == self.right.len() {
            self.j = 0;
            self.i += 1;
        }
        Ok(())
    }
}

enum Frame {
    Visit(Visit),
    Leaf(ReadLeaf),
    Combine(Binary),
    Union {
        left: Products,
        right: std::vec::IntoIter<Product>,
    },
    Cross(Cross),
}

struct Emissions {
    products: Products,
    next: usize,
    complete: bool,
}

pub(crate) struct Reference {
    source: CheckedSource,
    cached: Vec<[Option<Arc<Answer>>; 2]>,
    depth: usize,
    frames: Vec<Frame>,
    values: Vec<Products>,
    emissions: Option<Emissions>,
    closed: bool,
}

impl Reference {
    pub(crate) fn new(source: CheckedSource) -> Self {
        let root = source.root();
        let cached = vec![[None, None]; source.tape().expressions.len()];
        Self {
            source,
            cached,
            depth: 0,
            frames: vec![Frame::Visit(Visit {
                expression: root,
                depth: 0,
                converse: false,
            })],
            values: Vec::new(),
            emissions: None,
            closed: false,
        }
    }

    fn finish(&mut self, products: Products) -> Result<(), AnswerError> {
        push(&mut self.values, products)?;
        self.frames.pop();
        Ok(())
    }

    fn visit(&mut self, visit: Visit) -> Result<(), AnswerError> {
        let instruction = *self
            .source
            .tape()
            .expressions
            .get(visit.expression)
            .ok_or(AnswerError::Malformed)?;
        match instruction {
            Instruction::Zero => self.finish(Vec::new()),
            Instruction::Span { .. } => {
                if let Some(row) = &self.cached[visit.expression][usize::from(visit.converse)] {
                    self.finish(vec![Product::Closed(row.clone())])
                } else {
                    *self.frames.last_mut().expect("span visit") =
                        Frame::Leaf(ReadLeaf::new(visit.expression, visit.converse));
                    Ok(())
                }
            }
            Instruction::Call { definition } => {
                if visit.depth == 0 {
                    return self.finish(vec![Product::call()]);
                }
                let body = self.source.body(definition).ok_or(AnswerError::Malformed)?;
                *self.frames.last_mut().expect("call visit") = Frame::Visit(Visit {
                    expression: body,
                    depth: visit.depth - 1,
                    ..visit
                });
                Ok(())
            }
            Instruction::Conv { body } => {
                *self.frames.last_mut().expect("converse visit") = Frame::Visit(Visit {
                    expression: body,
                    converse: !visit.converse,
                    ..visit
                });
                Ok(())
            }
            Instruction::Or { left, right } => self.visit_binary(visit, Binary::Union, left, right),
            Instruction::And { left, right } => self.visit_binary(visit, Binary::Meet, left, right),
            Instruction::Seq { left, right } => {
                self.visit_binary(visit, Binary::Compose, left, right)
            }
        }
    }

    fn visit_binary(
        &mut self,
        visit: Visit,
        operation: Binary,
        left: usize,
        right: usize,
    ) -> Result<(), AnswerError> {
        let (left, right) = if visit.converse && matches!(operation, Binary::Compose) {
            (right, left)
        } else {
            (left, right)
        };
        self.frames
            .try_reserve(2)
            .map_err(|_| AnswerError::Capacity)?;
        *self.frames.last_mut().expect("binary visit") = Frame::Combine(operation);
        self.frames.push(Frame::Visit(Visit {
            expression: right,
            ..visit
        }));
        self.frames.push(Frame::Visit(Visit {
            expression: left,
            ..visit
        }));
        Ok(())
    }

    fn read_leaf(&mut self, arena: &mut Arena) -> Result<(), AnswerError> {
        let Some(Frame::Leaf(read)) = self.frames.last_mut() else {
            unreachable!("leaf frame");
        };
        let tape = self.source.tape();
        let Some(&Instruction::Span {
            left,
            right,
            guards,
        }) = tape.expressions.get(read.expression)
        else {
            return Err(AnswerError::Malformed);
        };
        if let Some(&term) = read.pending.last() {
            return read.term_step(tape, arena, term);
        }

        let guard_count = guards
            .end
            .checked_sub(guards.first)
            .ok_or(AnswerError::Malformed)?;
        let next_root = match read.next {
            0 => Some(left),
            1 => Some(right),
            next if next - 2 < guard_count => Some(
                *tape
                    .guards
                    .get(guards.first + (next - 2))
                    .ok_or(AnswerError::Malformed)?,
            ),
            _ => None,
        };
        if let Some(term) = next_root {
            let Some(&handle) = read.handles.get(&term) else {
                return read.queue(term);
            };
            if read.next < 2 {
                read.endpoint[read.next] = handle;
                read.visible_width = read.locals.len();
            } else {
                push(&mut read.guards, handle)?;
            }
            read.next += 1;
            return Ok(());
        }

        let [left, right] = read.endpoint;
        let (left, right) = if read.converse {
            (right, left)
        } else {
            (left, right)
        };
        let row = Arc::new(Answer {
            width: read.locals.len(),
            visible_width: read.visible_width,
            columns: vec![(0, left), (1, right)],
            constraints: std::mem::take(&mut read.guards),
        });
        self.cached[read.expression][usize::from(read.converse)] = Some(row.clone());
        // Retain the leaf if appending it to the current products needs a retry.
        *self.frames.last_mut().expect("leaf frame") = Frame::Visit(Visit {
            expression: read.expression,
            depth: 0,
            converse: read.converse,
        });
        self.finish(vec![Product::Closed(row)])
    }

    fn normalize_step(&mut self, arena: &mut Arena) -> Result<(), AnswerError> {
        let Some(frame) = self.frames.last_mut() else {
            self.emissions = Some(Emissions {
                products: self.values.pop().expect("normalized round"),
                next: 0,
                complete: true,
            });
            return Ok(());
        };
        match frame {
            &mut Frame::Visit(visit) => self.visit(visit),
            Frame::Leaf(_) => self.read_leaf(arena),
            &mut Frame::Combine(operation) => {
                let right = self.values.pop().expect("right normalized operand");
                let left = self.values.pop().expect("left normalized operand");
                *frame = match operation {
                    Binary::Union => Frame::Union {
                        left,
                        right: right.into_iter(),
                    },
                    _ => Frame::Cross(Cross::new(operation, left, right)),
                };
                Ok(())
            }
            Frame::Union { left, right } => {
                if right.len() == 0 {
                    self.values
                        .try_reserve(1)
                        .map_err(|_| AnswerError::Capacity)?;
                    self.values.push(std::mem::take(left));
                    self.frames.pop();
                } else {
                    left.try_reserve(1).map_err(|_| AnswerError::Capacity)?;
                    left.push(right.next().expect("remaining union product"));
                }
                Ok(())
            }
            Frame::Cross(cross) => {
                if cross.finished() {
                    self.values
                        .try_reserve(1)
                        .map_err(|_| AnswerError::Capacity)?;
                    self.values.push(std::mem::take(&mut cross.output));
                    self.frames.pop();
                    Ok(())
                } else {
                    cross.step(arena)
                }
            }
        }
    }

    /// Spend one reference step. A failed reserve leaves the depth and the
    /// current product unchanged, and never yields a completion candidate.
    pub(crate) fn step(&mut self, arena: &mut Arena) -> Result<ReferenceStep, AnswerError> {
        if self.closed {
            return Ok(ReferenceStep::Complete);
        }
        let Some(emissions) = &mut self.emissions else {
            self.normalize_step(arena)?;
            return Ok(ReferenceStep::Pending);
        };
        let product = emissions.next;
        if let Some(result) = emissions.products.get(product) {
            emissions.next += 1;
            return Ok(match result {
                Product::Closed(span) => ReferenceStep::Emit(span.clone()),
                Product::Open { .. } => {
                    emissions.complete = false;
                    ReferenceStep::Pending
                }
            });
        }
        if emissions.complete {
            self.closed = true;
            return Ok(ReferenceStep::Complete);
        }
        let depth = self.depth.checked_add(1).ok_or(AnswerError::Capacity)?;
        push(
            &mut self.frames,
            Frame::Visit(Visit {
                expression: self.source.root(),
                depth,
                converse: false,
            }),
        )?;
        self.depth = depth;
        self.emissions = None;
        Ok(ReferenceStep::Pending)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rwlog_graph::{Expr, SourceProgram, SourceTerm, Span};

    fn symbol(name: &str) -> SourceTerm {
        SourceTerm::Sym(name.into())
    }

    fn span(left: &str, right: &str) -> Expr {
        Expr::Span(Span {
            l: symbol(left),
            r: symbol(right),
            c: Vec::new(),
        })
    }

    fn pair(arena: &Arena, row: &Answer) -> (String, String) {
        let endpoint = |i: usize| {
            let Node::Sym(symbol) = arena.nodes()[row.columns[i].1] else {
                panic!("ground endpoint expected");
            };
            arena.symbol(symbol).unwrap().to_owned()
        };
        (endpoint(0), endpoint(1))
    }

    fn run(program: &SourceProgram, query: &Expr) -> (Vec<(usize, Arc<Answer>)>, usize, Arena) {
        let mut lane = Reference::new(CheckedSource::build(program, query).unwrap());
        let mut arena = Arena::new();
        let mut answers = Vec::new();
        for _ in 0..1000 {
            match lane.step(&mut arena).unwrap() {
                ReferenceStep::Pending => {}
                ReferenceStep::Emit(row) => answers.push((lane.depth, row)),
                ReferenceStep::Complete => return (answers, lane.depth, arena),
            }
        }
        panic!("small reference lane should finish");
    }

    #[test]
    fn failed_fusion_prunes_a_recursive_branch_before_completion() {
        let call = Expr::Call("loop".into());
        let program = SourceProgram {
            defs: vec![("loop".into(), call.clone())],
            ..SourceProgram::default()
        };
        let clash = Expr::Seq(Box::new(span("a", "b")), Box::new(span("c", "d")));
        let impossible = Expr::Seq(Box::new(call), Box::new(clash));
        let query = Expr::Or(Box::new(impossible), Box::new(span("seed", "out")));
        let (answers, completion, arena) = run(&program, &query);
        assert_eq!(completion, 0);
        assert_eq!(answers.len(), 1);
        assert_eq!(pair(&arena, &answers[0].1), ("seed".into(), "out".into()));
    }

    #[test]
    fn a_proved_occurrence_cycle_prunes_the_actual_reference_meet() {
        let x = SourceTerm::Var(4);
        let y = SourceTerm::Var(9);
        let wrap = |variable| SourceTerm::App(Box::new(symbol("f")), Box::new(variable));
        let left = Expr::Span(Span {
            l: x.clone(),
            r: wrap(x),
            c: Vec::new(),
        });
        let right = Expr::Span(Span {
            l: wrap(y.clone()),
            r: y,
            c: Vec::new(),
        });
        let impossible = Expr::And(Box::new(left), Box::new(right));
        let query = Expr::Or(Box::new(impossible), Box::new(span("seed", "out")));
        let (answers, completion, arena) = run(&SourceProgram::default(), &query);
        assert_eq!(completion, 0);
        assert_eq!(answers.len(), 1);
        assert_eq!(pair(&arena, &answers[0].1), ("seed".into(), "out".into()));
    }

    #[test]
    fn an_open_round_emits_its_singleton_spans_before_expanding_calls() {
        let program = SourceProgram {
            defs: vec![("finite".into(), span("c", "d"))],
            ..SourceProgram::default()
        };
        let query = Expr::Or(
            Box::new(span("a", "b")),
            Box::new(Expr::Call("finite".into())),
        );
        let (answers, completion, arena) = run(&program, &query);
        assert_eq!(completion, 1);
        assert_eq!(
            answers.iter().map(|(depth, _)| *depth).collect::<Vec<_>>(),
            vec![0, 1, 1]
        );
        assert_eq!(pair(&arena, &answers[0].1), pair(&arena, &answers[1].1));
        assert_eq!(pair(&arena, &answers[2].1), ("c".into(), "d".into()));
    }

    #[test]
    fn converse_composition_keeps_each_leafs_independent_local_scope() {
        let constrained = |left, right, sort| {
            Expr::Span(Span {
                l: left,
                r: right,
                c: vec![SourceTerm::App(
                    Box::new(symbol(sort)),
                    Box::new(SourceTerm::Var(usize::MAX)),
                )],
            })
        };
        let left = constrained(SourceTerm::Var(usize::MAX), symbol("middle"), "l");
        let right = constrained(symbol("middle"), SourceTerm::Var(usize::MAX), "r");
        let query = Expr::Conv(Box::new(Expr::Seq(Box::new(left), Box::new(right))));
        let (answers, completion, arena) = run(&SourceProgram::default(), &query);
        assert_eq!(completion, 0);
        let span = &answers[0].1;
        assert_eq!(span.width, 2);
        assert_eq!(arena.nodes()[span.columns[0].1], Node::Var(0));
        assert_eq!(arena.nodes()[span.columns[1].1], Node::Var(1));
        for (index, expected) in ["r", "l"].into_iter().enumerate() {
            let Node::App(sort, value) = arena.nodes()[span.constraints[index]] else {
                panic!("sort guard");
            };
            assert_eq!(arena.nodes()[value], Node::Var(index));
            let Node::Sym(sort) = arena.nodes()[sort] else {
                panic!("sort symbol");
            };
            assert_eq!(arena.symbol(sort), Some(expected));
        }
    }

    #[test]
    fn conjunction_keeps_both_endpoint_restrictions() {
        let left = Expr::Span(Span {
            l: symbol("a"),
            r: SourceTerm::Var(1),
            c: Vec::new(),
        });
        let right = Expr::Span(Span {
            l: SourceTerm::Var(1),
            r: symbol("b"),
            c: Vec::new(),
        });
        let query = Expr::And(Box::new(left), Box::new(right));
        let (answers, completion, arena) = run(&SourceProgram::default(), &query);
        assert_eq!(completion, 0);
        assert_eq!(pair(&arena, &answers[0].1), ("a".into(), "b".into()));
    }
}
