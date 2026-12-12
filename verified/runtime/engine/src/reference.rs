//! Protected epoch-1 reference work. Each round supplies candidates for checking.

use rwlog_answers::{Answer, AnswerError, FusionStep, SpanFusion, SpanOperation};
use rwlog_certificate::recorded_refutation::{RecordedRefutation, Status as RefutationStatus};
use rwlog_graph::{Arena, Expr, SourceProgram, SourceTerm, Span};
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

enum Expression {
    Zero,
    Span(Leaf),
    Binary(Binary, usize, usize),
    Converse(usize),
    Call(String),
}

/// A span template is lowered once, independently of the number of rounds.
/// Its local variables are numbered in original endpoint, then guard order.
struct Leaf {
    terms: Vec<TemplateNode>,
    endpoints: [usize; 2],
    guards: Vec<usize>,
    width: usize,
    visible_width: usize,
    cached: [Option<Arc<Answer>>; 2],
}

enum TemplateNode {
    Var(usize),
    Sym(String),
    App(usize, usize),
}

fn lower_template(
    terms: &mut Vec<TemplateNode>,
    locals: &mut HashMap<usize, usize>,
    root: &SourceTerm,
) -> usize {
    enum Visit<'a> {
        Term(&'a SourceTerm),
        App,
    }
    let mut pending = vec![Visit::Term(root)];
    let mut results = Vec::new();
    while let Some(visit) = pending.pop() {
        let node = match visit {
            Visit::Term(SourceTerm::Var(id)) => {
                let next = locals.len();
                TemplateNode::Var(*locals.entry(*id).or_insert(next))
            }
            Visit::Term(SourceTerm::Sym(name)) => TemplateNode::Sym(name.clone()),
            Visit::Term(SourceTerm::App(left, right)) => {
                pending.push(Visit::App);
                pending.push(Visit::Term(right));
                pending.push(Visit::Term(left));
                continue;
            }
            Visit::App => {
                let right = results.pop().expect("template argument");
                let left = results.pop().expect("template function");
                TemplateNode::App(left, right)
            }
        };
        results.push(terms.len());
        terms.push(node);
    }
    results.pop().expect("template root")
}

impl Leaf {
    fn new(span: &Span) -> Self {
        let mut terms = Vec::new();
        let mut locals = HashMap::new();
        let left = lower_template(&mut terms, &mut locals, &span.l);
        let right = lower_template(&mut terms, &mut locals, &span.r);
        let visible_width = locals.len();
        let guards = span
            .c
            .iter()
            .map(|guard| lower_template(&mut terms, &mut locals, guard))
            .collect();
        Self {
            terms,
            endpoints: [left, right],
            guards,
            width: locals.len(),
            visible_width,
            cached: [None, None],
        }
    }
}

fn lower_expression(expressions: &mut Vec<Expression>, expr: &Expr) -> usize {
    let root = expressions.len();
    expressions.push(Expression::Zero);
    let mut pending = vec![(root, expr)];
    while let Some((address, current)) = pending.pop() {
        expressions[address] = match current {
            Expr::Zero => Expression::Zero,
            Expr::Span(span) => Expression::Span(Leaf::new(span)),
            Expr::Call(name) => Expression::Call(name.clone()),
            Expr::Conv(child) => {
                let next = expressions.len();
                expressions.push(Expression::Zero);
                pending.push((next, child));
                Expression::Converse(next)
            }
            Expr::Or(left, right) | Expr::Seq(left, right) | Expr::And(left, right) => {
                let op = match current {
                    Expr::Or(..) => Binary::Union,
                    Expr::Seq(..) => Binary::Compose,
                    _ => Binary::Meet,
                };
                let left_address = expressions.len();
                expressions.push(Expression::Zero);
                let right_address = expressions.len();
                expressions.push(Expression::Zero);
                pending.push((right_address, right));
                pending.push((left_address, left));
                Expression::Binary(op, left_address, right_address)
            }
        };
    }
    root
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
    handles: Vec<TermId>,
}

/// Reuse the shared solver and check its substitution receipt before retaining
/// any successful normalized span.
struct Fusion {
    operation: SpanOperation,
    left: Arc<Answer>,
    right: Arc<Answer>,
    job: Option<SpanFusion>,
    refutation: Option<RecordedRefutation>,
}

enum FusionResult {
    Pending,
    Ready(Option<Arc<Answer>>),
}

impl Fusion {
    fn new(operation: Binary, left: Arc<Answer>, right: Arc<Answer>) -> Self {
        let operation = match operation {
            Binary::Compose => SpanOperation::Compose,
            Binary::Meet => SpanOperation::Meet,
            Binary::Union => unreachable!("union does not fuse spans"),
        };
        Self {
            operation,
            left,
            right,
            job: None,
            refutation: None,
        }
    }

    fn step(&mut self, arena: &mut Arena) -> Result<FusionResult, AnswerError> {
        if let Some(refutation) = &mut self.refutation {
            return match refutation.tick() {
                RefutationStatus::Pending => Ok(FusionResult::Pending),
                RefutationStatus::Unavailable => Err(AnswerError::Capacity),
                RefutationStatus::Ready => {
                    let accepted = match self
                        .operation
                        .refutation_equations(&self.left, &self.right)?
                    {
                        [Some(first), Some(second)] => {
                            refutation.check(arena.nodes(), &[first, second])
                        }
                        [Some(first), None] => refutation.check(arena.nodes(), &[first]),
                        _ => return Err(AnswerError::Malformed),
                    };
                    if accepted {
                        Ok(FusionResult::Ready(None))
                    } else {
                        Err(AnswerError::Malformed)
                    }
                }
            };
        }
        let job = match self.job.take() {
            Some(job) => job,
            None => SpanFusion::new(self.operation, self.left.clone(), self.right.clone())?,
        };
        match job.step(arena)? {
            FusionStep::Pending(next) => {
                self.job = Some(next);
                Ok(FusionResult::Pending)
            }
            FusionStep::Ready(solved) => {
                if !solved.check(arena.nodes(), self.operation, &self.left, &self.right) {
                    return Err(AnswerError::Malformed);
                }
                Ok(FusionResult::Ready(Some(Arc::new(solved.row))))
            }
            FusionStep::Refuted(proof) => {
                self.refutation = Some(RecordedRefutation::new(proof));
                Ok(FusionResult::Pending)
            }
        }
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
    expressions: Vec<Expression>,
    definitions: HashMap<String, usize>,
    root: usize,
    depth: usize,
    frames: Vec<Frame>,
    values: Vec<Products>,
    emissions: Option<Emissions>,
    closed: bool,
}

impl Reference {
    pub(crate) fn new(program: &SourceProgram, query: &Expr) -> Self {
        let mut expressions = Vec::new();
        let mut definitions = HashMap::new();
        for (name, body) in &program.defs {
            let root = lower_expression(&mut expressions, body);
            definitions.entry(name.clone()).or_insert(root);
        }
        let root = lower_expression(&mut expressions, query);
        Self {
            expressions,
            definitions,
            root,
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
        match &self.expressions[visit.expression] {
            Expression::Zero => self.finish(Vec::new()),
            Expression::Span(leaf) => {
                if let Some(row) = &leaf.cached[usize::from(visit.converse)] {
                    self.finish(vec![Product::Closed(row.clone())])
                } else {
                    *self.frames.last_mut().expect("span visit") = Frame::Leaf(ReadLeaf {
                        expression: visit.expression,
                        converse: visit.converse,
                        handles: Vec::new(),
                    });
                    Ok(())
                }
            }
            Expression::Call(name) => {
                if visit.depth == 0 {
                    return self.finish(vec![Product::call()]);
                }
                let Some(&body) = self.definitions.get(name) else {
                    return self.finish(Vec::new());
                };
                *self.frames.last_mut().expect("call visit") = Frame::Visit(Visit {
                    expression: body,
                    depth: visit.depth - 1,
                    ..visit
                });
                Ok(())
            }
            &Expression::Converse(child) => {
                *self.frames.last_mut().expect("converse visit") = Frame::Visit(Visit {
                    expression: child,
                    converse: !visit.converse,
                    ..visit
                });
                Ok(())
            }
            &Expression::Binary(operation, left, right) => {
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
        }
    }

    fn read_leaf(&mut self, arena: &mut Arena) -> Result<(), AnswerError> {
        let Some(Frame::Leaf(read)) = self.frames.last_mut() else {
            unreachable!("leaf frame");
        };
        let Expression::Span(leaf) = &mut self.expressions[read.expression] else {
            unreachable!("span template");
        };
        if let Some(node) = leaf.terms.get(read.handles.len()) {
            read.handles
                .try_reserve(1)
                .map_err(|_| AnswerError::Capacity)?;
            let node = match node {
                TemplateNode::Var(slot) => Node::Var(*slot),
                TemplateNode::Sym(name) => Node::Sym(arena.intern_symbol(name)),
                &TemplateNode::App(left, right) => {
                    Node::App(read.handles[left], read.handles[right])
                }
            };
            read.handles.push(arena.intern(node));
            return Ok(());
        }
        let mut guards = Vec::new();
        guards
            .try_reserve_exact(leaf.guards.len())
            .map_err(|_| AnswerError::Capacity)?;
        guards.extend(leaf.guards.iter().map(|&guard| read.handles[guard]));
        let [left, right] = leaf.endpoints.map(|end| read.handles[end]);
        let (left, right) = if read.converse {
            (right, left)
        } else {
            (left, right)
        };
        let row = Arc::new(Answer {
            width: leaf.width,
            visible_width: leaf.visible_width,
            columns: vec![(0, left), (1, right)],
            constraints: guards,
        });
        leaf.cached[usize::from(read.converse)] = Some(row.clone());
        // If publishing the normalized leaf needs a retry, use the cached row.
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
                expression: self.root,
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
        let mut lane = Reference::new(program, query);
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
