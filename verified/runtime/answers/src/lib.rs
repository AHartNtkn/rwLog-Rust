//! Projected symbolic answers over one engine-owned term arena.

mod columns;
mod readback;

use rwlog_graph::Arena;
use rwlog_term::{
    checks_interned, hop as term_hop, read, take_solved_bindings, Bindings, Equation, Head, Hop,
    Node, Status, TermId, Unification, View,
};
use std::cmp::{Ordering, Reverse};
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::sync::Arc;

/// Columns are ordered by external coordinate. Local variables are dense,
/// and one local substitution realizes all columns and residual constraints.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Answer {
    pub width: usize,
    /// Local variables used by the columns occupy this initial slot range.
    pub visible_width: usize,
    pub columns: Vec<(usize, TermId)>,
    pub constraints: Vec<TermId>,
}

pub type AnswerFamily = Vec<Arc<Answer>>;
pub type Outcome = Result<Option<Answer>, AnswerError>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnswerError {
    Malformed,
    WorkLimit,
    Capacity,
}

fn push<T>(out: &mut Vec<T>, item: T) -> Result<(), AnswerError> {
    out.try_reserve(1).map_err(|_| AnswerError::Capacity)?;
    out.push(item);
    Ok(())
}

fn insert<K: Eq + std::hash::Hash, V>(
    into: &mut HashMap<K, V>,
    key: K,
    value: V,
) -> Result<(), AnswerError> {
    into.try_reserve(1).map_err(|_| AnswerError::Capacity)?;
    into.insert(key, value);
    Ok(())
}

fn mark<T: Eq + std::hash::Hash>(set: &mut HashSet<T>, item: T) -> Result<bool, AnswerError> {
    set.try_reserve(1).map_err(|_| AnswerError::Capacity)?;
    Ok(set.insert(item))
}

fn at(term: TermId, offset: usize) -> View {
    View { term, offset }
}

fn arena_node(arena: &Arena, term: TermId) -> Result<Node, AnswerError> {
    match arena.nodes().get(term).copied() {
        Some(Node::App(left, right)) if left >= term || right >= term => {
            Err(AnswerError::Malformed)
        }
        Some(node) => Ok(node),
        None => Err(AnswerError::Malformed),
    }
}

enum Scope {
    Template,
    Unbound(usize),
    Bound(Bindings),
}

impl Scope {
    fn hop(&self, arena: &Arena, view: View) -> Result<Hop, AnswerError> {
        match self {
            Self::Bound(bindings) => {
                term_hop(arena.nodes(), bindings, view).map_err(|_| AnswerError::Malformed)
            }
            Self::Unbound(width) => read(arena.nodes(), view, *width)
                .map(Hop::Ready)
                .map_err(|_| AnswerError::Malformed),
            Self::Template => {
                if view.offset != 0 {
                    return Err(AnswerError::Malformed);
                }
                Ok(Hop::Ready(match arena_node(arena, view.term)? {
                    Node::Var(slot) => Head::Var(slot),
                    Node::Sym(symbol) => Head::Sym(symbol),
                    Node::App(left, right) => Head::App(at(left, 0), at(right, 0)),
                }))
            }
        }
    }
}

fn intern_checked(arena: &mut Arena, requested: Node) -> Result<TermId, AnswerError> {
    let id = arena.intern(requested);
    if checks_interned(arena.nodes(), id, requested) {
        Ok(id)
    } else {
        Err(AnswerError::Malformed)
    }
}

fn reify_variable(
    variables: &mut HashMap<usize, usize>,
    variable: usize,
    arena: &mut Arena,
) -> Result<TermId, AnswerError> {
    let previous = variables.get(&variable).copied();
    let local = match readback::alpha(previous, variables.len()) {
        readback::Alpha::Retained(slot) => slot,
        readback::Alpha::Fresh(slot) => {
            insert(variables, variable, slot)?;
            slot
        }
        readback::Alpha::Invalid => return Err(AnswerError::Malformed),
    };
    intern_checked(arena, Node::Var(local))
}

struct ArenaReadStore<'a> {
    scope: &'a Scope,
    nodes: &'a mut HashMap<View, TermId>,
    variables: &'a mut HashMap<usize, usize>,
    arena: &'a mut Arena,
}

impl ArenaReadStore<'_> {
    fn save(&mut self, original: View, resolved: View, term: TermId) -> Result<(), AnswerError> {
        if original != resolved {
            insert(self.nodes, resolved, term)?;
        }
        insert(self.nodes, original, term)
    }
}

impl readback::ReadStore<View> for ArenaReadStore<'_> {
    fn lookup(&self, key: View) -> Option<usize> {
        self.nodes.get(&key).copied()
    }

    fn inspect(&self, key: View) -> Result<readback::Root<View>, AnswerError> {
        Ok(match self.scope.hop(self.arena, key)? {
            Hop::Link(next) => readback::Root::Link(next),
            Hop::Ready(Head::Var(slot)) => readback::Root::Variable(slot),
            Hop::Ready(Head::Sym(_)) => readback::Root::Symbol,
            Hop::Ready(Head::App(left, right)) => readback::Root::Application(left, right),
        })
    }

    fn remember(&mut self, key: View, value: usize) -> Result<(), AnswerError> {
        insert(self.nodes, key, value)
    }

    fn variable(&mut self, original: View, cursor: View, slot: usize) -> Result<(), AnswerError> {
        let local = reify_variable(self.variables, slot, self.arena)?;
        self.save(original, cursor, local)
    }

    fn symbol(&mut self, original: View, cursor: View) -> Result<(), AnswerError> {
        self.save(original, cursor, cursor.term)
    }

    fn application(
        &mut self,
        original: View,
        cursor: View,
        left: usize,
        right: usize,
    ) -> Result<(), AnswerError> {
        let term = intern_checked(self.arena, Node::App(left, right))?;
        self.save(original, cursor, term)
    }

    fn push(
        stack: &mut Vec<readback::Frame<View>>,
        frame: readback::Frame<View>,
    ) -> Result<(), AnswerError> {
        push(stack, frame)
    }
}

/// Read back the shared resolved DAG. The continuation stores both the
/// pending child visits and the current hop through a variable binding.
struct Reifier {
    scope: Scope,
    nodes: HashMap<View, TermId>,
    variables: HashMap<usize, usize>,
    pending: Vec<readback::Frame<View>>,
}

impl Reifier {
    fn new(scope: Scope) -> Self {
        Self {
            scope,
            nodes: HashMap::new(),
            variables: HashMap::new(),
            pending: Vec::new(),
        }
    }

    fn variable(&mut self, variable: usize, arena: &mut Arena) -> Result<TermId, AnswerError> {
        reify_variable(&mut self.variables, variable, arena)
    }

    fn step(&mut self, root: View, arena: &mut Arena) -> Result<Option<TermId>, AnswerError> {
        let mut store = ArenaReadStore {
            scope: &self.scope,
            nodes: &mut self.nodes,
            variables: &mut self.variables,
            arena,
        };
        readback::service(&mut self.pending, &mut store, root)
    }
}

#[derive(Default)]
struct Terms {
    columns: Vec<(usize, View)>,
    constraints: Vec<View>,
}

#[derive(Default)]
struct Draft {
    width: usize,
    terms: Terms,
    equations: Vec<Equation>,
}

impl Draft {
    fn next(self) -> Phase {
        if self.equations.is_empty() {
            Phase::Read(Readback::new(Scope::Unbound(self.width), self.terms))
        } else {
            Phase::Slots(self, Vec::new())
        }
    }
}

#[derive(Clone, Copy)]
enum ReadItem {
    Column(usize, View),
    Constraint(View),
}

struct Readback {
    columns: std::vec::IntoIter<(usize, View)>,
    constraints: std::vec::IntoIter<View>,
    selected: Option<ReadItem>,
    seen: HashSet<TermId>,
    reifier: Reifier,
    row: Answer,
}

impl Readback {
    fn new(scope: Scope, terms: Terms) -> Self {
        Self {
            columns: terms.columns.into_iter(),
            constraints: terms.constraints.into_iter(),
            selected: None,
            seen: HashSet::new(),
            reifier: Reifier::new(scope),
            row: Answer::unit(),
        }
    }

    fn choose(&mut self) -> Option<ReadItem> {
        if let Some((slot, term)) = self.columns.next() {
            Some(ReadItem::Column(slot, term))
        } else {
            self.constraints.next().map(ReadItem::Constraint)
        }
    }

    fn step(&mut self, arena: &mut Arena) -> Result<Option<Answer>, AnswerError> {
        let item = match self.selected.or_else(|| self.choose()) {
            Some(item) => item,
            None => {
                let mut row = std::mem::replace(&mut self.row, Answer::unit());
                row.width = self.reifier.variables.len();
                return Ok(Some(row));
            }
        };
        let root = match item {
            ReadItem::Column(_, term) | ReadItem::Constraint(term) => term,
        };
        let Some(term) = self.reifier.step(root, arena)? else {
            self.selected = Some(item);
            return Ok(None);
        };
        match item {
            ReadItem::Column(slot, _) => {
                push(&mut self.row.columns, (slot, term))?;
                self.row.visible_width = self.reifier.variables.len();
            }
            ReadItem::Constraint(_) => {
                if mark(&mut self.seen, term)? {
                    push(&mut self.row.constraints, term)?;
                }
            }
        }
        self.selected = None;
        Ok(None)
    }
}

#[derive(Clone, Copy)]
enum Primitive {
    Equation(TermId, TermId),
    Domain(TermId),
}

enum TemplateStage {
    Scan,
    Columns,
    Left,
    Right(TermId),
}

struct Template {
    primitive: Primitive,
    stage: TemplateStage,
    pending: Vec<TermId>,
    seen: HashSet<TermId>,
    seen_slots: HashSet<usize>,
    slots: BinaryHeap<Reverse<usize>>,
    copy: Reifier,
    draft: Draft,
}

impl Template {
    fn new(primitive: Primitive, pending: Vec<TermId>) -> Self {
        Self {
            primitive,
            stage: TemplateStage::Scan,
            pending,
            seen: HashSet::new(),
            seen_slots: HashSet::new(),
            slots: BinaryHeap::new(),
            copy: Reifier::new(Scope::Template),
            draft: Draft::default(),
        }
    }

    fn scan(&mut self, term: TermId, arena: &Arena) -> Result<(), AnswerError> {
        if !mark(&mut self.seen, term)? {
            return Ok(());
        }
        match arena_node(arena, term)? {
            Node::Var(slot) => {
                if mark(&mut self.seen_slots, slot)? {
                    self.slots
                        .try_reserve(1)
                        .map_err(|_| AnswerError::Capacity)?;
                    self.slots.push(Reverse(slot));
                }
            }
            Node::Sym(_) => {}
            Node::App(left, right) => {
                push(&mut self.pending, right)?;
                push(&mut self.pending, left)?;
            }
        }
        Ok(())
    }

    fn step(mut self, arena: &mut Arena) -> Result<Phase, AnswerError> {
        match self.stage {
            TemplateStage::Scan => {
                if let Some(term) = self.pending.pop() {
                    self.scan(term, arena)?;
                } else {
                    self.stage = TemplateStage::Columns;
                }
            }
            TemplateStage::Columns => {
                if let Some(Reverse(slot)) = self.slots.pop() {
                    let variable = match self.primitive {
                        Primitive::Equation(..) => self.copy.variable(slot, arena)?,
                        Primitive::Domain(_) => arena.intern(Node::Var(slot)),
                    };
                    push(&mut self.draft.terms.columns, (slot, at(variable, 0)))?;
                } else {
                    match self.primitive {
                        Primitive::Domain(term) => {
                            push(&mut self.draft.terms.constraints, at(term, 0))?;
                            return Ok(Phase::Read(Readback::new(
                                Scope::Template,
                                self.draft.terms,
                            )));
                        }
                        Primitive::Equation(..) => self.stage = TemplateStage::Left,
                    }
                }
            }
            TemplateStage::Left => {
                let Primitive::Equation(left, _) = self.primitive else {
                    return Err(AnswerError::Malformed);
                };
                if let Some(term) = self.copy.step(at(left, 0), arena)? {
                    self.stage = TemplateStage::Right(term);
                }
            }
            TemplateStage::Right(left) => {
                let Primitive::Equation(_, right) = self.primitive else {
                    return Err(AnswerError::Malformed);
                };
                if let Some(term) = self.copy.step(at(right, 0), arena)? {
                    self.draft.width = self.copy.variables.len();
                    push(&mut self.draft.equations, (at(left, 0), at(term, 0)))?;
                    return Ok(self.draft.next());
                }
            }
        }
        Ok(Phase::Template(self))
    }
}

enum Selection {
    Join {
        right: Arc<Answer>,
        column: usize,
        constraint: usize,
    },
    Hide(usize),
    Transport(usize, usize),
}

struct Select {
    row: Arc<Answer>,
    operation: Selection,
    column: usize,
    constraint: usize,
    draft: Draft,
}

impl Select {
    fn new(row: Arc<Answer>, operation: Selection) -> Self {
        let width = row.width;
        Self {
            row,
            operation,
            column: 0,
            constraint: 0,
            draft: Draft {
                width,
                ..Draft::default()
            },
        }
    }

    fn join_column(
        row: &Answer,
        left_column: &mut usize,
        right: &Answer,
        column: &mut usize,
        draft: &mut Draft,
    ) -> Result<bool, AnswerError> {
        let left = row.columns.get(*left_column).copied();
        let next = right.columns.get(*column).copied();
        let offset = row.width;
        match columns::merge(left, next) {
            columns::Merge::Left((slot, term)) => {
                push(&mut draft.terms.columns, (slot, at(term, 0)))?;
                *left_column += 1;
            }
            columns::Merge::Right((slot, term)) => {
                push(&mut draft.terms.columns, (slot, at(term, offset)))?;
                *column += 1;
            }
            columns::Merge::Shared((slot, term), other) => {
                push(&mut draft.terms.columns, (slot, at(term, 0)))?;
                push(&mut draft.equations, (at(term, 0), at(other, offset)))?;
                *left_column += 1;
                *column += 1;
            }
            columns::Merge::End => return Ok(false),
        }
        Ok(true)
    }

    fn copy_constraint(
        terms: &[TermId],
        index: &mut usize,
        offset: usize,
        out: &mut Vec<View>,
    ) -> Result<bool, AnswerError> {
        let Some(&term) = terms.get(*index) else {
            return Ok(false);
        };
        push(out, at(term, offset))?;
        *index += 1;
        Ok(true)
    }

    fn step(mut self) -> Result<Phase, AnswerError> {
        match self.operation {
            Selection::Join {
                right,
                mut column,
                mut constraint,
            } => {
                let offset = self.row.width;
                self.draft.width = offset
                    .checked_add(right.width)
                    .ok_or(AnswerError::Capacity)?;
                if Self::join_column(
                    &self.row,
                    &mut self.column,
                    &right,
                    &mut column,
                    &mut self.draft,
                )? || Self::copy_constraint(
                    &self.row.constraints,
                    &mut self.constraint,
                    0,
                    &mut self.draft.terms.constraints,
                )? || Self::copy_constraint(
                    &right.constraints,
                    &mut constraint,
                    offset,
                    &mut self.draft.terms.constraints,
                )? {
                    self.operation = Selection::Join {
                        right,
                        column,
                        constraint,
                    };
                    return Ok(Phase::Select(self));
                }
                return Ok(self.draft.next());
            }
            Selection::Hide(count) => {
                if let Some(&(slot, term)) = self.row.columns.get(self.column) {
                    if let Some(kept) = columns::hide(slot, count) {
                        push(&mut self.draft.terms.columns, (kept, at(term, 0)))?;
                    }
                    self.column += 1;
                    return Ok(Phase::Select(self));
                }
            }
            Selection::Transport(left, right) => {
                if let Some(&(slot, term)) = self.row.columns.get(self.column) {
                    if let Some(destination) = columns::transport(slot, left, right) {
                        let row = &mut self.draft.terms.columns;
                        if let Some(&(previous, view)) = row.last() {
                            match destination.cmp(&previous) {
                                Ordering::Equal => {
                                    push(&mut self.draft.equations, (view, at(term, 0)))?
                                }
                                Ordering::Less => {
                                    if row.len() != 1 {
                                        return Err(AnswerError::Malformed);
                                    }
                                    push(row, (destination, at(term, 0)))?;
                                    row.swap(0, 1);
                                }
                                Ordering::Greater => push(row, (destination, at(term, 0)))?,
                            }
                        } else {
                            push(row, (destination, at(term, 0)))?;
                        }
                    }
                    self.column += 1;
                    return Ok(Phase::Select(self));
                }
            }
        }
        if Self::copy_constraint(
            &self.row.constraints,
            &mut self.constraint,
            0,
            &mut self.draft.terms.constraints,
        )? {
            Ok(Phase::Select(self))
        } else {
            Ok(self.draft.next())
        }
    }
}

enum Phase {
    Template(Template),
    Select(Select),
    Slots(Draft, Bindings),
    Match(Terms, Unification),
    Read(Readback),
}

pub struct AnswerJob {
    phase: Phase,
}

pub enum JobStep {
    Pending(AnswerJob),
    Ready(Option<Answer>),
}

impl AnswerJob {
    pub fn start_equation(left: TermId, right: TermId) -> Self {
        Self {
            phase: Phase::Template(Template::new(
                Primitive::Equation(left, right),
                vec![right, left],
            )),
        }
    }

    pub fn start_domain(term: TermId) -> Self {
        Self {
            phase: Phase::Template(Template::new(Primitive::Domain(term), vec![term])),
        }
    }

    pub fn start_join(left: Arc<Answer>, right: Arc<Answer>) -> Self {
        Self {
            phase: Phase::Select(Select::new(
                left,
                Selection::Join {
                    right,
                    column: 0,
                    constraint: 0,
                },
            )),
        }
    }

    pub fn start_hide_prefix(row: Arc<Answer>, count: usize) -> Self {
        Self {
            phase: Phase::Select(Select::new(row, Selection::Hide(count))),
        }
    }

    pub fn start_transport(row: Arc<Answer>, left: usize, right: usize) -> Self {
        Self {
            phase: Phase::Select(Select::new(row, Selection::Transport(left, right))),
        }
    }

    /// Advance one edge/column/bookkeeping item, one unification transition
    /// or one canonical readback item. Pausing retains the exact local work.
    pub fn step(self, arena: &mut Arena) -> Result<JobStep, AnswerError> {
        let phase = match self.phase {
            Phase::Template(template) => template.step(arena)?,
            Phase::Select(select) => select.step()?,
            Phase::Slots(draft, mut bindings) => {
                if bindings.len() == draft.width {
                    Phase::Match(draft.terms, Unification::new(bindings, draft.equations))
                } else {
                    push(&mut bindings, None)?;
                    Phase::Slots(draft, bindings)
                }
            }
            Phase::Match(terms, mut matching) => match matching.resume(arena.nodes(), &mut 1) {
                Status::Solved => {
                    let solved = take_solved_bindings(matching).ok_or(AnswerError::Malformed)?;
                    Phase::Read(Readback::new(Scope::Bound(solved), terms))
                }
                Status::NoSolution => return Ok(JobStep::Ready(None)),
                Status::Paused => Phase::Match(terms, matching),
                Status::Malformed => return Err(AnswerError::Malformed),
            },
            Phase::Read(mut readback) => {
                if let Some(row) = readback.step(arena)? {
                    return Ok(JobStep::Ready(Some(row)));
                }
                Phase::Read(readback)
            }
        };
        Ok(JobStep::Pending(Self { phase }))
    }

    fn finish(mut self, arena: &mut Arena) -> Outcome {
        loop {
            match self.step(arena)? {
                JobStep::Pending(next) => self = next,
                JobStep::Ready(result) => return Ok(result),
            }
        }
    }
}

impl Answer {
    pub fn unit() -> Self {
        Self {
            width: 0,
            visible_width: 0,
            columns: Vec::new(),
            constraints: Vec::new(),
        }
    }

    pub fn equation(left: TermId, right: TermId, arena: &mut Arena) -> Outcome {
        AnswerJob::start_equation(left, right).finish(arena)
    }

    pub fn domain(term: TermId, arena: &mut Arena) -> Outcome {
        AnswerJob::start_domain(term).finish(arena)
    }

    pub fn join(&self, right: &Self, arena: &mut Arena) -> Outcome {
        AnswerJob::start_join(Arc::new(self.clone()), Arc::new(right.clone())).finish(arena)
    }

    pub fn hide_prefix(&self, count: usize, arena: &mut Arena) -> Outcome {
        AnswerJob::start_hide_prefix(Arc::new(self.clone()), count).finish(arena)
    }

    pub fn transport(&self, left: usize, right: usize, arena: &mut Arena) -> Outcome {
        AnswerJob::start_transport(Arc::new(self.clone()), left, right).finish(arena)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn atom(arena: &mut Arena, name: &str) -> TermId {
        let symbol = arena.intern_symbol(name);
        arena.intern(Node::Sym(symbol))
    }

    fn app(arena: &mut Arena, function: TermId, argument: TermId) -> TermId {
        arena.intern(Node::App(function, argument))
    }

    fn finished(mut job: AnswerJob, arena: &mut Arena) -> Option<Answer> {
        for _ in 0..1000 {
            match job.step(arena).unwrap() {
                JobStep::Pending(next) => job = next,
                JobStep::Ready(answer) => return answer,
            }
        }
        panic!("small suspended answer job should finish");
    }

    #[test]
    fn sparse_public_slots_are_compacted_and_bindings_read_back_as_shared_ids() {
        let mut arena = Arena::new();
        let high = arena.intern(Node::Var(usize::MAX));
        let value = atom(&mut arena, "a");
        let answer = finished(AnswerJob::start_equation(high, value), &mut arena).unwrap();
        assert_eq!(answer.width, 0);
        assert_eq!(answer.columns, vec![(usize::MAX, value)]);
    }

    #[test]
    fn independent_columns_do_not_share_scopes() {
        let mut arena = Arena::new();
        let x = arena.intern(Node::Var(0));
        let y = arena.intern(Node::Var(4));
        let left = Answer::equation(x, x, &mut arena).unwrap().unwrap();
        let sort = atom(&mut arena, "s");
        let condition = app(&mut arena, sort, y);
        let right = Answer::domain(condition, &mut arena).unwrap().unwrap();
        assert_eq!(left.width, 1);
        assert_eq!(right.width, 1);
        assert_eq!(left.columns[0].1, right.columns[0].1);

        let joined = finished(
            AnswerJob::start_join(Arc::new(left), Arc::new(right)),
            &mut arena,
        )
        .unwrap();
        assert_eq!(joined.width, 2);
        assert_eq!(joined.columns[0], (0, x));
        let second = arena.intern(Node::Var(1));
        assert_eq!(joined.columns[1], (4, second));
        assert_eq!(joined.constraints, vec![app(&mut arena, sort, second)]);
    }

    #[test]
    fn joining_shared_columns_detects_a_cycle_after_aliasing() {
        let mut arena = Arena::new();
        let x = arena.intern(Node::Var(0));
        let y = arena.intern(Node::Var(1));
        let alias = Answer::equation(x, y, &mut arena).unwrap().unwrap();
        let f = atom(&mut arena, "f");
        let fy = app(&mut arena, f, y);
        let wrapped = Answer::equation(x, fy, &mut arena).unwrap().unwrap();
        assert!(finished(
            AnswerJob::start_join(Arc::new(alias), Arc::new(wrapped)),
            &mut arena
        )
        .is_none());
    }

    #[test]
    fn matching_and_readback_survive_other_arena_publications() {
        let mut arena = Arena::new();
        let x = arena.intern(Node::Var(0));
        let y = arena.intern(Node::Var(1));
        let alias = Answer::equation(x, y, &mut arena).unwrap().unwrap();
        let head = atom(&mut arena, "f");
        let argument = atom(&mut arena, "a");
        let value = app(&mut arena, head, argument);
        let bound = Answer::equation(x, value, &mut arena).unwrap().unwrap();
        let mut job = AnswerJob::start_join(Arc::new(alias), Arc::new(bound));
        let mut matching_visits = 0;

        for turn in 0..1000 {
            matching_visits += usize::from(matches!(&job.phase, Phase::Match(..)));
            atom(&mut arena, &format!("unrelated-{turn}"));
            match job.step(&mut arena).unwrap() {
                JobStep::Pending(next) => job = next,
                JobStep::Ready(result) => {
                    assert!(matching_visits > 1);
                    let row = result.unwrap();
                    assert_eq!(row.width, 0);
                    assert_eq!(row.columns, vec![(0, value), (1, value)]);
                    return;
                }
            }
        }
        panic!("interleaving unrelated publications should preserve the held join");
    }

    #[test]
    fn hide_retains_existential_constraints_and_compacts_remaining_coordinates() {
        let mut arena = Arena::new();
        let x = arena.intern(Node::Var(0));
        let y = arena.intern(Node::Var(1));
        let s = atom(&mut arena, "s");
        let condition = app(&mut arena, s, x);
        let left = Answer::equation(x, y, &mut arena).unwrap().unwrap();
        let right = Answer::domain(condition, &mut arena).unwrap().unwrap();
        let row = left.join(&right, &mut arena).unwrap().unwrap();
        let shifted = row.hide_prefix(1, &mut arena).unwrap().unwrap();
        assert_eq!(shifted.columns, vec![(0, x)]);
        assert_eq!(shifted.constraints, vec![condition]);
        let closed = shifted.hide_prefix(1, &mut arena).unwrap().unwrap();
        assert!(closed.columns.is_empty());
        assert_eq!(closed.constraints, vec![condition]);
        assert_eq!(closed.width, 1);
    }

    #[test]
    fn call_transport_checks_diagonals_and_does_not_invent_free_columns() {
        let mut arena = Arena::new();
        let x = arena.intern(Node::Var(0));
        let y = arena.intern(Node::Var(1));
        let a = atom(&mut arena, "a");
        let b = atom(&mut arena, "b");
        let left = Answer::equation(x, a, &mut arena).unwrap().unwrap();
        let right = Answer::equation(y, b, &mut arena).unwrap().unwrap();
        let row = left.join(&right, &mut arena).unwrap().unwrap();
        assert_eq!(
            row.transport(7, 2, &mut arena).unwrap().unwrap().columns,
            vec![(2, b), (7, a)]
        );
        assert!(row.transport(7, 7, &mut arena).unwrap().is_none());
        assert_eq!(
            right.transport(7, 7, &mut arena).unwrap().unwrap().columns,
            vec![(7, b)]
        );
    }

    #[test]
    fn joined_readback_reuses_a_bound_shared_dag_across_tickets() {
        let mut arena = Arena::new();
        let variable = arena.intern(Node::Var(0));
        let value = atom(&mut arena, "value");
        let constructor = atom(&mut arena, "constraint");
        let mut expression = variable;
        let mut expected = value;
        for _ in 0..30 {
            expression = app(&mut arena, expression, expression);
            expected = app(&mut arena, expected, expected);
        }
        let condition = app(&mut arena, constructor, expression);
        let answer = Answer::domain(condition, &mut arena).unwrap().unwrap();
        let binding = Answer::equation(variable, value, &mut arena)
            .unwrap()
            .unwrap();
        let expected = app(&mut arena, constructor, expected);
        let mut job = AnswerJob::start_join(Arc::new(answer), Arc::new(binding));
        let mut read_visits = 0;

        for _ in 0..300 {
            read_visits += usize::from(matches!(&job.phase, Phase::Read(_)));
            match job.step(&mut arena).unwrap() {
                JobStep::Pending(next) => job = next,
                JobStep::Ready(row) => {
                    assert!(read_visits > 30);
                    let row = row.unwrap();
                    assert_eq!(row.width, 0);
                    assert_eq!(row.columns, vec![(0, value)]);
                    assert_eq!(row.constraints, vec![expected]);
                    assert!(arena.nodes().len() < 75);
                    return;
                }
            }
        }
        panic!("a scoped readback should stay proportional to its shared input");
    }

    #[test]
    fn readback_shares_deep_templates_across_suspended_visits() {
        let mut arena = Arena::new();
        let mut term = arena.intern(Node::Var(7));
        for _ in 0..40 {
            term = app(&mut arena, term, term);
        }
        let c = atom(&mut arena, "constraint");
        let term = app(&mut arena, c, term);
        let mut job = AnswerJob::start_domain(term);
        for _ in 0..400 {
            match job.step(&mut arena).unwrap() {
                JobStep::Pending(next) => job = next,
                JobStep::Ready(row) => {
                    let result = row.unwrap();
                    assert_eq!(result.width, 1);
                    assert_eq!(result.columns[0].0, 7);
                    assert!(arena.nodes().len() < 90);
                    return;
                }
            }
        }
        panic!("one shared DAG path should be read in linear work");
    }
}
