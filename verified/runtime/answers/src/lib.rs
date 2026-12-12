//! Projected symbolic answers over one engine-owned term arena.

mod assemble;
mod columns;
mod fusion;
mod fusion_generality;
mod readback;
mod slots;
mod solve;

use rwlog_graph::{Arena, GroundKey};
use rwlog_term::{
    checks_interned, hop as term_hop, locals, read, take_solved_bindings, Bindings, Equation, Hop,
    Node, Status, TermId, Unification, View,
};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet};
use std::sync::Arc;

pub use fusion::{FusionAnswer, FusionStep, SpanFusion, SpanOperation};
pub use solve::{service_job, JobProgress, KernelHost, KernelStep};
use solve::{DraftSolver, MatchProgress, SolvePhase, SolveStep};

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AnswerError {
    Malformed,
    Capacity,
}

struct CheckedReserve;

impl assemble::Reserve for CheckedReserve {
    fn reserve<T>(items: &mut Vec<T>) -> bool {
        items.try_reserve(1).is_ok()
    }
}

fn append_checked<T>(out: &mut Vec<T>, item: T) -> Result<(), AnswerError> {
    assemble::push::<T, CheckedReserve>(out, item)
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

impl assemble::ConstraintIndex for HashSet<TermId> {
    fn insert_constraint(&mut self, term: TermId) -> Result<bool, AnswerError> {
        mark(self, term)
    }
}

fn at(term: TermId, offset: usize) -> View {
    View { term, offset }
}

enum Scope {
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

impl readback::AlphaIndex for HashMap<usize, usize> {
    fn name(&self, source: usize) -> Option<usize> {
        self.get(&source).copied()
    }

    fn allocated(&self) -> usize {
        self.len()
    }

    fn record(&mut self, source: usize, local: usize) -> Result<(), AnswerError> {
        insert(self, source, local)
    }
}

fn reify_variable(
    variables: &mut HashMap<usize, usize>,
    variable: usize,
    arena: &mut Arena,
) -> Result<TermId, AnswerError> {
    let local = readback::local_slot(variables, variable)?;
    intern_checked(arena, Node::Var(local))
}

struct ArenaReadStore {
    scope: Scope,
    nodes: HashMap<View, TermId>,
    variables: HashMap<usize, usize>,
    arena: Arena,
}

impl ArenaReadStore {
    fn remember_resolved(
        &mut self,
        original: View,
        resolved: View,
        term: TermId,
    ) -> Result<(), AnswerError> {
        if original.term != resolved.term || original.offset != resolved.offset {
            insert(&mut self.nodes, resolved, term)?;
        }
        insert(&mut self.nodes, original, term)
    }
}

impl readback::ReadStore<View> for ArenaReadStore {
    fn lookup(&self, key: View) -> Option<usize> {
        self.nodes.get(&key).copied()
    }

    fn inspect(&self, key: View) -> Result<readback::Root<View>, AnswerError> {
        Ok(readback::root_from_hop(self.scope.hop(&self.arena, key)?))
    }

    fn remember(&mut self, key: View, value: usize) -> Result<(), AnswerError> {
        insert(&mut self.nodes, key, value)
    }

    fn variable(&mut self, original: View, cursor: View, slot: usize) -> Result<(), AnswerError> {
        let local = reify_variable(&mut self.variables, slot, &mut self.arena)?;
        self.remember_resolved(original, cursor, local)
    }

    fn symbol(&mut self, original: View, cursor: View) -> Result<(), AnswerError> {
        self.remember_resolved(original, cursor, cursor.term)
    }

    fn application(
        &mut self,
        original: View,
        cursor: View,
        left: usize,
        right: usize,
    ) -> Result<(), AnswerError> {
        let term = intern_checked(&mut self.arena, Node::App(left, right))?;
        self.remember_resolved(original, cursor, term)
    }

    fn push(
        stack: &mut Vec<readback::Frame<View>>,
        frame: readback::Frame<View>,
    ) -> Result<(), AnswerError> {
        append_checked(stack, frame)
    }
}

/// Read back the shared resolved DAG. The continuation stores both the
/// pending child visits and the current hop through a variable binding.
struct Reifier {
    store: ArenaReadStore,
    pending: Vec<readback::Frame<View>>,
}

impl Reifier {
    fn new(scope: Scope) -> Self {
        Self {
            store: ArenaReadStore {
                scope,
                nodes: HashMap::new(),
                variables: HashMap::new(),
                arena: Arena::new(),
            },
            pending: Vec::new(),
        }
    }

    fn step(&mut self, root: View) -> Result<Option<TermId>, AnswerError> {
        readback::service(&mut self.pending, &mut self.store, root)
    }
}

#[derive(Default)]
struct Terms {
    fusion: Option<fusion::Premises>,
    fusion_solution: Option<rwlog_term::evidence::Solution>,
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
            Phase::Solve(SolvePhase::Read(Readback::new(
                Scope::Unbound(self.width),
                self.terms,
            )))
        } else {
            Phase::Solve(SolvePhase::Allocate((self, Vec::new())))
        }
    }
}

struct SolvedRow {
    row: Answer,
    fusion: Option<fusion::Receipt>,
}

struct Readback {
    witness: Option<Box<fusion::WitnessJob>>,
    terms: Terms,
    cursor: readback::RowCursor,
    output: OutputRow,
}

struct OutputRow {
    seen: HashSet<TermId>,
    reifier: Reifier,
    row: Answer,
}

impl readback::RowSink<View, Answer> for OutputRow {
    fn reify(&mut self, root: View) -> Result<Option<TermId>, AnswerError> {
        self.reifier.step(root)
    }

    fn column(&mut self, slot: usize, value: TermId) -> Result<(), AnswerError> {
        assemble::write_column::<CheckedReserve>(
            &mut self.row,
            slot,
            value,
            self.reifier.store.variables.len(),
        )
    }

    fn constraint(&mut self, value: TermId) -> Result<(), AnswerError> {
        assemble::write_constraint::<CheckedReserve, _>(&mut self.row, &mut self.seen, value)
    }

    fn finish(&mut self) -> Answer {
        assemble::finish_row(&mut self.row, self.reifier.store.variables.len())
    }
}

impl Readback {
    fn new(scope: Scope, terms: Terms) -> Self {
        Self {
            witness: None,
            terms,
            cursor: readback::RowCursor::default(),
            output: OutputRow {
                seen: HashSet::new(),
                reifier: Reifier::new(scope),
                row: Answer::unit(),
            },
        }
    }

    fn step(&mut self, arena: &mut Arena) -> Result<Option<SolvedRow>, AnswerError> {
        if let Some(witness) = &mut self.witness {
            let done = witness.step(arena, &mut self.output.reifier)?;
            return Ok(done.map(|(row, fusion)| SolvedRow {
                row,
                fusion: Some(fusion),
            }));
        }
        // Keep the arena owned by the row sink during the call and restore it
        // before returning either progress or an error.
        std::mem::swap(arena, &mut self.output.reifier.store.arena);
        let outcome = readback::service_row(
            &mut self.output,
            &self.terms.columns,
            &self.terms.constraints,
            &mut self.cursor,
        );
        std::mem::swap(arena, &mut self.output.reifier.store.arena);
        let Some(row) = outcome? else {
            return Ok(None);
        };
        if let Some(premises) = self.terms.fusion.take() {
            let solution = self
                .terms
                .fusion_solution
                .take()
                .ok_or(AnswerError::Malformed)?;
            self.witness = Some(Box::new(fusion::WitnessJob::new(row, premises, solution)));
            Ok(None)
        } else {
            Ok(Some(SolvedRow { row, fusion: None }))
        }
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
}

#[derive(Default)]
struct TemplateSlots {
    seen: HashSet<TermId>,
    ordered: BinaryHeap<Reverse<(usize, TermId)>>,
}

impl assemble::OrderedLocals for TemplateSlots {
    fn next_local(&mut self) -> Option<(usize, usize)> {
        self.ordered.pop().map(|Reverse(local)| local)
    }
}

impl locals::LocalCollector for TemplateSlots {
    fn visit(&mut self, id: TermId) -> Option<bool> {
        mark(&mut self.seen, id).ok()
    }

    fn variable(&mut self, slot: usize, id: TermId) -> bool {
        if self.ordered.try_reserve(1).is_err() {
            return false;
        }
        self.ordered.push(Reverse((slot, id)));
        true
    }

    fn pop(frontier: &mut Vec<TermId>) -> Option<TermId> {
        frontier.pop()
    }

    fn reserve_children(frontier: &mut Vec<TermId>) -> bool {
        frontier.try_reserve(2).is_ok()
    }
}

struct Template {
    primitive: Primitive,
    stage: TemplateStage,
    pending: Vec<TermId>,
    slots: TemplateSlots,
    draft: Draft,
}

impl Template {
    fn new(primitive: Primitive, pending: Vec<TermId>) -> Self {
        Self {
            primitive,
            stage: TemplateStage::Scan,
            pending,
            slots: TemplateSlots::default(),
            draft: Draft::default(),
        }
    }

    fn step(mut self, arena: &Arena) -> Result<Phase, AnswerError> {
        match self.stage {
            TemplateStage::Scan => {
                match locals::step(arena.nodes(), &mut self.pending, &mut self.slots) {
                    locals::LocalScan::Pending => {}
                    locals::LocalScan::Done => self.stage = TemplateStage::Columns,
                    locals::LocalScan::Invalid => return Err(AnswerError::Malformed),
                    locals::LocalScan::Capacity => return Err(AnswerError::Capacity),
                }
            }
            TemplateStage::Columns => {
                if assemble::emit_local::<CheckedReserve, _>(&mut self.draft, &mut self.slots)? {
                    match self.primitive {
                        Primitive::Domain(term) => {
                            assemble::domain::<CheckedReserve>(
                                &mut self.draft,
                                term,
                                arena.scope_width(term),
                            )?;
                            return Ok(self.draft.next());
                        }
                        Primitive::Equation(left, right) => {
                            // Lowering has already assigned local slots. Match the
                            // original DAG directly in its recorded scope.
                            assemble::equation::<CheckedReserve>(
                                &mut self.draft,
                                left,
                                right,
                                arena.scope_width(left),
                                arena.scope_width(right),
                            )?;
                            return Ok(self.draft.next());
                        }
                    }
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
    Map(assemble::PortMap),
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

    fn step(mut self) -> Result<Phase, AnswerError> {
        match self.operation {
            Selection::Join {
                right,
                column,
                constraint,
            } => {
                let mut position = columns::JoinPosition {
                    left_column: self.column,
                    right_column: column,
                    left_constraint: self.constraint,
                    right_constraint: constraint,
                };
                if assemble::join::<CheckedReserve>(
                    &self.row,
                    &right,
                    &mut position,
                    &mut self.draft,
                )? {
                    return Ok(self.draft.next());
                }
                self.column = position.left_column;
                self.constraint = position.left_constraint;
                self.operation = Selection::Join {
                    right,
                    column: position.right_column,
                    constraint: position.right_constraint,
                };
                return Ok(Phase::Select(self));
            }
            Selection::Map(route) => {
                let mut position = assemble::MapPosition {
                    column: self.column,
                    constraint: self.constraint,
                };
                if assemble::map::<CheckedReserve>(
                    &self.row,
                    route,
                    &mut position,
                    &mut self.draft,
                )? {
                    return Ok(self.draft.next());
                }
                self.column = position.column;
                self.constraint = position.constraint;
                Ok(Phase::Select(self))
            }
        }
    }
}

type Registers = (Draft, Bindings);
type Matching = (Terms, Unification);

impl DraftSolver<Registers, Matching, Readback, SolvedRow> for Arena {
    fn allocate(&mut self, (draft, bindings): &mut Registers) -> Result<bool, AnswerError> {
        slots::prepare::<View, slots::CheckedSlots>(bindings, draft.width)
    }

    fn begin_match(&mut self, (draft, bindings): Registers) -> Matching {
        let matching = match draft.terms.fusion.as_ref() {
            Some(premises) => {
                Unification::new_reference(bindings, draft.equations, premises.left_width())
            }
            None => Unification::new(bindings, draft.equations),
        };
        (draft.terms, matching)
    }

    fn match_step(
        &mut self,
        (terms, matching): &mut Matching,
        mut credits: usize,
    ) -> Result<MatchProgress, AnswerError> {
        match matching.resume(self.nodes(), &mut credits) {
            Status::Solved => Ok(MatchProgress::Solved),
            Status::NoSolution if terms.fusion.is_some() => matching
                .take_refutation()
                .map(MatchProgress::Refuted)
                .ok_or(AnswerError::Malformed),
            Status::NoSolution => Ok(MatchProgress::Impossible),
            Status::Paused => Ok(MatchProgress::Pending),
            Status::Malformed => Err(AnswerError::Malformed),
        }
    }

    fn begin_read(&mut self, (mut terms, mut matching): Matching) -> Result<Readback, AnswerError> {
        if terms.fusion.is_some() {
            terms.fusion_solution = Some(
                matching
                    .take_solution_evidence()
                    .ok_or(AnswerError::Malformed)?,
            );
        }
        let solved = take_solved_bindings(matching).ok_or(AnswerError::Malformed)?;
        Ok(Readback::new(Scope::Bound(solved), terms))
    }

    fn read_step(&mut self, job: &mut Readback) -> Result<Option<SolvedRow>, AnswerError> {
        job.step(self)
    }
}

enum Phase {
    Template(Template),
    Select(Select),
    Fusion(fusion::Select),
    Solve(SolvePhase<Registers, Matching, Readback>),
}

pub struct AnswerJob {
    phase: Phase,
}

pub type JobStep = JobProgress<AnswerJob, Answer>;

enum JobRun {
    Pending(AnswerJob),
    Ready(Option<SolvedRow>),
    Refuted(rwlog_term::evidence::Refutation),
}

impl AnswerJob {
    pub fn start_equation(left: TermId, right: TermId) -> Self {
        let mut pending = Vec::new();
        pending.push(right);
        pending.push(left);
        Self {
            phase: Phase::Template(Template::new(Primitive::Equation(left, right), pending)),
        }
    }

    pub fn start_domain(term: TermId) -> Self {
        let mut pending = Vec::new();
        pending.push(term);
        Self {
            phase: Phase::Template(Template::new(Primitive::Domain(term), pending)),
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
            phase: Phase::Select(Select::new(
                row,
                Selection::Map(assemble::PortMap::Hide(count)),
            )),
        }
    }

    pub fn start_transport(row: Arc<Answer>, left: usize, right: usize) -> Self {
        Self {
            phase: Phase::Select(Select::new(
                row,
                Selection::Map(assemble::PortMap::Transport(left, right)),
            )),
        }
    }

    /// Advance one edge/column/bookkeeping item, one unification transition
    /// or one canonical readback item. Pausing retains the exact local work.
    pub fn step(self, arena: &mut Arena) -> Result<JobStep, AnswerError> {
        Ok(match self.run_step(arena)? {
            JobRun::Pending(job) => JobProgress::Pending(job),
            JobRun::Ready(row) => JobProgress::Ready(row.map(|solved| solved.row)),
            JobRun::Refuted(_) => return Err(AnswerError::Malformed),
        })
    }

    fn run_step(self, arena: &mut Arena) -> Result<JobRun, AnswerError> {
        let phase = match self.phase {
            Phase::Template(template) => template.step(arena)?,
            Phase::Select(select) => select.step()?,
            Phase::Fusion(select) => select.step()?,
            Phase::Solve(working) => match solve::step(arena, working)? {
                SolveStep::Pending(next) => Phase::Solve(next),
                SolveStep::Ready(answer) => return Ok(JobRun::Ready(answer)),
                SolveStep::Refuted(proof) => return Ok(JobRun::Refuted(proof)),
            },
        };
        Ok(JobRun::Pending(Self { phase }))
    }
}

impl Answer {
    pub fn column_index(&self, slot: usize) -> Option<usize> {
        self.columns
            .binary_search_by_key(&slot, |&(slot, _)| slot)
            .ok()
    }

    pub fn satisfies_ground_key(&self, key: GroundKey) -> bool {
        let (first, second) = key.cells();
        columns::covers_ground(
            &self.columns,
            (first, first.and_then(|(slot, _)| self.column_index(slot))),
            (second, second.and_then(|(slot, _)| self.column_index(slot))),
        )
    }

    pub fn ground_restriction(key: GroundKey) -> Result<Self, AnswerError> {
        let (first, second) = key.cells();
        assemble::restriction::<CheckedReserve>(first, second)
    }

    /// Install the retained guards after existential projection. The caller
    /// supplies guards confined to the visible scope.
    pub fn project_visible(mut self, retained: Vec<TermId>) -> Self {
        self.width = self.visible_width;
        self.constraints = retained;
        self
    }

    fn unit() -> Self {
        Self {
            width: 0,
            visible_width: 0,
            columns: Vec::new(),
            constraints: Vec::new(),
        }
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
    fn an_equation_binds_in_its_compiled_scope_without_copying_its_template() {
        let mut arena = Arena::new();
        let variable = arena.intern(Node::Var(19));
        let f = atom(&mut arena, "f");
        let a = atom(&mut arena, "a");
        let left = app(&mut arena, f, variable);
        let right = app(&mut arena, f, a);
        let descriptors = arena.nodes().len();
        let answer = finished(AnswerJob::start_equation(left, right), &mut arena).unwrap();
        assert_eq!(arena.nodes().len(), descriptors);
        assert_eq!(answer.width, 0);
        assert_eq!(answer.columns, vec![(19, a)]);
    }

    #[test]
    fn independent_columns_do_not_share_scopes() {
        let mut arena = Arena::new();
        let x = arena.intern(Node::Var(0));
        let y = arena.intern(Node::Var(4));
        let left = finished(AnswerJob::start_equation(x, x), &mut arena).unwrap();
        let sort = atom(&mut arena, "s");
        let condition = app(&mut arena, sort, y);
        let right = finished(AnswerJob::start_domain(condition), &mut arena).unwrap();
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
        let alias = finished(AnswerJob::start_equation(x, y), &mut arena).unwrap();
        let f = atom(&mut arena, "f");
        let fy = app(&mut arena, f, y);
        let wrapped = finished(AnswerJob::start_equation(x, fy), &mut arena).unwrap();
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
        let alias = finished(AnswerJob::start_equation(x, y), &mut arena).unwrap();
        let head = atom(&mut arena, "f");
        let argument = atom(&mut arena, "a");
        let value = app(&mut arena, head, argument);
        let bound = finished(AnswerJob::start_equation(x, value), &mut arena).unwrap();
        let mut job = AnswerJob::start_join(Arc::new(alias), Arc::new(bound));
        let mut matching_visits = 0;

        for turn in 0..1000 {
            matching_visits +=
                usize::from(matches!(&job.phase, Phase::Solve(SolvePhase::Match(_))));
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
        let left = finished(AnswerJob::start_equation(x, y), &mut arena).unwrap();
        let right = finished(AnswerJob::start_domain(condition), &mut arena).unwrap();
        let row = finished(
            AnswerJob::start_join(Arc::new(left), Arc::new(right)),
            &mut arena,
        )
        .unwrap();
        let shifted = finished(AnswerJob::start_hide_prefix(Arc::new(row), 1), &mut arena).unwrap();
        assert_eq!(shifted.columns, vec![(0, x)]);
        assert_eq!(shifted.constraints, vec![condition]);
        let closed = finished(
            AnswerJob::start_hide_prefix(Arc::new(shifted), 1),
            &mut arena,
        )
        .unwrap();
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
        let left = finished(AnswerJob::start_equation(x, a), &mut arena).unwrap();
        let right = finished(AnswerJob::start_equation(y, b), &mut arena).unwrap();
        let right = Arc::new(right);
        let row = Arc::new(
            finished(
                AnswerJob::start_join(Arc::new(left), Arc::clone(&right)),
                &mut arena,
            )
            .unwrap(),
        );
        assert_eq!(
            finished(
                AnswerJob::start_transport(Arc::clone(&row), 7, 2),
                &mut arena
            )
            .unwrap()
            .columns,
            vec![(2, b), (7, a)]
        );
        assert!(finished(AnswerJob::start_transport(row, 7, 7), &mut arena).is_none());
        assert_eq!(
            finished(AnswerJob::start_transport(right, 7, 7), &mut arena)
                .unwrap()
                .columns,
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
        let answer = finished(AnswerJob::start_domain(condition), &mut arena).unwrap();
        let binding = finished(AnswerJob::start_equation(variable, value), &mut arena).unwrap();
        let expected = app(&mut arena, constructor, expected);
        let mut job = AnswerJob::start_join(Arc::new(answer), Arc::new(binding));
        let mut read_visits = 0;

        for _ in 0..300 {
            read_visits += usize::from(matches!(&job.phase, Phase::Solve(SolvePhase::Read(_))));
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
