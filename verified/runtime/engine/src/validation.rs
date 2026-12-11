//! Validate the trusted source syntax and check the declared sort interpretation.

use std::collections::{BTreeSet, HashMap, HashSet};

use rwlog_graph::{Arena, Expr, SourceProgram, SourceTerm};
use rwlog_sorts::{
    guard::{self, GuardHeadObservation as Head, GuardRouteDecision as Route},
    sort_automata::{CheckError, Shape},
    sort_decision::{Case, Declaration, DefaultCase},
    sort_mutual_automata::{Candidate, DeclarationColumn},
    sort_regular_automata::{self, DefaultColumn},
    sort_wellformed,
    tree_automata::{self, SymbolRow, TableError},
    tree_cardinality::{self, Production},
    tree_cardinality_synth,
};
use rwlog_term::{Node, TermId};

/// Resource limits for deciding source sort admissibility.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValidationBudget {
    /// Number of distinct reachable states retained across the declared sorts.
    pub max_sort_states: usize,
    /// Structural work allowance for certificate generation and checking.
    pub max_sort_work: usize,
}

impl Default for ValidationBudget {
    fn default() -> Self {
        Self {
            max_sort_states: 512,
            max_sort_work: 100_000_000,
        }
    }
}

/// Validation errors are distinct from an empty or incomplete query result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ValidationError {
    DuplicateDefinition(String),
    UndefinedCall(String),
    NonFirstOrderSpan,
    IllFormedSorts,
    SortBudgetExceeded,
    SortCertificateRejected,
}

fn first_order(term: &SourceTerm) -> bool {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if let SourceTerm::App(left, right) = term {
            if matches!(left.as_ref(), SourceTerm::Var(_)) {
                return false;
            }
            pending.push(right);
            pending.push(left);
        }
    }
    true
}

fn check_expr(expr: &Expr, defs: &HashSet<&str>) -> Result<(), ValidationError> {
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        match expr {
            Expr::Zero => {}
            Expr::Call(name) => {
                if !defs.contains(name.as_str()) {
                    return Err(ValidationError::UndefinedCall(name.clone()));
                }
            }
            Expr::Span(span) => {
                if !first_order(&span.l)
                    || !first_order(&span.r)
                    || !span
                        .c
                        .iter()
                        .all(|term| !matches!(term, SourceTerm::Var(_)) && first_order(term))
                {
                    return Err(ValidationError::NonFirstOrderSpan);
                }
            }
            Expr::Conv(body) => pending.push(body),
            Expr::Or(left, right) | Expr::And(left, right) | Expr::Seq(left, right) => {
                pending.push(right);
                pending.push(left);
            }
        }
    }
    Ok(())
}

struct Work(usize);

impl Work {
    fn spend(&mut self, units: usize) -> Result<(), ValidationError> {
        self.0 = self
            .0
            .checked_sub(units)
            .ok_or(ValidationError::SortBudgetExceeded)?;
        Ok(())
    }

    fn product(&mut self, dimensions: &[usize]) -> Result<(), ValidationError> {
        let units = dimensions
            .iter()
            .try_fold(1usize, |product, factor| product.checked_mul(*factor))
            .ok_or(ValidationError::SortBudgetExceeded)?;
        self.spend(units)
    }
}

fn intern<'a>(symbols: &mut HashMap<&'a str, u32>, text: &'a str) -> Result<u32, ValidationError> {
    if let Some(code) = symbols.get(text) {
        return Ok(*code);
    }
    let code = u32::try_from(symbols.len()).map_err(|_| ValidationError::SortBudgetExceeded)?;
    symbols.insert(text, code);
    Ok(code)
}

fn intern_child<'a>(
    symbols: &mut HashMap<&'a str, u32>,
    child: &'a Option<String>,
) -> Result<Option<u32>, ValidationError> {
    child
        .as_deref()
        .map(|text| intern(symbols, text))
        .transpose()
}

struct SortSource {
    declarations: Vec<Declaration>,
    first_name: HashMap<u32, usize>,
    roots: Vec<u32>,
    case_count: usize,
    exclusion_count: usize,
    overflow_arity: usize,
    codes: HashMap<String, u32>,
}

impl SortSource {
    fn encode(program: &SourceProgram, work: &mut Work) -> Result<Self, ValidationError> {
        let mut names = HashMap::new();
        let mut roots = BTreeSet::new();
        let mut first_name = HashMap::new();
        let mut declarations = Vec::new();
        let mut largest_arity = 0;
        let mut case_count = 0;
        let mut exclusion_count = 0;
        for (name, source) in &program.sorts {
            work.spend(1)?;
            work.spend(source.cases.len())?;
            let name = intern(&mut names, name)?;
            first_name.entry(name).or_insert(declarations.len());
            let mut cases = Vec::new();
            for (constructor, children) in &source.cases {
                work.spend(children.len())?;
                let constructor = intern(&mut names, constructor)?;
                roots.insert(constructor);
                largest_arity = largest_arity.max(children.len());
                cases.push(Case {
                    constructor,
                    children: children
                        .iter()
                        .map(|child| intern_child(&mut names, child))
                        .collect::<Result<_, _>>()?,
                });
            }
            let default = if let Some((excluded, child)) = &source.rest {
                work.spend(excluded.len())?;
                let mut keys = Vec::new();
                for (constructor, arity) in excluded {
                    let constructor = intern(&mut names, constructor)?;
                    roots.insert(constructor);
                    largest_arity = largest_arity.max(*arity);
                    keys.push((constructor, *arity));
                }
                exclusion_count += keys.len();
                Some(DefaultCase {
                    excluded: keys,
                    child_sort: intern_child(&mut names, child)?,
                })
            } else {
                None
            };
            case_count += cases.len();
            declarations.push(Declaration {
                name,
                cases,
                default,
            });
        }
        let overflow_arity = largest_arity
            .checked_add(1)
            .ok_or(ValidationError::SortBudgetExceeded)?;
        Ok(Self {
            declarations,
            first_name,
            roots: roots.into_iter().collect(),
            case_count,
            exclusion_count,
            overflow_arity,
            codes: names
                .into_iter()
                .map(|(name, id)| (name.to_owned(), id))
                .collect(),
        })
    }

    fn atom(&self, root: usize) -> SortState {
        SortState {
            root,
            arity: 0,
            passed: vec![true; self.case_count],
            uniform: vec![true; self.declarations.len()],
        }
    }

    fn member(&self, index: usize, state: &SortState, case_start: usize) -> bool {
        let declaration = &self.declarations[index];
        let root = self.roots.get(state.root).copied();
        if let Some(case) = declaration
            .cases
            .iter()
            .position(|case| Some(case.constructor) == root && case.children.len() == state.arity)
        {
            return state.passed[case_start + case];
        }
        declaration.default.as_ref().is_some_and(|default| {
            !root.is_some_and(|code| default.excluded.contains(&(code, state.arity)))
                && state.uniform[index]
        })
    }

    fn members(&self, state: &SortState) -> Vec<bool> {
        let mut case_start = 0;
        self.declarations
            .iter()
            .enumerate()
            .map(|(index, declaration)| {
                let member = self.member(index, state, case_start);
                case_start += declaration.cases.len();
                member
            })
            .collect()
    }

    fn meets(&self, child: Option<u32>, member: &[bool]) -> bool {
        match child {
            None => true,
            Some(name) => self
                .first_name
                .get(&name)
                .is_some_and(|index| member[*index]),
        }
    }

    fn apply(&self, left: &SortState, right_members: &[bool]) -> SortState {
        let passed = self.declarations.iter().flat_map(|decl| &decl.cases);
        SortState {
            root: left.root,
            arity: left.arity.saturating_add(1).min(self.overflow_arity),
            passed: passed
                .zip(&left.passed)
                .map(|(case, passed)| {
                    let child = case.children.get(left.arity).copied().flatten();
                    *passed && self.meets(child, right_members)
                })
                .collect(),
            uniform: self
                .declarations
                .iter()
                .zip(&left.uniform)
                .map(|(decl, uniform)| {
                    let child = decl.default.as_ref().and_then(|row| row.child_sort);
                    *uniform && self.meets(child, right_members)
                })
                .collect(),
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct SortState {
    root: usize,
    arity: usize,
    passed: Vec<bool>,
    uniform: Vec<bool>,
}

struct ReachableTable {
    states: Vec<SortState>,
    members: Vec<Vec<bool>>,
    origins: Vec<Production>,
    indices: HashMap<SortState, usize>,
    shells: Vec<usize>,
}

impl ReachableTable {
    fn insert(
        &mut self,
        state: SortState,
        origin: Production,
        source: &SortSource,
        cap: usize,
        work: &mut Work,
    ) -> Result<usize, ValidationError> {
        if let Some(index) = self.indices.get(&state) {
            return Ok(*index);
        }
        let index = self.states.len();
        if index >= cap {
            return Err(ValidationError::SortBudgetExceeded);
        }
        work.spend(1)?;
        work.spend(source.case_count)?;
        work.spend(source.exclusion_count)?;
        work.spend(source.declarations.len())?;
        self.members.push(source.members(&state));
        self.origins.push(origin);
        self.indices.insert(state.clone(), index);
        self.states.push(state);
        Ok(index)
    }

    fn expand(
        &mut self,
        source: &SortSource,
        left: usize,
        right: usize,
        cap: usize,
        work: &mut Work,
    ) -> Result<(), ValidationError> {
        work.spend(1)?;
        work.spend(source.case_count)?;
        work.spend(source.declarations.len())?;
        let state = source.apply(&self.states[left], &self.members[right]);
        let target = self.insert(
            state,
            Production::Application(left, right),
            source,
            cap,
            work,
        )?;
        self.shells.push(target);
        Ok(())
    }

    fn discover(source: &SortSource, cap: usize, work: &mut Work) -> Result<Self, ValidationError> {
        let mut output = Self {
            states: Vec::new(),
            members: Vec::new(),
            origins: Vec::new(),
            indices: HashMap::new(),
            shells: Vec::new(),
        };
        output.insert(
            source.atom(source.roots.len()),
            Production::Other,
            source,
            cap,
            work,
        )?;
        for root in 0..source.roots.len() {
            output.insert(
                source.atom(root),
                Production::Tracked(root),
                source,
                cap,
                work,
            )?;
        }

        let mut cursor = 0;
        while cursor < output.states.len() {
            for earlier in 0..cursor {
                output.expand(source, cursor, earlier, cap, work)?;
                output.expand(source, earlier, cursor, cap, work)?;
            }
            output.expand(source, cursor, cursor, cap, work)?;
            cursor += 1;
        }
        Ok(output)
    }

    fn applications(&self, pairs: usize) -> Vec<usize> {
        let width = self.states.len();
        let mut result = Vec::with_capacity(pairs);
        for left in 0..width {
            for right in 0..width {
                let later = left.max(right);
                let earlier = left.min(right);
                let orientation = usize::from(left < right);
                result.push(self.shells[later * later + 2 * earlier + orientation]);
            }
        }
        result
    }
}

fn checked_sort_error(error: CheckError) -> ValidationError {
    match error {
        CheckError::Capacity => ValidationError::SortBudgetExceeded,
        CheckError::InvalidTable | CheckError::UnsupportedSource => {
            ValidationError::SortCertificateRejected
        }
    }
}

/// Ground membership data retained from the checked source sort certificate.
pub(crate) struct PreparedSorts {
    roots: HashMap<String, usize>,
    names: HashMap<String, usize>,
    members: Vec<Vec<bool>>,
    empty: Vec<bool>,
    applications: Vec<usize>,
    width: usize,
}

impl PreparedSorts {
    fn empty() -> Self {
        Self {
            roots: HashMap::new(),
            names: HashMap::new(),
            members: Vec::new(),
            empty: Vec::new(),
            applications: vec![0],
            width: 1,
        }
    }

    pub(crate) fn start_constraint(&self, term: TermId) -> ConstraintJob {
        ConstraintJob {
            phase: ConstraintPhase::Read(term),
            frames: Vec::new(),
            states: HashMap::new(),
        }
    }

    fn atom_state(&self, symbol: &str) -> usize {
        self.roots.get(symbol).copied().unwrap_or(0)
    }

    fn apply_state(&self, left: usize, right: usize) -> usize {
        guard::ground_application(&self.applications, self.width, left, right)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ConstraintStep {
    Pending,
    Residual,
    Holds(bool),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ConstraintError {
    Malformed,
    Capacity,
}

#[derive(Clone, Copy)]
enum GroundCheck {
    Sort { column: usize, argument: TermId },
    Different { left: TermId, right: TermId },
}

#[derive(Clone, Copy)]
enum ConstraintPhase {
    Read(TermId),
    ReadHead {
        head: TermId,
        argument: TermId,
    },
    ReadBinary {
        head: TermId,
        left: TermId,
        right: TermId,
    },
    Ground(GroundCheck),
    Ready(ConstraintStep),
}

enum GroundFrame {
    Visit(TermId),
    Apply {
        term: TermId,
        left: TermId,
        right: TermId,
    },
}

/// A charged bottom-up observation of one instantiated constraint.
pub(crate) struct ConstraintJob {
    phase: ConstraintPhase,
    frames: Vec<GroundFrame>,
    states: HashMap<TermId, usize>,
}

fn checked_node(arena: &Arena, term: TermId) -> Result<Node, ConstraintError> {
    let node = arena
        .nodes()
        .get(term)
        .copied()
        .ok_or(ConstraintError::Malformed)?;
    if matches!(node, Node::App(left, right) if left >= term || right >= term) {
        return Err(ConstraintError::Malformed);
    }
    Ok(node)
}

impl ConstraintJob {
    /// Each credit advances a root inspection, a DAG frame, or the final
    /// checked observation. An unresolved variable leaves a residual constraint.
    pub(crate) fn advance(
        &mut self,
        sorts: &PreparedSorts,
        arena: &Arena,
        work: &mut usize,
    ) -> Result<ConstraintStep, ConstraintError> {
        loop {
            if let ConstraintPhase::Ready(value) = self.phase {
                return Ok(value);
            }
            if *work == 0 {
                return Ok(ConstraintStep::Pending);
            }
            *work -= 1;
            self.step(sorts, arena)?;
        }
    }

    fn step(&mut self, sorts: &PreparedSorts, arena: &Arena) -> Result<(), ConstraintError> {
        match self.phase {
            ConstraintPhase::Read(term) => match checked_node(arena, term)? {
                Node::Var(_) => self.follow(guard::classify(Head::Open))?,
                Node::Sym(_) => self.follow(guard::classify(Head::Atom))?,
                Node::App(head, argument) => {
                    self.phase = ConstraintPhase::ReadHead { head, argument };
                }
            },
            ConstraintPhase::ReadHead { head, argument } => match checked_node(arena, head)? {
                Node::Var(_) => self.follow(guard::classify(Head::Open))?,
                Node::App(head, left) => {
                    self.phase = ConstraintPhase::ReadBinary {
                        head,
                        left,
                        right: argument,
                    };
                }
                Node::Sym(symbol) => {
                    let name = arena.symbol(symbol).ok_or(ConstraintError::Malformed)?;
                    let column = sorts.names.get(name).copied();
                    let head = match column {
                        Some(index) if sorts.empty[index] => Head::EmptyUnary(argument),
                        _ => Head::Unary(column, argument),
                    };
                    self.follow(guard::classify(head))?;
                }
            },
            ConstraintPhase::ReadBinary { head, left, right } => match checked_node(arena, head)? {
                Node::Var(_) => self.follow(guard::classify(Head::Open))?,
                Node::App(_, _) => self.follow(guard::classify(Head::OverApplied))?,
                Node::Sym(symbol) => {
                    let name = arena.symbol(symbol).ok_or(ConstraintError::Malformed)?;
                    self.follow(guard::classify(Head::Binary(name == "!=", left, right)))?;
                }
            },
            ConstraintPhase::Ground(check) => {
                self.ground_step(sorts, arena, check)?;
            }
            ConstraintPhase::Ready(_) => {}
        }
        Ok(())
    }

    fn follow(&mut self, route: Route) -> Result<(), ConstraintError> {
        self.phase = match route {
            Route::Residual => ConstraintPhase::Ready(ConstraintStep::Residual),
            Route::Refuted => ConstraintPhase::Ready(ConstraintStep::Holds(false)),
            Route::Sort(column, argument) => {
                self.frames
                    .try_reserve(1)
                    .map_err(|_| ConstraintError::Capacity)?;
                self.frames.push(GroundFrame::Visit(argument));
                ConstraintPhase::Ground(GroundCheck::Sort { column, argument })
            }
            Route::Different(left, right) => {
                self.frames
                    .try_reserve(2)
                    .map_err(|_| ConstraintError::Capacity)?;
                self.frames.push(GroundFrame::Visit(right));
                self.frames.push(GroundFrame::Visit(left));
                ConstraintPhase::Ground(GroundCheck::Different { left, right })
            }
        };
        Ok(())
    }

    fn remember(&mut self, term: TermId, state: usize) -> Result<(), ConstraintError> {
        self.states
            .try_reserve(1)
            .map_err(|_| ConstraintError::Capacity)?;
        self.states.insert(term, state);
        Ok(())
    }

    fn state(&self, term: TermId) -> Result<usize, ConstraintError> {
        self.states
            .get(&term)
            .copied()
            .ok_or(ConstraintError::Malformed)
    }

    fn ground_step(
        &mut self,
        sorts: &PreparedSorts,
        arena: &Arena,
        check: GroundCheck,
    ) -> Result<(), ConstraintError> {
        match self.frames.pop() {
            Some(GroundFrame::Visit(term)) if !self.states.contains_key(&term) => {
                match checked_node(arena, term)? {
                    Node::Var(_) => self.phase = ConstraintPhase::Ready(ConstraintStep::Residual),
                    Node::Sym(symbol) => {
                        let name = arena.symbol(symbol).ok_or(ConstraintError::Malformed)?;
                        self.remember(term, sorts.atom_state(name))?;
                    }
                    Node::App(left, right) => {
                        self.frames
                            .try_reserve(3)
                            .map_err(|_| ConstraintError::Capacity)?;
                        self.frames.push(GroundFrame::Apply { term, left, right });
                        self.frames.push(GroundFrame::Visit(right));
                        self.frames.push(GroundFrame::Visit(left));
                    }
                }
            }
            Some(GroundFrame::Visit(_)) => {}
            Some(GroundFrame::Apply { term, left, right }) => {
                self.remember(
                    term,
                    sorts.apply_state(self.state(left)?, self.state(right)?),
                )?;
            }
            None => {
                let holds = match check {
                    GroundCheck::Sort { column, argument } => {
                        guard::ground_sort(&sorts.members[column], self.state(argument)?)
                    }
                    GroundCheck::Different { left, right } => guard::ground_different(left, right),
                };
                self.phase = ConstraintPhase::Ready(ConstraintStep::Holds(holds));
            }
        }
        Ok(())
    }
}

fn check_sorts(
    program: &SourceProgram,
    budget: ValidationBudget,
) -> Result<PreparedSorts, ValidationError> {
    if program.sorts.is_empty() {
        return Ok(PreparedSorts::empty());
    }
    let mut work = Work(budget.max_sort_work);
    let source = SortSource::encode(program, &mut work)?;
    let table = ReachableTable::discover(&source, budget.max_sort_states, &mut work)?;
    let width = table.states.len();
    let pairs = table.shells.len();
    let sort_count = source.declarations.len();
    let sweeps = width
        .checked_add(1)
        .ok_or(ValidationError::SortBudgetExceeded)?;
    let triples = pairs
        .checked_mul(width)
        .ok_or(ValidationError::SortBudgetExceeded)?;
    // The checked transition loops can look up a source sort name for each
    // declaration and case. Cardinality synthesis scans the pairs for each
    // state in each sweep. Reserve these passes before invoking the checkers.
    work.product(&[2, pairs, sort_count, sort_count])?;
    work.product(&[2, pairs, source.case_count, sort_count])?;
    work.product(&[2, width, source.case_count])?;
    work.product(&[2, width, source.exclusion_count])?;
    work.product(&[2, width, sort_count])?;
    work.product(&[sweeps, width, pairs])?;
    work.product(&[sweeps, width, source.roots.len()])?;
    work.product(&[triples, sort_count, sort_count])?;

    let symbols: Vec<_> = source
        .roots
        .iter()
        .copied()
        .enumerate()
        .map(|(root, symbol)| SymbolRow {
            symbol,
            destination: root + 1,
        })
        .collect();
    let shapes: Vec<_> = table
        .states
        .iter()
        .map(|state| Shape {
            root: state.root,
            arity: state.arity,
        })
        .collect();
    let applications = table.applications(pairs);
    let mut columns = Vec::with_capacity(sort_count);
    let mut defaults = Vec::with_capacity(sort_count);
    let mut case_start = 0;
    for (index, declaration) in source.declarations.iter().enumerate() {
        let case_end = case_start + declaration.cases.len();
        columns.push(DeclarationColumn {
            passed: table
                .states
                .iter()
                .flat_map(|state| state.passed[case_start..case_end].iter().copied())
                .collect(),
            member: table.members.iter().map(|members| members[index]).collect(),
        });
        defaults.push(DefaultColumn {
            uniform: table
                .states
                .iter()
                .map(|state| state.uniform[index])
                .collect(),
        });
        case_start = case_end;
    }
    let anchor = source.declarations[0].name;
    let candidate = Candidate {
        symbols: &symbols,
        default: 0,
        applications: &applications,
        accepting: &columns[0].member,
        shapes: &shapes,
        columns: &columns,
    };
    let limits = || sort_regular_automata::Limits {
        states: budget.max_sort_states,
        symbols: symbols.len(),
        declarations: sort_count,
        cases: source.case_count,
        exclusions: source.exclusion_count,
        pairs,
        arity: source.overflow_arity,
    };
    let machine = tree_automata::validate(
        &symbols,
        0,
        &applications,
        candidate.accepting,
        symbols.len(),
        width,
    )
    .map_err(|error| match error {
        TableError::Capacity => ValidationError::SortBudgetExceeded,
        TableError::Invalid => ValidationError::SortCertificateRejected,
    })?;
    let all_reached: Vec<_> = (0..width).collect();
    let witnesses = tree_cardinality_synth::synthesize(
        machine,
        &all_reached,
        &table.origins,
        tree_cardinality_synth::Limits {
            verify: tree_cardinality::Limits {
                states: budget.max_sort_states,
                symbols: symbols.len(),
                pairs,
            },
            sweeps,
        },
    )
    .map_err(|error| match error {
        tree_cardinality_synth::Failure::Capacity => ValidationError::SortBudgetExceeded,
        _ => ValidationError::SortCertificateRejected,
    })?;
    match sort_wellformed::check(
        &source.declarations,
        sort_wellformed::Certificate {
            states: candidate,
            defaults: &defaults,
            cardinalities: &witnesses,
            anchor,
        },
        sort_wellformed::Limits {
            sorts: limits(),
            triples,
        },
    ) {
        Ok(true) => {
            let mut roots = HashMap::new();
            let mut names = HashMap::new();
            for (text, code) in source.codes {
                if let Ok(root) = source.roots.binary_search(&code) {
                    roots.insert(text.clone(), root + 1);
                }
                if let Some(index) = source.first_name.get(&code) {
                    names.insert(text, *index);
                }
            }
            Ok(PreparedSorts {
                roots,
                names,
                empty: columns
                    .iter()
                    .map(|column| guard::column_empty(&column.member))
                    .collect(),
                members: columns.into_iter().map(|column| column.member).collect(),
                applications,
                width,
            })
        }
        Ok(false) => Err(ValidationError::IllFormedSorts),
        Err(sort_wellformed::Failure::Capacity) => Err(ValidationError::SortBudgetExceeded),
        Err(sort_wellformed::Failure::SortCertificate(error)) => Err(checked_sort_error(error)),
        Err(sort_wellformed::Failure::Cardinality(_)) => {
            Err(ValidationError::SortCertificateRejected)
        }
    }
}

/// Check the trusted program/query well-formedness boundary before evaluation.
pub(crate) fn validate(
    program: &SourceProgram,
    query: &Expr,
    budget: ValidationBudget,
) -> Result<PreparedSorts, ValidationError> {
    let mut defs = HashSet::new();
    for (name, _) in &program.defs {
        if !defs.insert(name.as_str()) {
            return Err(ValidationError::DuplicateDefinition(name.clone()));
        }
    }
    check_expr(query, &defs)?;
    for (_, body) in &program.defs {
        check_expr(body, &defs)?;
    }
    check_sorts(program, budget)
}

#[cfg(test)]
mod tests {
    use super::*;
    use rwlog_graph::{SourceSortDef, Span};

    fn sorts(rows: Vec<(String, SourceSortDef)>) -> SourceProgram {
        SourceProgram {
            defs: Vec::new(),
            sorts: rows,
        }
    }

    fn row(name: &str, cases: &[(&str, &[Option<&str>])]) -> (String, SourceSortDef) {
        (
            name.into(),
            SourceSortDef {
                cases: cases
                    .iter()
                    .map(|(constructor, children)| {
                        (
                            (*constructor).into(),
                            children
                                .iter()
                                .map(|child| child.map(str::to_owned))
                                .collect(),
                        )
                    })
                    .collect(),
                rest: None,
            },
        )
    }

    fn sym(arena: &mut Arena, name: &str) -> TermId {
        let code = arena.intern_symbol(name);
        arena.intern(Node::Sym(code))
    }

    fn app(arena: &mut Arena, left: TermId, right: TermId) -> TermId {
        arena.intern(Node::App(left, right))
    }

    fn result(sorts: &PreparedSorts, arena: &Arena, constraint: TermId) -> ConstraintStep {
        let mut job = sorts.start_constraint(constraint);
        assert_eq!(
            job.advance(sorts, arena, &mut 0),
            Ok(ConstraintStep::Pending)
        );
        for _ in 0..50 {
            let mut budget = 1;
            let value = job.advance(sorts, arena, &mut budget).unwrap();
            assert_eq!(budget, 0);
            if value != ConstraintStep::Pending {
                assert_eq!(job.advance(sorts, arena, &mut 0), Ok(value));
                return value;
            }
        }
        panic!("constraint job should finish with one-credit slices")
    }

    #[test]
    fn validates_every_definition_and_rejects_only_non_first_order_shapes() {
        let p = SourceProgram {
            defs: vec![
                ("転送".into(), Expr::Call("".into())),
                ("".into(), Expr::Zero),
            ],
            sorts: Vec::new(),
        };
        let budget = ValidationBudget {
            max_sort_states: 0,
            max_sort_work: 0,
        };
        assert!(validate(&p, &Expr::Call("転送".into()), budget).is_ok());

        let mut p = p;
        p.defs
            .push(("never called".into(), Expr::Call("absent".into())));
        assert!(matches!(validate(&p, &Expr::Zero, budget),
            Err(ValidationError::UndefinedCall(name)) if name == "absent"));
        p.defs.pop();
        p.defs.push(("転送".into(), Expr::Zero));
        assert!(matches!(validate(&p, &Expr::Zero, budget),
            Err(ValidationError::DuplicateDefinition(name)) if name == "転送"));
        p.defs.pop();

        let source = |c| {
            Expr::Span(Span {
                l: SourceTerm::Var(8),
                r: SourceTerm::Var(8),
                c: vec![c],
            })
        };
        assert!(validate(
            &p,
            &source(SourceTerm::Sym("unsupported atom".into())),
            budget
        )
        .is_ok());
        assert!(matches!(
            validate(&p, &source(SourceTerm::Var(8)), budget),
            Err(ValidationError::NonFirstOrderSpan)
        ));
        let applied_var = SourceTerm::App(
            Box::new(SourceTerm::Var(8)),
            Box::new(SourceTerm::Sym("x".into())),
        );
        let nested = SourceTerm::App(Box::new(SourceTerm::Sym("s".into())), Box::new(applied_var));
        assert!(matches!(
            validate(&p, &source(nested), budget),
            Err(ValidationError::NonFirstOrderSpan)
        ));
    }

    #[test]
    fn rejects_finite_intersection_of_two_individually_infinite_sorts() {
        let a = row("A", &[("x", &[]), ("y", &[]), ("extend_a", &[Some("A")])]);
        let b = row("B", &[("x", &[]), ("y", &[]), ("extend_b", &[Some("B")])]);
        let budget = ValidationBudget::default();
        assert!(validate(&sorts(vec![a.clone()]), &Expr::Zero, budget).is_ok());
        assert!(validate(&sorts(vec![b.clone()]), &Expr::Zero, budget).is_ok());
        let both = sorts(vec![a, b]);
        assert!(matches!(
            validate(&both, &Expr::Zero, budget),
            Err(ValidationError::IllFormedSorts)
        ));
        assert!(matches!(
            validate(
                &both,
                &Expr::Zero,
                ValidationBudget {
                    max_sort_states: 1,
                    max_sort_work: 0,
                }
            ),
            Err(ValidationError::SortBudgetExceeded)
        ));
    }

    #[test]
    fn uses_first_ranked_case_and_first_declared_sort_before_defaults() {
        let mut selected = row("S", &[("gate", &[Some("undeclared")]), ("gate", &[None])]);
        selected.1.rest = Some((vec![("🚫".into(), 0)], None));
        let shadowed = row("S", &[("🚫", &[])]);
        let checker = validate(
            &sorts(vec![selected, shadowed]),
            &Expr::Zero,
            ValidationBudget::default(),
        )
        .unwrap();
        let mut arena = Arena::new();
        let s = sym(&mut arena, "S");
        let gate = sym(&mut arena, "gate");
        let none = sym(&mut arena, "🚫");
        let fresh = sym(&mut arena, "untracked símbol");
        let gate_applied = app(&mut arena, gate, fresh);
        let none_applied = app(&mut arena, none, fresh);
        for (term, holds) in [
            (gate_applied, false),
            (gate, true),
            (none, false),
            (none_applied, true),
            (fresh, true),
        ] {
            let constraint = app(&mut arena, s, term);
            assert_eq!(
                result(&checker, &arena, constraint),
                ConstraintStep::Holds(holds)
            );
        }
    }

    #[test]
    fn observes_mutual_defaults_one_dag_step_at_a_time() {
        let mut s = row("S", &[("seed", &[])]);
        s.1.rest = Some((
            vec![("bad", 0)]
                .into_iter()
                .map(|(key, n)| (key.to_owned(), n))
                .collect(),
            Some("T".into()),
        ));
        let t = row("T", &[("node", &[Some("S")])]);
        let checker =
            validate(&sorts(vec![s, t]), &Expr::Zero, ValidationBudget::default()).unwrap();
        let mut arena = Arena::new();
        let s = sym(&mut arena, "S");
        let t = sym(&mut arena, "T");
        let node = sym(&mut arena, "node");
        let seed = sym(&mut arena, "seed");
        let bad = sym(&mut arena, "bad");
        let first = app(&mut arena, node, seed);
        let second = app(&mut arena, node, first);
        for (sort, term, holds) in [
            (s, first, false),
            (t, first, true),
            (s, second, true),
            (s, bad, false),
        ] {
            let constraint = app(&mut arena, sort, term);
            assert_eq!(
                result(&checker, &arena, constraint),
                ConstraintStep::Holds(holds)
            );
        }
        let variable = arena.intern(Node::Var(31));
        let constraint = app(&mut arena, s, variable);
        assert_eq!(
            result(&checker, &arena, constraint),
            ConstraintStep::Residual
        );
    }

    #[test]
    fn checks_disequalities_and_rigid_false_heads_without_dropping_open_cases() {
        let checker = validate(
            &SourceProgram::default(),
            &Expr::Zero,
            ValidationBudget::default(),
        )
        .unwrap();
        let mut arena = Arena::new();
        let equals = sym(&mut arena, "!=");
        let x = arena.intern(Node::Var(0));
        let a = sym(&mut arena, "a");
        let b = sym(&mut arena, "b");
        let ax = app(&mut arena, a, x);
        let ax_left = app(&mut arena, equals, ax);
        let a_left = app(&mut arena, equals, a);
        let unknown_head = app(&mut arena, a, x);
        let false_binary = app(&mut arena, unknown_head, b);
        let false_unary = app(&mut arena, a, x);
        let false_identity = app(&mut arena, ax_left, ax);
        let open_disequality = app(&mut arena, a_left, x);
        let true_disequality = app(&mut arena, a_left, b);
        assert_eq!(
            result(&checker, &arena, false_binary),
            ConstraintStep::Holds(false)
        );
        assert_eq!(
            result(&checker, &arena, false_unary),
            ConstraintStep::Holds(false)
        );
        assert_eq!(
            result(&checker, &arena, false_identity),
            ConstraintStep::Holds(false)
        );
        assert_eq!(
            result(&checker, &arena, true_disequality),
            ConstraintStep::Holds(true)
        );
        assert_eq!(
            result(&checker, &arena, open_disequality),
            ConstraintStep::Residual
        );
    }
}
