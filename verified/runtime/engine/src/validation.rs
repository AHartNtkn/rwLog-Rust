//! Validate the trusted source syntax and check the declared sort interpretation.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::hash::Hash;

use rwlog_certificate::gate::{
    check_structure, CheckedStructure, PendingStartup, Query as Protected, SortStartupError,
};
use rwlog_graph::source_structure::{DefinitionNames, StructureError};
#[cfg(test)]
use rwlog_graph::SymbolId;
#[cfg(test)]
use rwlog_graph::{Arena, Plan};
use rwlog_graph::{Expr, SourceProgram};
#[cfg(test)]
use rwlog_sorts::guard;
use rwlog_sorts::{
    sort_automata::{CheckError, Shape},
    sort_decision::Declaration,
    sort_input::{self, InputError},
    sort_mutual_automata::{Candidate, DeclarationColumn},
    sort_regular_automata::{self, DefaultColumn},
    sort_wellformed,
    tree_automata::{self, SymbolRow, TableError},
    tree_cardinality::{self, Production, StateWitness},
    tree_cardinality_synth,
};
#[cfg(test)]
use rwlog_term::TermId;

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
    SourceCertificateRejected,
}

struct SourceNames<'source>(HashSet<&'source str>);

impl<'source> DefinitionNames<'source> for SourceNames<'source> {
    fn insert(&mut self, name: &'source String) -> bool {
        self.0.insert(name.as_str())
    }

    fn contains(&self, name: &String) -> bool {
        self.0.contains(name.as_str())
    }
}

pub(crate) trait ValidationMap<K>: Sized {
    fn empty() -> Self;
    fn lookup(&self, key: &K) -> Option<usize>;
    fn write(&mut self, key: K, value: usize);
    #[cfg(test)]
    fn reserve_entry(&mut self) -> bool;
}

impl<K: Eq + Hash> ValidationMap<K> for HashMap<K, usize> {
    fn empty() -> Self {
        Self::new()
    }

    fn lookup(&self, key: &K) -> Option<usize> {
        self.get(key).copied()
    }

    fn write(&mut self, key: K, value: usize) {
        self.insert(key, value);
    }

    #[cfg(test)]
    fn reserve_entry(&mut self) -> bool {
        self.try_reserve(1).is_ok()
    }
}

pub(crate) trait ConstructorSet: Sized {
    fn empty() -> Self;
    fn include(&mut self, symbol: u32);
    fn into_ascending(self) -> Vec<u32>;
}

impl ConstructorSet for BTreeSet<u32> {
    fn empty() -> Self {
        Self::new()
    }

    fn include(&mut self, symbol: u32) {
        self.insert(symbol);
    }

    fn into_ascending(self) -> Vec<u32> {
        let mut ordered = Vec::with_capacity(self.len());
        for symbol in self {
            ordered.push(symbol);
        }
        ordered
    }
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
        let mut units = 1usize;
        let mut cursor = 0;
        while cursor < dimensions.len() {
            units = units
                .checked_mul(dimensions[cursor])
                .ok_or(ValidationError::SortBudgetExceeded)?;
            cursor += 1;
        }
        self.spend(units)
    }
}

struct SortSource<'a, M = HashMap<u32, usize>> {
    declarations: &'a [Declaration],
    first_name: M,
    roots: Vec<u32>,
    case_count: usize,
    exclusion_count: usize,
    overflow_arity: usize,
}

impl<'a, M: ValidationMap<u32>> SortSource<'a, M> {
    fn from_encoded<C: ConstructorSet>(input: &'a sort_input::Input) -> Self {
        let mut first_name = M::empty();
        let mut roots = C::empty();
        for (position, declaration) in input.declarations.iter().enumerate() {
            if first_name.lookup(&declaration.name).is_none() {
                first_name.write(declaration.name, position);
            }
            for case in &declaration.cases {
                roots.include(case.constructor);
            }
            if let Some(default) = &declaration.default {
                for &(constructor, _) in &default.excluded {
                    roots.include(constructor);
                }
            }
        }
        Self {
            declarations: &input.declarations,
            first_name,
            roots: roots.into_ascending(),
            case_count: input.case_count,
            exclusion_count: input.exclusion_count,
            overflow_arity: input.overflow_arity,
        }
    }

    fn atom(&self, root: usize) -> SortState {
        SortState {
            root,
            arity: 0,
            passed: true_flags(self.case_count),
            uniform: true_flags(self.declarations.len()),
        }
    }

    fn member(&self, index: usize, state: &SortState, case_start: usize) -> bool {
        let declaration = &self.declarations[index];
        if state.root < self.roots.len() {
            let symbol = self.roots[state.root];
            if let Some(case) = first_case(declaration, symbol, state.arity) {
                return state.passed[case_start + case];
            }
            if let Some(default) = &declaration.default {
                return !excluded(&default.excluded, symbol, state.arity) && state.uniform[index];
            }
            return false;
        }
        declaration.default.is_some() && state.uniform[index]
    }

    fn members(&self, state: &SortState) -> Vec<bool> {
        let mut output = Vec::with_capacity(self.declarations.len());
        let mut case_start = 0;
        let mut index = 0;
        while index < self.declarations.len() {
            output.push(self.member(index, state, case_start));
            case_start += self.declarations[index].cases.len();
            index += 1;
        }
        output
    }

    fn meets(&self, child: Option<u32>, member: &[bool]) -> bool {
        match child {
            None => true,
            Some(name) => match self.first_name.lookup(&name) {
                Some(index) => member[index],
                None => false,
            },
        }
    }

    fn apply_cases(
        &self,
        declaration: &Declaration,
        left: &SortState,
        right_members: &[bool],
        passed: &mut Vec<bool>,
    ) {
        let mut index = 0;
        while index < declaration.cases.len() && passed.len() < left.passed.len() {
            let child = child_requirement(&declaration.cases[index].children, left.arity);
            let accepts = left.passed[passed.len()] && self.meets(child, right_members);
            passed.push(accepts);
            index += 1;
        }
    }

    fn apply(&self, left: &SortState, right_members: &[bool]) -> SortState {
        let mut passed = Vec::with_capacity(left.passed.len());
        let mut uniform = Vec::with_capacity(left.uniform.len());
        let mut index = 0;
        while index < self.declarations.len() {
            let declaration = &self.declarations[index];
            self.apply_cases(declaration, left, right_members, &mut passed);
            if index < left.uniform.len() {
                let child = match &declaration.default {
                    Some(row) => row.child_sort,
                    None => None,
                };
                uniform.push(left.uniform[index] && self.meets(child, right_members));
            }
            index += 1;
        }
        SortState {
            root: left.root,
            arity: left.arity.saturating_add(1).min(self.overflow_arity),
            passed,
            uniform,
        }
    }
}

fn first_case(declaration: &Declaration, symbol: u32, arity: usize) -> Option<usize> {
    let mut case = 0;
    while case < declaration.cases.len() {
        let row = &declaration.cases[case];
        if row.constructor == symbol && row.children.len() == arity {
            return Some(case);
        }
        case += 1;
    }
    None
}

fn excluded(exclusions: &[(u32, usize)], symbol: u32, arity: usize) -> bool {
    let mut index = 0;
    while index < exclusions.len() {
        let (code, arguments) = exclusions[index];
        if code == symbol && arguments == arity {
            return true;
        }
        index += 1;
    }
    false
}

fn child_requirement(children: &[Option<u32>], arity: usize) -> Option<u32> {
    if arity < children.len() {
        children[arity]
    } else {
        None
    }
}

fn true_flags(count: usize) -> Vec<bool> {
    let mut result = Vec::with_capacity(count);
    while result.len() < count {
        result.push(true);
    }
    result
}

#[cfg(test)]
fn encode_plan_sorts(plan: &Plan, work: &mut Work) -> Result<sort_input::Input, ValidationError> {
    sort_input::encode(
        plan.sort_declarations(),
        plan.arena().symbol_count(),
        &mut work.0,
    )
    .map_err(sort_input_error)
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct SortState {
    root: usize,
    arity: usize,
    passed: Vec<bool>,
    uniform: Vec<bool>,
}

struct ReachableTable<I> {
    states: Vec<SortState>,
    members: Vec<Vec<bool>>,
    origins: Vec<Production>,
    indices: I,
    shells: Vec<usize>,
}

impl<I: ValidationMap<SortState>> ReachableTable<I> {
    fn insert<M: ValidationMap<u32>>(
        &mut self,
        state: SortState,
        origin: Production,
        source: &SortSource<'_, M>,
        cap: usize,
        work: &mut Work,
    ) -> Result<usize, ValidationError> {
        if let Some(index) = self.indices.lookup(&state) {
            return Ok(index);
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
        self.indices.write(state.clone(), index);
        self.states.push(state);
        Ok(index)
    }

    fn expand<M: ValidationMap<u32>>(
        &mut self,
        source: &SortSource<'_, M>,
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

    fn expand_shell<M: ValidationMap<u32>>(
        &mut self,
        source: &SortSource<'_, M>,
        cursor: usize,
        cap: usize,
        work: &mut Work,
    ) -> Result<(), ValidationError> {
        let mut earlier = 0;
        loop {
            if earlier == cursor {
                break self.expand(source, cursor, cursor, cap, work);
            }
            if let Err(error) = self.expand(source, cursor, earlier, cap, work) {
                break Err(error);
            }
            if let Err(error) = self.expand(source, earlier, cursor, cap, work) {
                break Err(error);
            }
            earlier += 1;
        }
    }

    fn insert_atoms<M: ValidationMap<u32>>(
        &mut self,
        source: &SortSource<'_, M>,
        cap: usize,
        work: &mut Work,
    ) -> Result<(), ValidationError> {
        let mut root = 0;
        loop {
            if root == source.roots.len() {
                break Ok(());
            }
            if let Err(error) = self.insert(
                source.atom(root),
                Production::Tracked(root),
                source,
                cap,
                work,
            ) {
                break Err(error);
            }
            root += 1;
        }
    }

    fn expand_all<M: ValidationMap<u32>>(
        &mut self,
        source: &SortSource<'_, M>,
        cap: usize,
        work: &mut Work,
    ) -> Result<(), ValidationError> {
        let mut cursor = 0;
        loop {
            if cursor == self.states.len() {
                break Ok(());
            }
            if let Err(error) = self.expand_shell(source, cursor, cap, work) {
                break Err(error);
            }
            cursor += 1;
        }
    }

    fn discover<M: ValidationMap<u32>>(
        source: &SortSource<'_, M>,
        cap: usize,
        work: &mut Work,
    ) -> Result<Self, ValidationError> {
        let mut output = Self {
            states: Vec::new(),
            members: Vec::new(),
            origins: Vec::new(),
            indices: I::empty(),
            shells: Vec::new(),
        };
        output.insert(
            source.atom(source.roots.len()),
            Production::Other,
            source,
            cap,
            work,
        )?;
        output.insert_atoms(source, cap, work)?;
        output.expand_all(source, cap, work)?;
        Ok(output)
    }

    fn applications(&self, pairs: usize) -> Vec<usize> {
        let width = self.states.len();
        let mut result = Vec::with_capacity(pairs);
        let mut left = 0;
        while left < width {
            let mut right = 0;
            while right < width {
                let later = left.max(right);
                let earlier = left.min(right);
                let orientation = if left < right { 1 } else { 0 };
                result.push(self.shells[later * later + 2 * earlier + orientation]);
                right += 1;
            }
            left += 1;
        }
        result
    }
}

fn tracked_symbols(roots: &[u32]) -> Vec<SymbolRow> {
    let mut symbols = Vec::with_capacity(roots.len());
    let mut index = 0;
    while index < roots.len() {
        symbols.push(SymbolRow {
            symbol: roots[index],
            destination: index + 1,
        });
        index += 1;
    }
    symbols
}

fn states_in_order(width: usize) -> Vec<usize> {
    let mut states = Vec::with_capacity(width);
    while states.len() < width {
        states.push(states.len());
    }
    states
}

fn append_passed(output: &mut Vec<bool>, row: &[bool], first: usize, end: usize) {
    let mut case = first;
    while case < end {
        output.push(row[case]);
        case += 1;
    }
}

impl<I> ReachableTable<I> {
    fn shapes(&self) -> Vec<Shape> {
        let mut output = Vec::with_capacity(self.states.len());
        let mut state = 0;
        while state < self.states.len() {
            let row = &self.states[state];
            output.push(Shape {
                root: row.root,
                arity: row.arity,
            });
            state += 1;
        }
        output
    }

    fn column(&self, index: usize, first: usize, end: usize) -> (DeclarationColumn, DefaultColumn) {
        let width = self.states.len();
        let mut passed = Vec::new();
        let mut member = Vec::with_capacity(width);
        let mut uniform = Vec::with_capacity(width);
        let mut state = 0;
        while state < width {
            let row = &self.states[state];
            append_passed(&mut passed, &row.passed, first, end);
            member.push(self.members[state][index]);
            uniform.push(row.uniform[index]);
            state += 1;
        }
        (
            DeclarationColumn { passed, member },
            DefaultColumn { uniform },
        )
    }

    fn columns(
        &self,
        declarations: &[Declaration],
    ) -> (Vec<DeclarationColumn>, Vec<DefaultColumn>) {
        let mut columns = Vec::with_capacity(declarations.len());
        let mut defaults = Vec::with_capacity(declarations.len());
        let mut first = 0;
        let mut index = 0;
        while index < declarations.len() {
            let end = first + declarations[index].cases.len();
            let (column, default) = self.column(index, first, end);
            columns.push(column);
            defaults.push(default);
            first = end;
            index += 1;
        }
        (columns, defaults)
    }
}

#[cfg(test)]
fn tracked_root_index<M: ValidationMap<u32>>(symbols: &[SymbolRow]) -> M {
    let mut roots = M::empty();
    let mut index = 0;
    while index < symbols.len() {
        roots.write(symbols[index].symbol, symbols[index].destination);
        index += 1;
    }
    roots
}

#[cfg(test)]
fn take_members(columns: &mut [DeclarationColumn]) -> (Vec<Vec<bool>>, Vec<bool>) {
    let mut members = Vec::with_capacity(columns.len());
    let mut empty = Vec::with_capacity(columns.len());
    let mut index = 0;
    while index < columns.len() {
        let member = std::mem::replace(&mut columns[index].member, Vec::new());
        empty.push(guard::column_empty(&member));
        members.push(member);
        index += 1;
    }
    (members, empty)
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
#[cfg(test)]
pub(crate) struct PreparedSorts<M = HashMap<u32, usize>> {
    roots: M,
    names: M,
    disequality: Option<SymbolId>,
    members: Vec<Vec<bool>>,
    empty: Vec<bool>,
    applications: Vec<usize>,
    width: usize,
}

#[cfg(test)]
impl<M: ValidationMap<u32>> PreparedSorts<M> {
    fn empty(disequality: Option<SymbolId>) -> Self {
        Self {
            roots: M::empty(),
            names: M::empty(),
            disequality,
            members: Vec::new(),
            empty: Vec::new(),
            applications: singleton_state(),
            width: 1,
        }
    }
}

#[cfg(test)]
fn singleton_state() -> Vec<usize> {
    let mut states = Vec::with_capacity(1);
    states.push(0);
    states
}

#[cfg(test)]
mod constraints;
#[cfg(test)]
use constraints::ConstraintStep;
#[cfg(test)]
pub(crate) use constraints::{ConstraintError, ConstraintJob, GroundStates};

pub(crate) fn sort_input_error(error: InputError) -> ValidationError {
    match error {
        InputError::Capacity => ValidationError::SortBudgetExceeded,
        InputError::UnknownSymbol => ValidationError::SortCertificateRejected,
    }
}

fn certificate_error(error: sort_wellformed::Failure) -> ValidationError {
    match error {
        sort_wellformed::Failure::Capacity => ValidationError::SortBudgetExceeded,
        sort_wellformed::Failure::SortCertificate(error) => checked_sort_error(error),
        sort_wellformed::Failure::Cardinality(_) => ValidationError::SortCertificateRejected,
    }
}

fn sort_startup_error(error: SortStartupError) -> ValidationError {
    match error {
        SortStartupError::MissingCertificate => ValidationError::SortCertificateRejected,
        SortStartupError::IllFormed => ValidationError::IllFormedSorts,
        SortStartupError::Certificate(error) => certificate_error(error),
    }
}

/// Propose witnesses for the gate's own encoded declarations. Only the
/// gate can return an advanceable query.
pub(crate) fn validate_sorts(
    pending: PendingStartup,
    budget: ValidationBudget,
    remaining_work: usize,
) -> Result<Protected, ValidationError> {
    let encoded = pending.sorts();
    if encoded.declarations.is_empty() {
        return pending.finish(None).map_err(sort_startup_error);
    }
    let source = SortSource::<HashMap<u32, usize>>::from_encoded::<BTreeSet<u32>>(encoded);
    let (witness, limits) = sort_witness::<_, HashMap<SortState, usize>>(
        &source,
        budget.max_sort_states,
        &mut Work(remaining_work),
    )?;
    pending
        .finish(Some((witness.certificate(), limits)))
        .map_err(sort_startup_error)
}

#[cfg(test)]
/// Retain the checked automaton for the graph fixtures.
pub(crate) fn prepare_sorts(
    plan: &Plan,
    budget: ValidationBudget,
) -> Result<PreparedSorts, ValidationError> {
    let disequality = plan.arena().symbol_id("!=");
    if plan.sort_declarations().is_empty() {
        return Ok(PreparedSorts::empty(disequality));
    }
    let mut work = Work(budget.max_sort_work);
    let encoded = encode_plan_sorts(plan, &mut work)?;
    let source = SortSource::<HashMap<u32, usize>>::from_encoded::<BTreeSet<u32>>(&encoded);
    let (mut witness, limits) =
        sort_witness::<_, HashMap<SortState, usize>>(&source, budget.max_sort_states, &mut work)?;
    if !sort_wellformed::check_prepared(source.declarations, witness.certificate(), limits)
        .map_err(certificate_error)?
    {
        return Err(ValidationError::IllFormedSorts);
    }
    let roots = tracked_root_index(&witness.symbols);
    let (members, empty) = take_members(&mut witness.columns);
    Ok(PreparedSorts {
        roots,
        names: source.first_name,
        disequality,
        members,
        empty,
        applications: witness.applications,
        width: witness.shapes.len(),
    })
}

fn charge_sort_check<M>(
    source: &SortSource<'_, M>,
    width: usize,
    pairs: usize,
    work: &mut Work,
) -> Result<(usize, usize), ValidationError> {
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
    work.spend(width)?;
    Ok((sweeps, triples))
}

struct SortWitness {
    symbols: Vec<SymbolRow>,
    shapes: Vec<Shape>,
    applications: Vec<usize>,
    columns: Vec<DeclarationColumn>,
    defaults: Vec<DefaultColumn>,
    witnesses: Vec<StateWitness>,
    anchor: u32,
}

impl SortWitness {
    fn certificate(&self) -> sort_wellformed::Certificate<'_> {
        sort_wellformed::Certificate {
            states: Candidate {
                symbols: &self.symbols,
                default: 0,
                applications: &self.applications,
                accepting: &self.columns[0].member,
                shapes: &self.shapes,
                columns: &self.columns,
            },
            defaults: &self.defaults,
            cardinalities: &self.witnesses,
            anchor: self.anchor,
        }
    }
}

fn sort_witness<M: ValidationMap<u32>, I: ValidationMap<SortState>>(
    source: &SortSource<'_, M>,
    max_states: usize,
    work: &mut Work,
) -> Result<(SortWitness, sort_wellformed::Limits), ValidationError> {
    let table = ReachableTable::<I>::discover(source, max_states, work)?;
    let width = table.states.len();
    let pairs = table.shells.len();
    let sort_count = source.declarations.len();
    let (sweeps, triples) = charge_sort_check(source, width, pairs, work)?;

    let symbols = tracked_symbols(&source.roots);
    let shapes = table.shapes();
    let all_reached = states_in_order(width);
    let applications = table.applications(pairs);
    let (columns, defaults) = table.columns(source.declarations);
    let anchor = source.declarations[0].name;
    let limits = sort_regular_automata::Limits {
        states: max_states,
        symbols: symbols.len(),
        declarations: sort_count,
        cases: source.case_count,
        exclusions: source.exclusion_count,
        pairs,
        arity: source.overflow_arity,
    };
    let machine = match tree_automata::validate(
        &symbols,
        0,
        &applications,
        &columns[0].member,
        symbols.len(),
        width,
    ) {
        Ok(machine) => machine,
        Err(TableError::Capacity) => return Err(ValidationError::SortBudgetExceeded),
        Err(TableError::Invalid) => return Err(ValidationError::SortCertificateRejected),
    };
    let witnesses = match tree_cardinality_synth::synthesize(
        machine,
        &all_reached,
        &table.origins,
        tree_cardinality_synth::Limits {
            verify: tree_cardinality::Limits {
                states: max_states,
                symbols: symbols.len(),
                pairs,
            },
            sweeps,
        },
    ) {
        Ok(witnesses) => witnesses,
        Err(tree_cardinality_synth::Failure::Capacity) => {
            return Err(ValidationError::SortBudgetExceeded)
        }
        Err(_) => return Err(ValidationError::SortCertificateRejected),
    };
    Ok((
        SortWitness {
            symbols,
            shapes,
            applications,
            columns,
            defaults,
            witnesses,
            anchor,
        },
        sort_wellformed::Limits {
            sorts: limits,
            triples,
        },
    ))
}

/// Check source names, calls and first-order syntax before lowering.
pub(crate) fn validate_structure<'source>(
    program: &'source SourceProgram,
    query: &'source Expr,
) -> Result<CheckedStructure<'source>, ValidationError> {
    match check_structure(program, query, &mut SourceNames(HashSet::new())) {
        Ok(checked) => Ok(checked),
        Err(StructureError::DuplicateDefinition(name)) => {
            Err(ValidationError::DuplicateDefinition(name.clone()))
        }
        Err(StructureError::UndefinedCall(name)) => {
            Err(ValidationError::UndefinedCall(name.clone()))
        }
        Err(StructureError::NonFirstOrderSpan) => Err(ValidationError::NonFirstOrderSpan),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rwlog_graph::{SourceSortDef, SourceTerm, Span};
    use rwlog_term::Node;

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
        let mut states = GroundStates::default();
        assert_eq!(
            job.advance(sorts, arena, &mut states, &mut 0),
            Ok(ConstraintStep::Pending)
        );
        for _ in 0..50 {
            let mut budget = 1;
            let value = job.advance(sorts, arena, &mut states, &mut budget).unwrap();
            assert_eq!(budget, 0);
            if value != ConstraintStep::Pending {
                assert_eq!(job.advance(sorts, arena, &mut states, &mut 0), Ok(value));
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
        assert!(validate_structure(&p, &Expr::Call("転送".into())).is_ok());

        let mut p = p;
        p.defs
            .push(("never called".into(), Expr::Call("absent".into())));
        assert!(matches!(validate_structure(&p, &Expr::Zero),
            Err(ValidationError::UndefinedCall(name)) if name == "absent"));
        p.defs.pop();
        p.defs.push(("転送".into(), Expr::Zero));
        assert!(matches!(validate_structure(&p, &Expr::Zero),
            Err(ValidationError::DuplicateDefinition(name)) if name == "転送"));
        p.defs.pop();

        let source = |c| {
            Expr::Span(Span {
                l: SourceTerm::Var(8),
                r: SourceTerm::Var(8),
                c: vec![c],
            })
        };
        assert!(
            validate_structure(&p, &source(SourceTerm::Sym("unsupported atom".into()))).is_ok()
        );
        assert!(matches!(
            validate_structure(&p, &source(SourceTerm::Var(8))),
            Err(ValidationError::NonFirstOrderSpan)
        ));
        let applied_var = SourceTerm::App(
            Box::new(SourceTerm::Var(8)),
            Box::new(SourceTerm::Sym("x".into())),
        );
        let nested = SourceTerm::App(Box::new(SourceTerm::Sym("s".into())), Box::new(applied_var));
        assert!(matches!(
            validate_structure(&p, &source(nested)),
            Err(ValidationError::NonFirstOrderSpan)
        ));
    }

    #[test]
    fn scans_nested_sibling_branches_with_the_shared_stack() {
        let program = SourceProgram {
            defs: vec![("定義".into(), Expr::Zero)],
            sorts: Vec::new(),
        };
        let query = |right| {
            (0..256).fold(right, |body, _| {
                Expr::And(
                    Box::new(Expr::Conv(Box::new(Expr::Call("定義".into())))),
                    Box::new(body),
                )
            })
        };
        assert!(validate_structure(&program, &query(Expr::Zero)).is_ok());
        assert_eq!(
            validate_structure(&program, &query(Expr::Call("欠落".into()))).map(|_| ()),
            Err(ValidationError::UndefinedCall("欠落".into()))
        );
    }

    #[test]
    fn rejects_finite_intersection_of_two_individually_infinite_sorts() {
        let a = row("A", &[("x", &[]), ("y", &[]), ("extend_a", &[Some("A")])]);
        let b = row("B", &[("x", &[]), ("y", &[]), ("extend_b", &[Some("B")])]);
        let budget = ValidationBudget::default();
        let compile = |rows| Plan::compile(sorts(rows), Expr::Zero);
        assert!(prepare_sorts(&compile(vec![a.clone()]), budget).is_ok());
        assert!(prepare_sorts(&compile(vec![b.clone()]), budget).is_ok());
        let both = compile(vec![a, b]);
        assert!(matches!(
            prepare_sorts(&both, budget),
            Err(ValidationError::IllFormedSorts)
        ));
        assert!(matches!(
            prepare_sorts(
                &both,
                ValidationBudget {
                    max_sort_states: 1,
                    max_sort_work: 0,
                }
            ),
            Err(ValidationError::SortBudgetExceeded)
        ));
    }

    #[test]
    fn certificate_reuses_plan_symbol_ids_and_keeps_term_only_roots_in_the_default_class() {
        let mut declared = row("域 \0", &[("κεφαλή", &[Some("未宣言")])]);
        declared.1.rest = Some((vec![("🚫".into(), 0)], Some("域 \0".into())));
        let query = Expr::Span(Span {
            l: SourceTerm::Sym("term-only 🧩".into()),
            r: SourceTerm::Sym("!=".into()),
            c: Vec::new(),
        });
        let plan = Plan::compile(sorts(vec![declared]), query);
        let encoded = encode_plan_sorts(&plan, &mut Work(64)).unwrap();
        let source = SortSource::<HashMap<u32, usize>>::from_encoded::<BTreeSet<u32>>(&encoded);
        let id = |name| plan.arena.symbol_id(name).unwrap();
        let code = |name| u32::try_from(id(name)).unwrap();
        let declaration = &source.declarations[0];
        let default = declaration.default.as_ref().unwrap();
        assert_eq!(declaration.name, code("域 \0"));
        assert_eq!(declaration.cases[0].constructor, code("κεφαλή"));
        assert_eq!(declaration.cases[0].children, [Some(code("未宣言"))]);
        assert_eq!(default.excluded, [(code("🚫"), 0)]);
        assert_eq!(default.child_sort, Some(code("域 \0")));
        let prepared = prepare_sorts(&plan, ValidationBudget::default()).unwrap();
        assert_eq!(prepared.sort_column(id("域 \0")), Some(0));
        assert_eq!(prepared.disequality, Some(id("!=")));
        assert_ne!(prepared.atom_state(id("κεφαλή")), 0);
        assert_eq!(prepared.atom_state(id("term-only 🧩")), 0);
    }

    #[test]
    fn ordered_sort_input_keeps_its_original_charge_and_error_order() {
        let mut first = row("順序", &[("head", &[None, Some("missing")])]);
        first.1.rest = Some((vec![("head".into(), 5), ("excluded".into(), 0)], None));
        let mut plan = Plan::compile(sorts(vec![first, row("順序", &[])]), Expr::Zero);
        let mut exact = Work(7);
        let encoded = encode_plan_sorts(&plan, &mut exact)
            .ok()
            .expect("exact budget");
        assert_eq!(exact.0, 0);
        assert_eq!(encoded.case_count, 1);
        assert_eq!(encoded.exclusion_count, 2);
        assert_eq!(encoded.overflow_arity, 6);
        let source = SortSource::<HashMap<u32, usize>>::from_encoded::<BTreeSet<u32>>(&encoded);
        assert_eq!(source.first_name[&source.declarations[0].name], 0);
        assert_eq!(source.declarations[0].name, source.declarations[1].name);
        assert!(matches!(
            encode_plan_sorts(&plan, &mut Work(6)),
            Err(ValidationError::SortBudgetExceeded)
        ));

        plan.sorts[0].0 = plan.arena.symbol_count();
        assert!(matches!(
            encode_plan_sorts(&plan, &mut Work(1)),
            Err(ValidationError::SortBudgetExceeded)
        ));
        assert!(matches!(
            encode_plan_sorts(&plan, &mut Work(2)),
            Err(ValidationError::SortCertificateRejected)
        ));
    }

    #[test]
    fn sort_certificate_rejects_ids_outside_the_checker_word() {
        let Ok(wide) = SymbolId::try_from(u64::from(u32::MAX) + 1) else {
            return;
        };
        let mut plan = Plan::compile(sorts(vec![row("S", &[])]), Expr::Zero);
        plan.sorts[0].0 = wide;
        assert!(matches!(
            prepare_sorts(&plan, ValidationBudget::default()),
            Err(ValidationError::SortBudgetExceeded)
        ));
    }

    #[test]
    fn uses_first_ranked_case_and_first_declared_sort_before_defaults() {
        let mut selected = row("S", &[("gate", &[Some("undeclared")]), ("gate", &[None])]);
        selected.1.rest = Some((vec![("🚫".into(), 0)], None));
        let shadowed = row("S", &[("🚫", &[])]);
        let mut plan = Plan::compile(sorts(vec![selected, shadowed]), Expr::Zero);
        let fresh = sym(&mut plan.arena, "untracked símbol");
        let checker = prepare_sorts(&plan, ValidationBudget::default()).unwrap();
        let arena = &mut plan.arena;
        let s = sym(arena, "S");
        let gate = sym(arena, "gate");
        let none = sym(arena, "🚫");
        let gate_applied = app(arena, gate, fresh);
        let none_applied = app(arena, none, fresh);
        for (term, holds) in [
            (gate_applied, false),
            (gate, true),
            (none, false),
            (none_applied, true),
            (fresh, true),
        ] {
            let constraint = app(arena, s, term);
            assert_eq!(
                result(&checker, arena, constraint),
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
        let mut plan = Plan::compile(sorts(vec![s, t]), Expr::Zero);
        let checker = prepare_sorts(&plan, ValidationBudget::default()).unwrap();
        let arena = &mut plan.arena;
        let s = sym(arena, "S");
        let t = sym(arena, "T");
        let node = sym(arena, "node");
        let seed = sym(arena, "seed");
        let bad = sym(arena, "bad");
        let first = app(arena, node, seed);
        let second = app(arena, node, first);
        for (sort, term, holds) in [
            (s, first, false),
            (t, first, true),
            (s, second, true),
            (s, bad, false),
        ] {
            let constraint = app(arena, sort, term);
            assert_eq!(
                result(&checker, arena, constraint),
                ConstraintStep::Holds(holds)
            );
        }
        let variable = arena.intern(Node::Var(31));
        let constraint = app(arena, s, variable);
        assert_eq!(
            result(&checker, arena, constraint),
            ConstraintStep::Residual
        );
    }

    #[test]
    fn a_second_guard_job_reuses_ground_states_across_pauses() {
        let program = sorts(vec![(
            "All".into(),
            SourceSortDef {
                cases: Vec::new(),
                rest: Some((Vec::new(), None)),
            },
        )]);
        let mut plan = Plan::compile(program, Expr::Zero);
        let checker = prepare_sorts(&plan, ValidationBudget::default()).unwrap();
        let sort = sym(&mut plan.arena, "All");
        let leaf = sym(&mut plan.arena, "leaf");
        let pair = app(&mut plan.arena, leaf, leaf);
        let root = app(&mut plan.arena, pair, pair);
        let guard = app(&mut plan.arena, sort, root);
        let mut states = GroundStates::default();

        let mut first = checker.start_constraint(guard);
        assert_eq!(
            first.advance(&checker, &plan.arena, &mut states, &mut 4),
            Ok(ConstraintStep::Pending),
        );

        // Start before the first walk finishes. Only the root visit and final
        // observation remain after the first job publishes its cached states.
        let mut second = checker.start_constraint(guard);
        assert_eq!(
            second.advance(&checker, &plan.arena, &mut states, &mut 2),
            Ok(ConstraintStep::Pending),
        );
        assert_eq!(
            first.advance(&checker, &plan.arena, &mut states, &mut 32),
            Ok(ConstraintStep::Holds(true)),
        );
        assert_eq!(
            second.advance(&checker, &plan.arena, &mut states, &mut 2),
            Ok(ConstraintStep::Holds(true)),
        );
    }

    #[test]
    fn checks_disequalities_and_rigid_false_heads_without_dropping_open_cases() {
        let mut plan = Plan::compile(SourceProgram::default(), Expr::Zero);
        let equals = sym(&mut plan.arena, "!=");
        let checker = prepare_sorts(&plan, ValidationBudget::default()).unwrap();
        let arena = &mut plan.arena;
        let x = arena.intern(Node::Var(0));
        let a = sym(arena, "a");
        let b = sym(arena, "b");
        let ax = app(arena, a, x);
        let ax_left = app(arena, equals, ax);
        let a_left = app(arena, equals, a);
        let unknown_head = app(arena, a, x);
        let false_binary = app(arena, unknown_head, b);
        let false_unary = app(arena, a, x);
        let false_identity = app(arena, ax_left, ax);
        let open_disequality = app(arena, a_left, x);
        let true_disequality = app(arena, a_left, b);
        assert_eq!(
            result(&checker, arena, false_binary),
            ConstraintStep::Holds(false)
        );
        assert_eq!(
            result(&checker, arena, false_unary),
            ConstraintStep::Holds(false)
        );
        assert_eq!(
            result(&checker, arena, false_identity),
            ConstraintStep::Holds(false)
        );
        assert_eq!(
            result(&checker, arena, true_disequality),
            ConstraintStep::Holds(true)
        );
        assert_eq!(
            result(&checker, arena, open_disequality),
            ConstraintStep::Residual
        );
    }
}
