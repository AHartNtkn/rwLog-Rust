//! Validate the trusted source syntax and check the declared sort interpretation.

use std::collections::{hash_map::Entry, BTreeSet, HashMap, HashSet};
use std::hash::Hash;

use rwlog_certificate::gate::{
    check_structure, AdmittedSource, CheckedStructure, PendingStartup, SortStartupError,
};
use rwlog_graph::source_structure::{DefinitionNames, StructureError};
use rwlog_graph::{Expr, SourceProgram};
use rwlog_sorts::{
    sort_automata::{CheckError, Shape},
    sort_decision::Declaration,
    sort_input::{self, InputError},
    sort_mutual_automata::DeclarationColumn,
    sort_regular_automata::{self, DefaultColumn},
    sort_wellformed,
    tree_automata::{self, SymbolRow, TableError},
    tree_cardinality::{self, Grade, Production, StateWitness},
    tree_cardinality_synth,
};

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

    fn name_lookup_work(&self, name: Option<u32>) -> usize {
        match name {
            None => 0,
            Some(name) => match self.first_name.lookup(&name) {
                Some(index) => index + 1,
                None => self.declarations.len(),
            },
        }
    }

    fn charge_transitions(
        &self,
        states: &[SortState],
        pairs: usize,
        work: &mut Work,
    ) -> Result<(), ValidationError> {
        let width = states.len();
        // Both checking passes visit every column. Only a true left flag
        // can trigger a lookup for the next child sort.
        work.product(&[2, pairs])?;
        work.product(&[2, pairs, self.declarations.len()])?;
        work.product(&[pairs, self.case_count])?;
        work.product(&[width, self.declarations.len()])?;
        work.product(&[width, self.case_count])?;
        for state in states {
            let mut flag = 0;
            for (index, declaration) in self.declarations.iter().enumerate() {
                for case in &declaration.cases {
                    if state.passed[flag] {
                        let child = child_requirement(&case.children, state.arity);
                        work.product(&[width, self.name_lookup_work(child)])?;
                    }
                    flag += 1;
                }
                if state.uniform[index] {
                    let child = declaration.default.as_ref().and_then(|row| row.child_sort);
                    work.product(&[width, self.name_lookup_work(child)])?;
                }
            }
        }
        Ok(())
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

#[derive(Clone, PartialEq, Eq, Hash)]
pub(crate) struct SortState {
    root: usize,
    arity: usize,
    passed: Vec<bool>,
    uniform: Vec<bool>,
}

struct ReachableTable<I> {
    states: Vec<SortState>,
    membership: Vec<usize>,
    members: Vec<Vec<bool>>,
    member_indices: HashMap<Vec<bool>, usize>,
    transitions: HashMap<(usize, usize), usize>,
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
        let member = match self.member_indices.entry(source.members(&state)) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let member = self.members.len();
                self.members.push(entry.key().clone());
                entry.insert(member);
                member
            }
        };
        self.membership.push(member);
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
        let member = self.membership[right];
        let key = (left, member);
        let target = match self.transitions.get(&key) {
            Some(&target) => target,
            None => {
                work.spend(source.case_count)?;
                work.spend(source.declarations.len())?;
                let state = source.apply(&self.states[left], &self.members[member]);
                let target = self.insert(
                    state,
                    Production::Application(left, right),
                    source,
                    cap,
                    work,
                )?;
                self.transitions.insert(key, target);
                target
            }
        };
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
            membership: Vec::new(),
            members: Vec::new(),
            member_indices: HashMap::new(),
            transitions: HashMap::new(),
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
            member.push(self.members[self.membership[state]][index]);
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

fn checked_sort_error(error: CheckError) -> ValidationError {
    match error {
        CheckError::Capacity => ValidationError::SortBudgetExceeded,
        CheckError::InvalidTable | CheckError::UnsupportedSource => {
            ValidationError::SortCertificateRejected
        }
    }
}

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
) -> Result<AdmittedSource, ValidationError> {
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
        .finish(Some((witness, limits)))
        .map_err(sort_startup_error)
}

fn charge_sort_check<M: ValidationMap<u32>>(
    source: &SortSource<'_, M>,
    states: &[SortState],
    pairs: usize,
    work: &mut Work,
) -> Result<(usize, usize), ValidationError> {
    let width = states.len();
    let sort_count = source.declarations.len();
    let sweeps = width
        .checked_add(1)
        .ok_or(ValidationError::SortBudgetExceeded)?;
    let triples = pairs
        .checked_mul(width)
        .ok_or(ValidationError::SortBudgetExceeded)?;
    source.charge_transitions(states, pairs, work)?;
    work.product(&[2, width, source.case_count])?;
    work.product(&[2, width, source.exclusion_count])?;
    work.product(&[2, width, sort_count])?;
    // Index each pair once, process each indexed child occurrence once, and
    // reserve the native and extracted cardinality checks.
    work.product(&[8, pairs])?;
    work.product(&[5, source.roots.len()])?;
    work.product(&[8, width])?;
    work.spend(width)?;
    Ok((sweeps, triples))
}

fn charge_sort_cover<M: ValidationMap<u32>>(
    source: &SortSource<'_, M>,
    columns: &[DeclarationColumn],
    witnesses: &[StateWitness],
    pairs: usize,
    triples: usize,
    work: &mut Work,
) -> Result<(), ValidationError> {
    let width = witnesses.len();
    let sorts = columns.len();
    work.spend(pairs)?;
    let first_is_infinite = witnesses
        .first()
        .is_some_and(|row| matches!(row.grade, Grade::Infinite));
    let extra_visits = if first_is_infinite {
        // Count productive members once per column, then charge first
        // candidate lookups according to their short-circuit conditions.
        work.product(&[sorts, width])?;
        let counts: Vec<_> = columns
            .iter()
            .map(|column| cover_members(column, witnesses))
            .collect();
        work.spend(pairs)?;
        work.product(&[pairs, sorts])?;
        let mut misses = 0usize;
        for declaration in source.declarations {
            let index = source
                .first_name
                .lookup(&declaration.name)
                .ok_or(ValidationError::SortCertificateRejected)?;
            let prefix = index + 1;
            let (productive, singletons) = counts[index];
            // The checker skips singleton diagonals before looking for a cover.
            let shared = productive * productive - singletons;
            work.product(&[pairs, prefix])?;
            work.product(&[width, productive, prefix])?;
            work.product(&[shared, prefix])?;
            if !columns[index].member[0] {
                misses = misses.saturating_add(shared);
            }
        }
        (width - 1) * misses.min(pairs)
    } else {
        triples
    };
    work.spend(extra_visits)?;
    work.product(&[extra_visits, sorts])?;
    work.product(&[3, extra_visits, sorts, sorts])
}

fn cover_members(column: &DeclarationColumn, witnesses: &[StateWitness]) -> (usize, usize) {
    let mut productive = 0;
    let mut singletons = 0;
    for (&member, row) in column.member.iter().zip(witnesses) {
        if member {
            match row.grade {
                Grade::Empty => (),
                Grade::One => {
                    productive += 1;
                    singletons += 1;
                }
                _ => productive += 1,
            }
        }
    }
    (productive, singletons)
}

fn sort_witness<M: ValidationMap<u32>, I: ValidationMap<SortState>>(
    source: &SortSource<'_, M>,
    max_states: usize,
    work: &mut Work,
) -> Result<(sort_wellformed::OwnedCertificate, sort_wellformed::Limits), ValidationError> {
    let table = ReachableTable::<I>::discover(source, max_states, work)?;
    let width = table.states.len();
    let pairs = table.shells.len();
    let sort_count = source.declarations.len();
    let (sweeps, triples) = charge_sort_check(source, &table.states, pairs, work)?;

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
    charge_sort_cover(source, &columns, &witnesses, pairs, triples, work)?;
    Ok((
        sort_wellformed::OwnedCertificate {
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
