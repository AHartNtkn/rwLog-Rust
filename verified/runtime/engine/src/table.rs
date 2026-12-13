//! Resumable delta propagation over keyed relational demands.

use rwlog_certificate::family_spans::{residual_disequality, Operand, SpanWork, SpanWorkStep};
use rwlog_certificate::ground::{Scope, Seed};
use rwlog_certificate::machine::{Binary, Input, Row as SpanRow};
use rwlog_certificate::sort_reduction::{ReductionStep, RowSortReduction};
use rwlog_certificate::source::{Instruction, Window, APPLICATION, SYMBOL};
use rwlog_certificate::table::{
    restricted_seed, sequence_pair, sequence_reverse, DemandKey, DemandRows, Endpoint,
    EndpointGuards, Fact, PatternPair, PatternPort, PatternStep, Product, ProjectedSeedStep,
    ProjectedSeedWork, Reason, Row, RowValue, SeedClash, SeedConflict, SortProbe, SortProbeStep,
    TableArena, TableClaim,
};
use rwlog_term::Node;
use std::collections::{btree_map::Entry, BTreeMap, HashMap, HashSet, VecDeque};
use std::num::NonZeroUsize;
use std::ops::Bound::{Excluded, Unbounded};

// Small queries normally reach exact closure before a preview pays for itself.
const FIRST_PREVIEW_FACTS: usize = 128;

type ProductKey = (bool, RowValue, RowValue);

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Head {
    Variable,
    Symbol(usize),
    Application(Option<usize>),
}

impl Head {
    fn compatible(self, other: Self) -> bool {
        match (self, other) {
            (Self::Variable, _) | (_, Self::Variable) => true,
            (Self::Application(None), Self::Application(_))
            | (Self::Application(_), Self::Application(None)) => true,
            _ => self == other,
        }
    }
}

#[derive(Default)]
struct Demand {
    facts: BTreeMap<RowValue, usize>,
    consumers: Vec<Consumer>,
    all: Buckets,
    spans: Buckets,
    clash: Option<Box<DemandClash>>,
}

#[derive(Default)]
struct Buckets {
    order: Vec<usize>,
    left: ColumnBuckets,
    right: ColumnBuckets,
}

#[derive(Default)]
struct ColumnBuckets {
    by_head: BTreeMap<Head, Vec<usize>>,
    applications: Vec<usize>,
}

impl ColumnBuckets {
    fn insert(&mut self, head: Head, fact: usize) {
        self.by_head.entry(head).or_default().push(fact);
        if let Head::Application(_) = head {
            self.applications.push(fact);
        }
    }

    fn bucket<'a>(&'a self, order: &'a [usize], head: Head, select: usize) -> Option<&'a [usize]> {
        let exact = |head| self.by_head.get(&head).map_or(&[][..], Vec::as_slice);
        match (head, select) {
            (Head::Variable, 0) => Some(order),
            (Head::Application(None), 0) => Some(&self.applications),
            (Head::Application(Some(_)), 1) => Some(exact(Head::Application(None))),
            (Head::Symbol(_) | Head::Application(Some(_)), 0) => Some(exact(head)),
            (Head::Application(Some(_)), 2) | (Head::Application(None) | Head::Symbol(_), 1) => {
                Some(exact(Head::Variable))
            }
            _ => None,
        }
    }
}

impl Buckets {
    fn insert(&mut self, (left, right): (Head, Head), fact: usize) {
        self.order.push(fact);
        self.left.insert(left, fact);
        self.right.insert(right, fact);
    }

    fn bucket(&self, head: Head, right: bool, select: usize) -> Option<&[usize]> {
        let column = if right { &self.right } else { &self.left };
        column.bucket(&self.order, head, select)
    }

    fn prefer_right(&self, (left, right): (Head, Head)) -> bool {
        let size = |head, column| {
            (0..3)
                .filter_map(|select| self.bucket(head, column, select))
                .map(<[usize]>::len)
                .sum::<usize>()
        };
        size(right, true) < size(left, false)
    }
}

#[derive(Clone, Copy)]
struct Consumer {
    demand: DemandKey,
    route: Route,
}

#[derive(Clone, Copy)]
enum Route {
    Copy {
        converse: bool,
    },
    Meet {
        opposite: DemandKey,
        from_right: bool,
    },
    SequenceOuter {
        inner: usize,
        reverse: bool,
    },
    SequenceInner {
        outer_fact: usize,
        reverse: bool,
    },
}

struct SpanPublication {
    demand: DemandKey,
    row: SpanRow,
    reason: Reason,
    product: Option<ProductKey>,
    guard_prefix: usize,
}

enum Work {
    Open(DemandKey),
    Clash(ClashWork),
    ReadClash(Box<ClashReadback>),
    MeetBucket {
        fact: usize,
        consumer: Consumer,
        source: DemandKey,
        right: bool,
        bucket: usize,
        position: usize,
    },
    Span {
        demand: DemandKey,
        work: SpanWork,
        reason: Reason,
        product: Option<ProductKey>,
        first_node: usize,
    },
    InternSpan {
        publication: SpanPublication,
        first_node: usize,
        end_node: usize,
        next_guard: usize,
    },
    ReduceSpan {
        publication: SpanPublication,
        reduction: Box<RowSortReduction>,
    },
    ProbeProjectedSeed {
        publication: SpanPublication,
        work: Box<ProjectedSeedWork>,
    },
    Deliver {
        fact: usize,
        next: usize,
        end: usize,
    },
    Replay {
        source: DemandKey,
        consumer: Consumer,
        next: usize,
        end: usize,
    },
}

type PathId = Option<NonZeroUsize>;

struct PathLink {
    parent: PathId,
    argument: bool,
}

struct PatternVisit {
    pair: PatternPair,
    path: PathId,
}

enum PatternAction {
    Compare(PatternVisit),
    Descend(PathId, PatternPair, PatternPair),
}

enum ClashStep {
    Pending,
    Found(FoundClash),
    Absent,
}

struct FoundClash {
    right: bool,
    path: PathId,
    other_path: PathId,
    reason: ClashReason,
}

struct DemandClash {
    right: bool,
    path: Vec<bool>,
    other_path: Vec<bool>,
    reason: ClashReason,
}

#[derive(Clone, Copy)]
enum ClashReason {
    Constructor,
    Sort(GuardCandidate),
    SharedSort(GuardCandidate),
}

#[derive(Default)]
struct PathReadback {
    next: PathId,
    reversed: Vec<bool>,
}

impl PathReadback {
    fn advance(&mut self, links: &[PathLink]) -> bool {
        let Some(index) = self.next else { return false };
        let link = &links[index.get() - 1];
        self.reversed.push(link.argument);
        self.next = link.parent;
        true
    }
}

struct ClashReadback {
    demand: DemandKey,
    right: bool,
    reason: ClashReason,
    links: Vec<PathLink>,
    path: PathReadback,
    other_path: PathReadback,
}

impl ClashReadback {
    fn new(demand: DemandKey, found: FoundClash, links: Vec<PathLink>) -> Self {
        let path = PathReadback {
            next: found.path,
            ..PathReadback::default()
        };
        let other_path = PathReadback {
            next: found.other_path,
            ..PathReadback::default()
        };
        Self {
            demand,
            right: found.right,
            reason: found.reason,
            links,
            path,
            other_path,
        }
    }

    fn advance(&mut self) -> bool {
        self.path.advance(&self.links) || self.other_path.advance(&self.links)
    }
}

struct ClashWork {
    demand: DemandKey,
    seed: Seed,
    right: bool,
    next_side: Option<PatternPair>,
    pending: Vec<PatternAction>,
    paths: Vec<PathLink>,
    // Projected rows can share nodes while imposing different guard requirements.
    seen: HashSet<(bool, PatternPair)>,
    guards: Option<Box<ClashGuards>>,
}

impl ClashWork {
    fn new(input: &Input, arena: &TableArena, demand: DemandKey, seed: Seed) -> Option<Self> {
        let left = PatternPair::new(input, Some(arena), demand, false);
        let right = PatternPair::new(input, Some(arena), demand, true);
        let bounds = [
            BoundGuards::new(arena, demand, false),
            BoundGuards::new(arena, demand, true),
        ];
        let shared = left.is_some()
            && right.is_some()
            && matches!(
                (&bounds[0], &bounds[1]),
                (
                    BoundGuards::Projected(_),
                    BoundGuards::Projected(_) | BoundGuards::Ground
                ) | (BoundGuards::Ground, BoundGuards::Projected(_))
            );
        let (left, right) = if shared {
            (left, right)
        } else {
            (left.filter(Self::distinct), right.filter(Self::distinct))
        };
        // The certificate starts with a projected guard, including in a mixed demand.
        let first_on_right = left.is_none() || shared && matches!(bounds[0], BoundGuards::Ground);
        let (first, next_side) = if first_on_right {
            (right?, left)
        } else {
            (left?, right)
        };
        let source =
            EndpointGuards::source(input, demand, first_on_right).and_then(GuardIndex::new);
        let guards = (source.is_some() || shared).then(|| {
            Box::new(ClashGuards {
                source,
                bounds,
                shared: shared.then(|| SharedGuards::new(first_on_right)),
                current: None,
            })
        });
        Some(Self {
            demand,
            seed,
            right: first_on_right,
            next_side,
            pending: vec![PatternAction::Compare(PatternVisit {
                pair: first,
                path: None,
            })],
            paths: Vec::new(),
            seen: HashSet::new(),
            guards,
        })
    }

    fn distinct(pair: &PatternPair) -> bool {
        pair.bound != PatternPort::Source(pair.source)
    }

    fn child(&mut self, pair: PatternPair, parent: PathId, argument: bool) -> PatternAction {
        let path = NonZeroUsize::new(self.paths.len() + 1);
        self.paths.push(PathLink { parent, argument });
        PatternAction::Compare(PatternVisit { pair, path })
    }

    fn descend(&mut self, parent: PathId, function: PatternPair, argument: PatternPair) {
        let function = self.child(function, parent, false);
        let argument = self.child(argument, parent, true);
        self.pending.extend([argument, function]);
    }

    fn step(&mut self, scope: Scope<'_>, arena: &TableArena) -> ClashStep {
        if let Some(guards) = &mut self.guards {
            match guards.step(scope, arena, self.demand, self.right) {
                ClashStep::Absent => (),
                step => return step,
            }
        }

        match self.pending.pop() {
            Some(PatternAction::Compare(visit)) => {
                let keep_identical = self
                    .guards
                    .as_ref()
                    .is_some_and(|guards| guards.shared.is_some());
                if (Self::distinct(&visit.pair) || keep_identical)
                    && self.seen.insert((self.right, visit.pair))
                {
                    let step = visit.pair.compare(scope.input, Some(arena));
                    if matches!(step, PatternStep::Clash) {
                        return ClashStep::Found(FoundClash {
                            right: self.right,
                            path: visit.path,
                            other_path: None,
                            reason: ClashReason::Constructor,
                        });
                    }
                    let probing = self
                        .guards
                        .as_mut()
                        .is_some_and(|guards| guards.begin_pair(&visit, self.right));
                    if let PatternStep::Branch(function, argument) = step {
                        if probing {
                            self.pending
                                .push(PatternAction::Descend(visit.path, function, argument));
                        } else {
                            self.descend(visit.path, function, argument);
                        }
                    }
                }
            }
            Some(PatternAction::Descend(path, function, argument)) => {
                self.descend(path, function, argument)
            }
            None => match self.next_side.take() {
                Some(pair) => {
                    self.right = !self.right;
                    self.pending
                        .push(PatternAction::Compare(PatternVisit { pair, path: None }));
                }
                None => return ClashStep::Absent,
            },
        }
        ClashStep::Pending
    }
}

#[derive(Clone, Copy)]
struct GuardCandidate {
    source_guard: usize,
    bound_guard: Option<usize>,
}

struct GuardIndex {
    endpoint: EndpointGuards,
    next: usize,
    columns: HashSet<(usize, usize)>,
    subjects: HashMap<usize, GuardBucket>,
    // Shared storage lets a spent cursor drop its index without freeing a list per subject.
    offsets: Vec<GuardOffset>,
}

struct GuardBucket {
    first: usize,
    last: usize,
}

struct GuardOffset {
    offset: usize,
    next: Option<usize>,
}

impl GuardIndex {
    fn new(endpoint: EndpointGuards) -> Option<Self> {
        if endpoint.window.first >= endpoint.window.end {
            return None;
        }
        Some(Self {
            endpoint,
            next: 0,
            columns: HashSet::new(),
            subjects: HashMap::new(),
            offsets: Vec::new(),
        })
    }

    fn unread(&self) -> bool {
        self.next < self.endpoint.window.end - self.endpoint.window.first
    }

    fn next_offset(&mut self) -> Option<usize> {
        if !self.unread() {
            return None;
        }
        let offset = self.next;
        self.next += 1;
        Some(offset)
    }

    fn insert(&mut self, offset: usize, requirement: Option<(usize, usize)>) {
        if let Some((subject, column)) = requirement {
            if self.columns.insert((subject, column)) {
                let position = self.offsets.len();
                self.offsets.push(GuardOffset { offset, next: None });
                if let Some(bucket) = self.subjects.get_mut(&subject) {
                    self.offsets[bucket.last].next = Some(position);
                    bucket.last = position;
                } else {
                    self.subjects.insert(
                        subject,
                        GuardBucket {
                            first: position,
                            last: position,
                        },
                    );
                }
            }
        }
    }

    fn first(&self, subject: usize) -> Option<usize> {
        self.subjects.get(&subject).map(|bucket| bucket.first)
    }

    fn may_have(&self, subject: usize) -> bool {
        self.unread() || self.subjects.contains_key(&subject)
    }
}

enum BoundGuards {
    None,
    Ground,
    Projected(GuardIndex),
}

impl BoundGuards {
    fn new(arena: &TableArena, demand: DemandKey, right: bool) -> Self {
        match if right { demand.right } else { demand.left } {
            Some(Endpoint::Ground(_)) => Self::Ground,
            Some(Endpoint::Projected(_, _)) => EndpointGuards::projected(arena, demand, right)
                .and_then(GuardIndex::new)
                .map_or(Self::None, Self::Projected),
            None => Self::None,
        }
    }

    fn may_have(&self, port: PatternPort) -> bool {
        match (self, port) {
            (Self::Ground, PatternPort::Source(_)) => true,
            (Self::Projected(index), PatternPort::Arena(subject)) => index.may_have(subject),
            _ => false,
        }
    }

    fn subject(&self, port: PatternPort) -> Option<GuardSubject<'_>> {
        match (self, port) {
            (Self::Projected(index), PatternPort::Arena(subject)) => Some((index, subject)),
            _ => None,
        }
    }
}

type GuardSubject<'a> = (&'a GuardIndex, usize);

#[derive(Default)]
struct GuardProbe {
    cursor: Option<GuardPairCursor>,
    probe: Option<(SortProbe, GuardCandidate)>,
}

struct GuardPairCursor {
    next_source: Option<usize>,
    next_bound: Option<usize>,
    first_bound: Option<usize>,
}

enum GuardStep {
    Pending,
    Found(GuardCandidate),
    Absent,
}

impl GuardProbe {
    fn next(
        &mut self,
        first: GuardSubject<'_>,
        second: Option<GuardSubject<'_>>,
    ) -> Option<GuardCandidate> {
        let cursor = self.cursor.get_or_insert_with(|| {
            let first_bound = second.and_then(|(index, subject)| index.first(subject));
            GuardPairCursor {
                next_source: first.0.first(first.1),
                next_bound: first_bound,
                first_bound,
            }
        });
        let source = first.0.offsets.get(cursor.next_source?)?;
        let bound_guard = if let Some((projected, _)) = second {
            let bound = projected.offsets.get(cursor.next_bound?)?;
            cursor.next_bound = bound.next;
            if cursor.next_bound.is_none() {
                cursor.next_bound = cursor.first_bound;
                cursor.next_source = source.next;
            }
            Some(bound.offset)
        } else {
            cursor.next_source = source.next;
            None
        };
        Some(GuardCandidate {
            source_guard: source.offset,
            bound_guard,
        })
    }

    fn step(
        &mut self,
        scope: Scope<'_>,
        first: GuardSubject<'_>,
        second: Option<GuardSubject<'_>>,
        start: impl FnOnce(GuardCandidate) -> Option<SortProbe>,
    ) -> GuardStep {
        if let Some((probe, candidate)) = self.probe.take() {
            return match probe.step(scope) {
                SortProbeStep::Pending(probe) => {
                    self.probe = Some((probe, candidate));
                    GuardStep::Pending
                }
                SortProbeStep::Refuted => GuardStep::Found(candidate),
                SortProbeStep::Possible => GuardStep::Pending,
            };
        }
        let Some(candidate) = self.next(first, second) else {
            return GuardStep::Absent;
        };
        self.probe = start(candidate).map(|probe| (probe, candidate));
        GuardStep::Pending
    }
}

struct SharedGuards {
    first_right: bool,
    subjects: HashMap<usize, usize>,
    occurrences: Vec<GuardOccurrence>,
}

struct GuardOccurrence {
    pair: PatternPair,
    path: PathId,
    next: Option<usize>,
}

impl SharedGuards {
    fn new(first_right: bool) -> Self {
        Self {
            first_right,
            subjects: HashMap::new(),
            occurrences: Vec::new(),
        }
    }

    fn record(&mut self, pair: PatternPair, path: PathId) {
        let next = self.subjects.insert(pair.source, self.occurrences.len());
        self.occurrences.push(GuardOccurrence { pair, path, next });
    }
}

enum SharedScan {
    Record,
    Compare { at: usize, probe: GuardProbe },
}

struct ActiveGuards {
    pair: PatternPair,
    path: PathId,
    local: Option<GuardProbe>,
    shared: Option<SharedScan>,
}

struct ClashGuards {
    source: Option<GuardIndex>,
    bounds: [BoundGuards; 2],
    shared: Option<SharedGuards>,
    current: Option<ActiveGuards>,
}

impl ClashGuards {
    fn begin_pair(&mut self, visit: &PatternVisit, right: bool) -> bool {
        let pair = visit.pair;
        if !self.bounds[usize::from(right)].may_have(pair.bound) {
            return false;
        }
        let local = (ClashWork::distinct(&pair)
            && self
                .source
                .as_ref()
                .is_some_and(|source| source.may_have(pair.source)))
        .then(GuardProbe::default);
        let shared = self.shared.as_ref().and_then(|shared| {
            if right == shared.first_right {
                Some(SharedScan::Record)
            } else {
                shared
                    .subjects
                    .get(&pair.source)
                    .map(|&at| SharedScan::Compare {
                        at,
                        probe: GuardProbe::default(),
                    })
            }
        });
        if local.is_none() && shared.is_none() {
            return false;
        }
        self.current = Some(ActiveGuards {
            pair,
            path: visit.path,
            local,
            shared,
        });
        true
    }

    fn step(
        &mut self,
        scope: Scope<'_>,
        arena: &TableArena,
        demand: DemandKey,
        right: bool,
    ) -> ClashStep {
        let Some(current) = &mut self.current else {
            return ClashStep::Absent;
        };
        if current.local.is_some() {
            let source = self.source.as_mut().expect("local check has source guards");
            if let Some(offset) = source.next_offset() {
                source.insert(offset, source.endpoint.source_requirement(scope, offset));
                return ClashStep::Pending;
            }
            if source.first(current.pair.source).is_none() {
                current.local = None;
            }
        }
        let bound = &mut self.bounds[usize::from(right)];
        if current.local.is_some() || current.shared.is_some() {
            if let BoundGuards::Projected(projected) = bound {
                if let Some(offset) = projected.next_offset() {
                    projected.insert(
                        offset,
                        projected
                            .endpoint
                            .projected_requirement(scope, arena, offset),
                    );
                    return ClashStep::Pending;
                }
            }
        }
        let second = self.bounds[usize::from(right)].subject(current.pair.bound);
        if second.is_some_and(|(index, subject)| index.first(subject).is_none()) {
            self.current = None;
            return ClashStep::Absent;
        }
        if let Some(local) = &mut current.local {
            let source = self.source.as_ref().expect("local check has source guards");
            match local.step(scope, (source, current.pair.source), second, |candidate| {
                SortProbe::new(
                    scope,
                    Some(arena),
                    demand,
                    right,
                    current.pair,
                    candidate.source_guard,
                    candidate.bound_guard,
                )
            }) {
                GuardStep::Pending => return ClashStep::Pending,
                GuardStep::Found(candidate) => {
                    return ClashStep::Found(FoundClash {
                        right,
                        path: current.path,
                        other_path: None,
                        reason: ClashReason::Sort(candidate),
                    })
                }
                GuardStep::Absent => current.local = None,
            }
        }
        if let (Some(shared), Some(scan)) = (&mut self.shared, &mut current.shared) {
            match scan {
                SharedScan::Record => {
                    shared.record(current.pair, current.path);
                    self.current = None;
                    return ClashStep::Pending;
                }
                SharedScan::Compare { at, probe } => {
                    let occurrence = &shared.occurrences[*at];
                    let first = self.bounds[usize::from(shared.first_right)]
                        .subject(occurrence.pair.bound)
                        .expect("recorded occurrence has a projected guard");
                    match probe.step(scope, first, second, |candidate| {
                        SortProbe::shared(
                            scope,
                            Some(arena),
                            demand,
                            shared.first_right,
                            occurrence.pair,
                            current.pair,
                            candidate.source_guard,
                            candidate.bound_guard,
                        )
                    }) {
                        GuardStep::Pending => return ClashStep::Pending,
                        GuardStep::Found(candidate) => {
                            return ClashStep::Found(FoundClash {
                                right: shared.first_right,
                                path: occurrence.path,
                                other_path: current.path,
                                reason: ClashReason::SharedSort(candidate),
                            })
                        }
                        GuardStep::Absent => {
                            if let Some(next) = occurrence.next {
                                *at = next;
                                *probe = GuardProbe::default();
                                return ClashStep::Pending;
                            }
                        }
                    }
                }
            }
        }
        self.current = None;
        ClashStep::Absent
    }
}

struct Request {
    first_fact: usize,
    partial_root: Option<DemandKey>,
    offered_facts: usize,
    offered_alternative: bool,
    preview: Option<Preview>,
    blocked: bool,
    symbolic_products: bool,
    opened: BTreeMap<DemandKey, Demand>,
    work: VecDeque<Work>,
}

impl Request {
    fn demand(&mut self, key: DemandKey) -> &mut Demand {
        match self.opened.entry(key) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(entry) => {
                self.work.push_back(Work::Open(key));
                entry.insert(Demand::default())
            }
        }
    }
}

pub(crate) enum Progress {
    Pending,
    Preview(TableClaim, bool),
    Closed,
    Blocked(Option<TableExport>),
}

#[derive(Eq, Hash, PartialEq)]
struct SpanIdentity {
    left: usize,
    right: usize,
    guards: usize,
    width: usize,
    visible_width: usize,
}

struct SpanStore {
    arena: TableArena,
    by_span: HashMap<SpanIdentity, usize>,
    by_guard_prefix: HashMap<(usize, usize), usize>,
    by_term: HashMap<Node, usize>,
    representatives: Vec<usize>,
    heads: Vec<Head>,
}

impl SpanStore {
    fn new() -> Self {
        Self {
            arena: empty_arena(),
            by_span: HashMap::new(),
            by_guard_prefix: HashMap::new(),
            by_term: HashMap::new(),
            representatives: Vec::new(),
            heads: Vec::new(),
        }
    }

    fn step(&mut self, input: &Input, work: SpanWork) -> SpanWorkStep {
        let result = work.step(input, &mut self.arena.nodes, &mut self.arena.guards);
        self.index_new_node();
        result
    }

    fn operand(&self, value: RowValue) -> Option<Operand> {
        match value {
            RowValue::Ground((left, right)) => Some(Operand::Ground(left, right)),
            RowValue::Span(id, reverse) => {
                let row = *self.arena.spans.get(id)?;
                let oriented = if reverse {
                    SpanRow {
                        left: row.right,
                        right: row.left,
                        ..row
                    }
                } else {
                    row
                };
                Some(Operand::Scoped(oriented))
            }
        }
    }

    fn projected_operand(&self, key: DemandKey, right: bool) -> Option<Option<Operand>> {
        match key.seed_projection(right) {
            None => Some(None),
            Some(projection) => self.operand(projection.operand()).map(Some),
        }
    }

    fn heads(&self, input: &Input, value: RowValue) -> Option<(Head, Head)> {
        match self.operand(value)? {
            Operand::Ground(left, right) => {
                let head = |id| match *input.terms.get(id)? {
                    (SYMBOL, code, _) => Some(Head::Symbol(code)),
                    (APPLICATION, function, _) => {
                        let name = match *input.terms.get(function)? {
                            (SYMBOL, code, _) => Some(code),
                            _ => None,
                        };
                        Some(Head::Application(name))
                    }
                    _ => None,
                };
                Some((head(left)?, head(right)?))
            }
            Operand::Scoped(row) => Some((*self.heads.get(row.left)?, *self.heads.get(row.right)?)),
        }
    }

    fn index_new_node(&mut self) {
        let next = self.representatives.len();
        if let Some(&node) = self.arena.nodes.get(next) {
            let descriptor = canonical_node(&self.representatives, node);
            let representative = *self.by_term.entry(descriptor).or_insert(next);
            self.representatives.push(representative);
            let head = match descriptor {
                Node::Var(_) => Head::Variable,
                Node::Sym(code) => Head::Symbol(code),
                Node::App(function, _) => Head::Application(match self.heads[function] {
                    Head::Symbol(code) => Some(code),
                    Head::Application(code) => code,
                    Head::Variable => None,
                }),
            };
            self.heads.push(head);
        }
    }

    fn extend_guard_prefix(&mut self, prefix: usize, index: usize) -> Option<usize> {
        let shape = self.representatives[*self.arena.guards.get(index)?];
        let next = self.by_guard_prefix.len().checked_add(1)?;
        Some(*self.by_guard_prefix.entry((prefix, shape)).or_insert(next))
    }

    fn residual_refutes(&self, input: &Input, guard_index: usize) -> bool {
        let Some(&guard) = self.arena.guards.get(guard_index) else {
            return false;
        };
        let Some((left, right)) = residual_disequality(input, &self.arena.nodes, guard) else {
            return false;
        };
        matches!(
            (self.representatives.get(left), self.representatives.get(right)),
            (Some(left), Some(right)) if left == right
        )
    }

    fn store(&mut self, row: SpanRow, guards: usize) -> RowValue {
        let identity = SpanIdentity {
            left: self.representatives[row.left],
            right: self.representatives[row.right],
            guards,
            width: row.width,
            visible_width: row.visible_width,
        };
        let next = self.arena.spans.len();
        let stored = *self.by_span.entry(identity).or_insert_with(|| {
            self.arena.spans.push(row);
            next
        });
        RowValue::Span(stored, false)
    }
}

fn canonical_node(representatives: &[usize], node: Node) -> Node {
    match node {
        Node::App(left, right) => Node::App(representatives[left], representatives[right]),
        _ => node,
    }
}

fn canonical_span(representatives: &[usize], row: SpanRow) -> SpanRow {
    SpanRow {
        left: representatives[row.left],
        right: representatives[row.right],
        ..row
    }
}

fn empty_arena() -> TableArena {
    TableArena {
        nodes: Vec::new(),
        guards: Vec::new(),
        spans: Vec::new(),
    }
}

pub(crate) struct Saturation {
    closed: BTreeMap<DemandKey, Demand>,
    facts: Vec<Fact>,
    current: Option<Request>,
    spans: SpanStore,
    products: BTreeMap<ProductKey, usize>,
}

impl Saturation {
    pub(crate) fn new() -> Self {
        Self {
            closed: BTreeMap::new(),
            facts: Vec::new(),
            current: None,
            spans: SpanStore::new(),
            products: BTreeMap::new(),
        }
    }

    pub(crate) fn contains_demand(&self, key: DemandKey) -> bool {
        self.closed.contains_key(&key)
    }

    pub(crate) fn is_empty(&self, key: DemandKey) -> bool {
        self.closed
            .get(&key)
            .is_some_and(|table| table.facts.is_empty())
    }

    pub(crate) fn request(&mut self, key: DemandKey, publish_partial: bool) -> Option<()> {
        if self.current.is_some() || (publish_partial && !self.closed.is_empty()) {
            return None;
        }
        let mut request = Request {
            first_fact: self.facts.len(),
            partial_root: publish_partial.then_some(key),
            offered_facts: 0,
            offered_alternative: false,
            preview: None,
            blocked: false,
            symbolic_products: false,
            opened: BTreeMap::new(),
            work: VecDeque::new(),
        };
        if !self.contains_demand(key) {
            request.demand(key);
        }
        self.current = Some(request);
        Some(())
    }

    /// Service one activation, delivery, snapshot step, or seal. A blocked
    /// leaf leaves the positive work queue live and prevents exact closure.
    pub(crate) fn tick(&mut self, scope: Scope<'_>) -> Option<Progress> {
        let mut request = self.current.take()?;
        if let Some(preview) = &mut request.preview {
            let rows = &request.opened.get(&preview.root)?.facts;
            let progress = match preview.tick(&self.facts, rows, &self.spans) {
                Some(snapshot) => {
                    let alternative = (request.blocked || request.symbolic_products)
                        && !request.offered_alternative;
                    request.offered_facts = preview.fact_end;
                    request.offered_alternative |= alternative;
                    request.preview = None;
                    Progress::Preview(snapshot, alternative)
                }
                None => Progress::Pending,
            };
            self.current = Some(request);
            return Some(progress);
        }
        if let Some(work) = request.work.pop_front() {
            if self.service(&mut request, scope, work).is_none() {
                self.facts.truncate(request.first_fact);
                return None;
            }
            if !request.work.is_empty() {
                request.preview = self.begin_preview(&request);
            }
        } else if request.blocked {
            let partial = self.partial(&mut request);
            self.facts.truncate(request.first_fact);
            return Some(Progress::Blocked(partial));
        } else if let Some((key, mut demand)) = request.opened.pop_first() {
            // Once the queue drains, every remaining table is closed. Move
            // one per credit and discard its now-settled consumer list.
            demand.consumers = Vec::new();
            self.closed.insert(key, demand);
        } else {
            return Some(Progress::Closed);
        }
        self.current = Some(request);
        Some(Progress::Pending)
    }

    fn begin_preview(&self, request: &Request) -> Option<Preview> {
        let root = request.partial_root?;
        let fact_end = self.facts.len();
        // Doubling pays for copying and checking all supporting facts again.
        let first_blocked_preview =
            (request.blocked || request.symbolic_products) && !request.offered_alternative;
        if !first_blocked_preview
            && fact_end < FIRST_PREVIEW_FACTS.max(request.offered_facts.saturating_mul(2))
        {
            return None;
        }
        let table = request.opened.get(&root)?;
        if *table.all.order.last()? < request.offered_facts {
            return None;
        }
        let first_new = table
            .all
            .order
            .partition_point(|&fact| fact < request.offered_facts);
        let new_rows = table.all.order.len() - first_new;
        Some(Preview {
            root,
            first_new_fact: request.offered_facts,
            fact_end,
            last_value: None,
            facts: Vec::with_capacity(fact_end),
            rows: Vec::with_capacity(new_rows),
            arena: ArenaExport::new(),
        })
    }

    fn partial(&mut self, request: &mut Request) -> Option<TableExport> {
        let root = request.partial_root?;
        let table = request.opened.remove(&root)?;
        if !table
            .all
            .order
            .last()
            .is_some_and(|&fact| fact >= request.offered_facts)
        {
            return None;
        }
        // The initial request owns all fact IDs. Keep the derivation arena
        // and stream only root rows added after the last preview.
        let store = std::mem::replace(&mut self.spans, SpanStore::new());
        Some(TableExport {
            demands: BTreeMap::new().into_iter(),
            facts: std::mem::take(&mut self.facts),
            current: Some((root, table.facts.into_iter(), Vec::new())),
            finished: Vec::new(),
            first_new_fact: request.offered_facts,
            source: store.arena,
            representatives: store.representatives,
            arena: ArenaExport::new(),
            remaining_products: BTreeMap::new().into_iter(),
            products: Vec::new(),
            current_clash: None,
            clashes: Vec::new(),
            clash_paths: Vec::new(),
        })
    }

    fn insert(
        &mut self,
        request: &mut Request,
        input: &Input,
        demand: DemandKey,
        value: RowValue,
        reason: Reason,
    ) -> Option<()> {
        let table = request.opened.get_mut(&demand)?;
        let Entry::Vacant(slot) = table.facts.entry(value) else {
            return Some(());
        };
        let heads = self.spans.heads(input, value)?;
        let fact = self.facts.len();
        slot.insert(fact);
        table.all.insert(heads, fact);
        if matches!(value, RowValue::Span(_, _)) {
            table.spans.insert(heads, fact);
        }
        self.facts.push(Fact {
            demand,
            value,
            reason,
        });
        let end = table.consumers.len();
        if end != 0 {
            request.work.push_back(Work::Deliver { fact, next: 0, end });
        }
        Some(())
    }

    fn subscribe(&self, request: &mut Request, source: DemandKey, consumer: Consumer) {
        let end = if let Some(table) = self.closed.get(&source) {
            table.all.order.len()
        } else {
            let table = request.demand(source);
            table.consumers.push(consumer);
            table.all.order.len()
        };
        // Earlier facts were queued with the earlier consumer count. Only
        // this continuation sends their frozen prefix to the new consumer.
        if end != 0 {
            request.work.push_back(Work::Replay {
                source,
                consumer,
                next: 0,
                end,
            });
        }
    }

    fn read_table<'a>(&'a self, request: &'a Request, key: DemandKey) -> Option<&'a Demand> {
        request.opened.get(&key).or_else(|| self.closed.get(&key))
    }

    fn publish_span(
        &mut self,
        request: &mut Request,
        input: &Input,
        publication: SpanPublication,
    ) -> Option<()> {
        let value = self.spans.store(publication.row, publication.guard_prefix);
        if let (Some(key), RowValue::Span(output, false)) = (publication.product, value) {
            self.products.insert(key, output);
        }
        self.insert(
            request,
            input,
            publication.demand,
            value,
            publication.reason,
        )
    }

    fn finish_span(
        &mut self,
        request: &mut Request,
        input: &Input,
        publication: SpanPublication,
    ) -> Option<()> {
        if let Reason::Leaf = publication.reason {
            let left = self.spans.projected_operand(publication.demand, false)?;
            let right = self.spans.projected_operand(publication.demand, true)?;
            if let Some(work) = ProjectedSeedWork::new(
                publication.row,
                left,
                right,
                self.spans.arena.nodes.len(),
                self.spans.arena.guards.len(),
            ) {
                request.work.push_front(Work::ProbeProjectedSeed {
                    publication,
                    work: Box::new(work),
                });
                return Some(());
            }
        }
        self.publish_span(request, input, publication)
    }

    fn seed(
        &mut self,
        request: &mut Request,
        input: &Input,
        key: DemandKey,
        seed: Seed,
    ) -> Option<()> {
        match seed {
            Seed::Pair(left, right) => self.insert(
                request,
                input,
                key,
                RowValue::Ground((left, right)),
                Reason::Leaf,
            ),
            Seed::Empty => Some(()),
            Seed::Unsupported => {
                let work = SpanWork::source(input, key.instruction, self.spans.arena.guards.len())?;
                request.work.push_front(Work::Span {
                    demand: key,
                    work,
                    reason: Reason::Leaf,
                    product: None,
                    first_node: self.spans.arena.nodes.len(),
                });
                Some(())
            }
        }
    }

    fn open(&mut self, request: &mut Request, scope: Scope<'_>, key: DemandKey) -> Option<()> {
        let copy = |converse| Consumer {
            demand: key,
            route: Route::Copy { converse },
        };
        match *scope.input.instructions.get(key.instruction)? {
            Instruction::Zero => (),
            Instruction::Span { .. } => {
                let arena = &self.spans.arena;
                let seed = restricted_seed(scope, Some(arena), key);
                if matches!(seed, Seed::Empty) {
                    return Some(());
                }
                if let Some(work) = ClashWork::new(scope.input, arena, key, seed) {
                    request.work.push_front(Work::Clash(work));
                } else {
                    self.seed(request, scope.input, key, seed)?;
                }
            }
            Instruction::Call { definition } => {
                let body = *scope.input.bodies.get(definition)?;
                self.subscribe(request, key.at(body), copy(false));
            }
            Instruction::Conv { body } => {
                self.subscribe(request, key.converse_at(body), copy(true))
            }
            Instruction::Or { left, right } => {
                self.subscribe(request, key.at(left), copy(false));
                self.subscribe(request, key.at(right), copy(false));
            }
            Instruction::And { left, right } => {
                let left = key.at(left);
                let right = key.at(right);
                self.subscribe(
                    request,
                    left,
                    Consumer {
                        demand: key,
                        route: Route::Meet {
                            opposite: right,
                            from_right: false,
                        },
                    },
                );
                self.subscribe(
                    request,
                    right,
                    Consumer {
                        demand: key,
                        route: Route::Meet {
                            opposite: left,
                            from_right: true,
                        },
                    },
                );
            }
            Instruction::Seq { left, right } => {
                let reverse = sequence_reverse(scope, key, left, right);
                let (outer, inner) = if reverse {
                    (right, left)
                } else {
                    (left, right)
                };
                self.subscribe(
                    request,
                    key.sequence_start(outer, reverse),
                    Consumer {
                        demand: key,
                        route: Route::SequenceOuter { inner, reverse },
                    },
                );
            }
        }
        Some(())
    }

    fn service(&mut self, request: &mut Request, scope: Scope<'_>, work: Work) -> Option<()> {
        match work {
            Work::Open(key) => self.open(request, scope, key),
            Work::Clash(mut work) => match work.step(scope, &self.spans.arena) {
                ClashStep::Pending => {
                    request.work.push_front(Work::Clash(work));
                    Some(())
                }
                ClashStep::Found(found) => {
                    request
                        .work
                        .push_front(Work::ReadClash(Box::new(ClashReadback::new(
                            work.demand,
                            found,
                            work.paths,
                        ))));
                    Some(())
                }
                ClashStep::Absent => self.seed(request, scope.input, work.demand, work.seed),
            },
            Work::ReadClash(mut work) => {
                if work.advance() {
                    request.work.push_front(Work::ReadClash(work));
                } else {
                    request.opened.get_mut(&work.demand)?.clash = Some(Box::new(DemandClash {
                        right: work.right,
                        path: work.path.reversed,
                        other_path: work.other_path.reversed,
                        reason: work.reason,
                    }));
                }
                Some(())
            }
            Work::MeetBucket {
                fact,
                consumer,
                source,
                right,
                bucket,
                position,
            } => self.meet_bucket(
                request,
                scope.input,
                fact,
                consumer,
                source,
                right,
                bucket,
                position,
            ),
            Work::Span {
                demand,
                work,
                reason,
                product,
                first_node,
            } => {
                let result = self.spans.step(scope.input, work);
                match result {
                    // Readback writes a contiguous guard window in the shared arena.
                    SpanWorkStep::Pending(work) => request.work.push_front(Work::Span {
                        demand,
                        work,
                        reason,
                        product,
                        first_node,
                    }),
                    SpanWorkStep::Ready(row) => request.work.push_back(Work::InternSpan {
                        publication: SpanPublication {
                            demand,
                            row,
                            reason,
                            product,
                            guard_prefix: 0,
                        },
                        first_node,
                        end_node: self.spans.arena.nodes.len(),
                        next_guard: row.first_guard,
                    }),
                    SpanWorkStep::Empty => (),
                    SpanWorkStep::Unavailable | SpanWorkStep::DiscardReadback => {
                        request.blocked = true
                    }
                }
                Some(())
            }
            Work::InternSpan {
                mut publication,
                first_node,
                end_node,
                next_guard,
            } => {
                if next_guard == publication.row.end_guard {
                    if let Some(reduction) =
                        RowSortReduction::new(publication.row, first_node, end_node)
                    {
                        request.work.push_front(Work::ReduceSpan {
                            publication,
                            reduction: Box::new(reduction),
                        });
                        return Some(());
                    }
                    self.finish_span(request, scope.input, publication)
                } else {
                    // The exact checker can replay an omitted product's normalized guards.
                    if publication.product.is_some()
                        && self.spans.residual_refutes(scope.input, next_guard)
                    {
                        return Some(());
                    }
                    publication.guard_prefix = self
                        .spans
                        .extend_guard_prefix(publication.guard_prefix, next_guard)?;
                    request.work.push_back(Work::InternSpan {
                        publication,
                        first_node,
                        end_node,
                        next_guard: next_guard + 1,
                    });
                    Some(())
                }
            }
            Work::ReduceSpan {
                publication,
                mut reduction,
            } => {
                let arena = &self.spans.arena;
                match reduction.step(scope, &arena.nodes, &arena.guards) {
                    ReductionStep::Pending => {
                        request.work.push_back(Work::ReduceSpan {
                            publication,
                            reduction,
                        });
                        Some(())
                    }
                    ReductionStep::Refuted => Some(()),
                    ReductionStep::Possible => self.finish_span(request, scope.input, publication),
                }
            }
            Work::ProbeProjectedSeed { publication, work } => {
                let arena = &mut self.spans.arena;
                let step = work.step(scope, &mut arena.nodes, &mut arena.guards);
                self.spans.index_new_node();
                match step {
                    ProjectedSeedStep::Pending(work) => {
                        let fusing = work.is_fusing();
                        let obligation = Work::ProbeProjectedSeed {
                            publication,
                            work: Box::new(work),
                        };
                        if fusing {
                            request.work.push_front(obligation);
                        } else {
                            request.work.push_back(obligation);
                        }
                        Some(())
                    }
                    ProjectedSeedStep::Refuted => Some(()),
                    ProjectedSeedStep::Possible => {
                        self.publish_span(request, scope.input, publication)
                    }
                }
            }
            Work::Deliver { fact, next, end } => {
                let source = self.facts.get(fact)?.demand;
                let consumer = *request.opened.get(&source)?.consumers.get(next)?;
                if next + 1 < end {
                    request.work.push_back(Work::Deliver {
                        fact,
                        next: next + 1,
                        end,
                    });
                }
                self.deliver(request, scope.input, fact, consumer)
            }
            Work::Replay {
                source,
                consumer,
                next,
                end,
            } => {
                let fact = *self.read_table(request, source)?.all.order.get(next)?;
                if next + 1 < end {
                    request.work.push_back(Work::Replay {
                        source,
                        consumer,
                        next: next + 1,
                        end,
                    });
                }
                self.deliver(request, scope.input, fact, consumer)
            }
        }
    }

    fn fuse(
        &self,
        request: &mut Request,
        demand: DemandKey,
        operation: Binary,
        left: usize,
        right: usize,
    ) -> Option<()> {
        let first = self.facts.get(left)?.value;
        let second = self.facts.get(right)?.value;
        let key = (matches!(operation, Binary::Compose), first, second);
        let work = SpanWork::operands(
            operation,
            self.spans.operand(first)?,
            self.spans.operand(second)?,
            self.spans.arena.guards.len(),
        )?;
        request.symbolic_products = true;
        request.work.push_front(Work::Span {
            demand,
            work,
            reason: Reason::Both(left, right),
            product: Some(key),
            first_node: self.spans.arena.nodes.len(),
        });
        Some(())
    }

    fn meet_bucket(
        &self,
        request: &mut Request,
        input: &Input,
        fact: usize,
        consumer: Consumer,
        source: DemandKey,
        use_right: bool,
        bucket: usize,
        position: usize,
    ) -> Option<()> {
        let first = self.facts.get(fact)?.value;
        let (left, right) = self.spans.heads(input, first)?;
        let table = self.read_table(request, source)?;
        let index = if first.ground().is_some() {
            &table.spans
        } else {
            &table.all
        };
        let indexed = if use_right { right } else { left };
        let Some(peers) = index.bucket(indexed, use_right, bucket) else {
            return Some(());
        };
        let Some(other) = peers.get(position).copied().filter(|&other| other <= fact) else {
            request.work.push_back(Work::MeetBucket {
                fact,
                consumer,
                source,
                right: use_right,
                bucket: bucket + 1,
                position: 0,
            });
            return Some(());
        };
        request.work.push_back(Work::MeetBucket {
            fact,
            consumer,
            source,
            right: use_right,
            bucket,
            position: position + 1,
        });
        let second = self.facts.get(other)?.value;
        let (second_left, second_right) = self.spans.heads(input, second)?;
        if !left.compatible(second_left) || !right.compatible(second_right) {
            return Some(());
        }
        let Route::Meet { from_right, .. } = consumer.route else {
            return None;
        };
        let (left, right) = if from_right {
            (other, fact)
        } else {
            (fact, other)
        };
        self.fuse(request, consumer.demand, Binary::Meet, left, right)
    }

    fn deliver(
        &mut self,
        request: &mut Request,
        input: &Input,
        id: usize,
        consumer: Consumer,
    ) -> Option<()> {
        let fact = *self.facts.get(id)?;
        let demand = consumer.demand;
        match consumer.route {
            Route::Copy { converse } => {
                let value = if converse {
                    fact.value.converse()
                } else {
                    fact.value
                };
                self.insert(request, input, demand, value, Reason::One(id))
            }
            Route::Meet {
                opposite,
                from_right,
            } => {
                let peers = self.read_table(request, opposite)?;
                let symbolic = !peers.spans.order.is_empty() || fact.value.ground().is_none();
                let right = if symbolic {
                    let index = if fact.value.ground().is_some() {
                        &peers.spans
                    } else {
                        &peers.all
                    };
                    index.prefer_right(self.spans.heads(input, fact.value)?)
                } else {
                    false
                };
                if fact.value.ground().is_some() {
                    if let Some(other) = peers
                        .facts
                        .get(&fact.value)
                        .copied()
                        .filter(|&other| other <= id)
                    {
                        let (left, right) = if from_right { (other, id) } else { (id, other) };
                        self.insert(
                            request,
                            input,
                            demand,
                            fact.value,
                            Reason::Both(left, right),
                        )?;
                    }
                }
                if symbolic {
                    request.work.push_back(Work::MeetBucket {
                        fact: id,
                        consumer,
                        source: opposite,
                        right,
                        bucket: 0,
                        position: 0,
                    });
                }
                Some(())
            }
            Route::SequenceOuter { inner, reverse } => {
                let source = demand.sequence_follow(inner, fact.value, reverse);
                self.subscribe(
                    request,
                    source,
                    Consumer {
                        demand,
                        route: Route::SequenceInner {
                            outer_fact: id,
                            reverse,
                        },
                    },
                );
                Some(())
            }
            Route::SequenceInner {
                outer_fact,
                reverse,
            } => {
                let outer = self.facts.get(outer_fact)?.value;
                let (left, right) = if reverse {
                    (id, outer_fact)
                } else {
                    (outer_fact, id)
                };
                if let (Some(first), Some(second)) = (outer.ground(), fact.value.ground()) {
                    let pair = sequence_pair(first, second, reverse);
                    return self.insert(
                        request,
                        input,
                        demand,
                        RowValue::Ground(pair),
                        Reason::Both(left, right),
                    );
                }
                let left_middle = self.spans.heads(input, self.facts[left].value)?.1;
                let right_middle = self.spans.heads(input, self.facts[right].value)?.0;
                if left_middle.compatible(right_middle) {
                    self.fuse(request, demand, Binary::Compose, left, right)?;
                }
                Some(())
            }
        }
    }

    pub(crate) fn export(self) -> TableExport {
        TableExport {
            demands: self.closed.into_iter(),
            facts: self.facts,
            current: None,
            finished: Vec::new(),
            first_new_fact: 0,
            source: self.spans.arena,
            representatives: self.spans.representatives,
            arena: ArenaExport::new(),
            remaining_products: self.products.into_iter(),
            products: Vec::new(),
            current_clash: None,
            clashes: Vec::new(),
            clash_paths: Vec::new(),
        }
    }
}

enum ArenaStep {
    Fact(Fact),
    Pending,
    Done,
}

enum ExportNode {
    Visit(usize),
    Append(usize, usize, usize),
}

struct ExportSpan {
    id: usize,
    row: SpanRow,
    first_guard: usize,
    next_guard: usize,
    pending_guard: Option<usize>,
}

/// Copy the certificate's referenced spans and their canonical term DAG.
/// The checker needs every fact in the snapshot, including root prerequisites.
struct ArenaExport {
    fact: usize,
    seen_spans: HashSet<usize>,
    terms: HashMap<usize, usize>,
    pending: Vec<ExportNode>,
    span: Option<ExportSpan>,
    output: TableArena,
}

impl ArenaExport {
    fn new() -> Self {
        Self {
            fact: 0,
            seen_spans: HashSet::new(),
            terms: HashMap::new(),
            pending: Vec::new(),
            span: None,
            output: empty_arena(),
        }
    }

    fn step(
        &mut self,
        facts: &[Fact],
        source: &TableArena,
        representatives: &[usize],
    ) -> ArenaStep {
        if let Some(job) = self.pending.pop() {
            match job {
                ExportNode::Visit(id) if self.terms.contains_key(&id) => (),
                ExportNode::Visit(id) => match canonical_node(representatives, source.nodes[id]) {
                    Node::App(left, right) => self.pending.extend([
                        ExportNode::Append(id, left, right),
                        ExportNode::Visit(right),
                        ExportNode::Visit(left),
                    ]),
                    leaf => {
                        self.terms.insert(id, self.output.nodes.len());
                        self.output.nodes.push(leaf);
                    }
                },
                ExportNode::Append(id, left, right) => {
                    let node = Node::App(self.terms[&left], self.terms[&right]);
                    self.terms.insert(id, self.output.nodes.len());
                    self.output.nodes.push(node);
                }
            }
            return ArenaStep::Pending;
        }

        if let Some(span) = &mut self.span {
            if let Some(guard) = span.pending_guard.take() {
                self.output.guards.push(self.terms[&guard]);
            } else if span.next_guard < span.row.end_guard {
                let guard = representatives[source.guards[span.next_guard]];
                self.pending.push(ExportNode::Visit(guard));
                span.pending_guard = Some(guard);
                span.next_guard += 1;
            } else {
                let row = SpanRow {
                    left: self.terms[&span.row.left],
                    right: self.terms[&span.row.right],
                    first_guard: span.first_guard,
                    end_guard: self.output.guards.len(),
                    ..span.row
                };
                let end = self.output.spans.len();
                if end > span.id {
                    self.output.spans[span.id] = row;
                } else {
                    // A discarded demand can leave unused IDs before this live span.
                    self.output.spans.push(row);
                }
                if end >= span.id {
                    self.span = None;
                }
            }
            return ArenaStep::Pending;
        }

        let Some(&fact) = facts.get(self.fact) else {
            return ArenaStep::Done;
        };
        self.fact += 1;
        if let RowValue::Span(id, _) = fact.value {
            if self.seen_spans.insert(id) {
                let row = canonical_span(representatives, source.spans[id]);
                self.pending
                    .extend([ExportNode::Visit(row.right), ExportNode::Visit(row.left)]);
                self.span = Some(ExportSpan {
                    id,
                    row,
                    first_guard: self.output.guards.len(),
                    next_guard: row.first_guard,
                    pending_guard: None,
                });
            }
        }
        ArenaStep::Fact(fact)
    }

    fn finish(&mut self) -> TableArena {
        std::mem::replace(&mut self.output, empty_arena())
    }
}

/// The producer is paused while these cursors read its immutable prefix.
struct Preview {
    root: DemandKey,
    first_new_fact: usize,
    fact_end: usize,
    last_value: Option<RowValue>,
    facts: Vec<Fact>,
    rows: Vec<Row>,
    arena: ArenaExport,
}

impl Preview {
    fn tick(
        &mut self,
        facts: &[Fact],
        rows: &BTreeMap<RowValue, usize>,
        spans: &SpanStore,
    ) -> Option<TableClaim> {
        match self.arena.step(
            &facts[..self.fact_end],
            &spans.arena,
            &spans.representatives,
        ) {
            ArenaStep::Fact(fact) => {
                self.facts.push(fact);
                return None;
            }
            ArenaStep::Pending => return None,
            ArenaStep::Done => (),
        }
        let next = match self.last_value {
            Some(value) => rows.range((Excluded(value), Unbounded)).next(),
            None => rows.first_key_value(),
        };
        match next {
            Some((&value, &fact)) => {
                self.last_value = Some(value);
                if fact >= self.first_new_fact {
                    self.rows.push(Row { value, fact });
                }
                None
            }
            None => Some(TableClaim {
                facts: std::mem::take(&mut self.facts),
                demands: vec![DemandRows {
                    demand: self.root,
                    rows: std::mem::take(&mut self.rows),
                }],
                arena: Some(self.arena.finish()),
                products: Vec::new(),
                clashes: Vec::new(),
                clash_paths: Vec::new(),
            }),
        }
    }
}

type OrderedRows = std::collections::btree_map::IntoIter<RowValue, usize>;

struct ClashExport {
    demand: DemandKey,
    right: bool,
    first: usize,
    bits: std::vec::IntoIter<bool>,
    first_end: Option<usize>,
    other_bits: std::vec::IntoIter<bool>,
    reason: ClashReason,
}

pub(crate) struct TableExport {
    demands: std::collections::btree_map::IntoIter<DemandKey, Demand>,
    facts: Vec<Fact>,
    current: Option<(DemandKey, OrderedRows, Vec<Row>)>,
    finished: Vec<DemandRows>,
    first_new_fact: usize,
    source: TableArena,
    representatives: Vec<usize>,
    arena: ArenaExport,
    remaining_products: std::collections::btree_map::IntoIter<ProductKey, usize>,
    products: Vec<Product>,
    current_clash: Option<ClashExport>,
    clashes: Vec<SeedClash>,
    clash_paths: Vec<bool>,
}

impl TableExport {
    pub(crate) fn tick(&mut self) -> Option<TableClaim> {
        if let Some(clash) = &mut self.current_clash {
            let first_end = if let Some(end) = clash.first_end {
                end
            } else if let Some(bit) = clash.bits.next_back() {
                self.clash_paths.push(bit);
                return None;
            } else {
                let end = self.clash_paths.len();
                clash.first_end = Some(end);
                end
            };
            if let Some(bit) = clash.other_bits.next_back() {
                self.clash_paths.push(bit);
            } else {
                let path = Window {
                    first: clash.first,
                    end: first_end,
                };
                let reason = match clash.reason {
                    ClashReason::Constructor => SeedConflict::Constructor(path),
                    ClashReason::Sort(candidate) => SeedConflict::Sort {
                        path,
                        source_guard: candidate.source_guard,
                        bound_guard: candidate.bound_guard,
                    },
                    ClashReason::SharedSort(candidate) => SeedConflict::SharedSort {
                        path,
                        other_path: Window {
                            first: first_end,
                            end: self.clash_paths.len(),
                        },
                        first_guard: candidate.source_guard,
                        second_guard: candidate.bound_guard,
                    },
                };
                self.clashes.push(SeedClash {
                    demand: clash.demand,
                    right: clash.right,
                    reason,
                });
                self.current_clash = None;
            }
            return None;
        }

        if let Some((demand, source, rows)) = &mut self.current {
            if let Some((value, fact)) = source.next() {
                if fact >= self.first_new_fact {
                    rows.push(Row { value, fact });
                }
            } else {
                self.finished.push(DemandRows {
                    demand: *demand,
                    rows: std::mem::take(rows),
                });
                self.current = None;
            }
            return None;
        }
        match self.demands.next() {
            Some((demand, table)) => {
                if let Some(clash) = table.clash {
                    self.current_clash = Some(ClashExport {
                        demand,
                        right: clash.right,
                        first: self.clash_paths.len(),
                        bits: clash.path.into_iter(),
                        first_end: None,
                        other_bits: clash.other_path.into_iter(),
                        reason: clash.reason,
                    });
                }
                self.current = Some((demand, table.facts.into_iter(), Vec::new()));
                None
            }
            None => {
                if let Some(((compose, first, second), output)) = self.remaining_products.next() {
                    self.products.push(Product {
                        compose,
                        first,
                        second,
                        output,
                    });
                    return None;
                }
                if !self.source.spans.is_empty()
                    && !matches!(
                        self.arena
                            .step(&self.facts, &self.source, &self.representatives),
                        ArenaStep::Done
                    )
                {
                    return None;
                }
                Some(TableClaim {
                    facts: std::mem::take(&mut self.facts),
                    demands: std::mem::take(&mut self.finished),
                    arena: Some(self.arena.finish()),
                    products: std::mem::take(&mut self.products),
                    clashes: std::mem::take(&mut self.clashes),
                    clash_paths: std::mem::take(&mut self.clash_paths),
                })
            }
        }
    }
}
