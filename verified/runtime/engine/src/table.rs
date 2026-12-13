//! Resumable delta propagation over keyed relational demands.

use rwlog_certificate::family_spans::{SpanWork, SpanWorkStep};
use rwlog_certificate::ground::{Scope, Seed};
use rwlog_certificate::machine::{Input, Row as SpanRow};
use rwlog_certificate::source::Instruction;
use rwlog_certificate::table::{
    restricted_seed, sequence_pair, sequence_reverse, DemandKey, DemandRows, Fact, Reason, Row,
    RowValue, TableArena, TableClaim,
};
use rwlog_term::Node;
use std::collections::{btree_map::Entry, BTreeMap, HashMap, VecDeque};
use std::ops::Bound::{Excluded, Unbounded};

// Small queries normally reach exact closure before a preview pays for itself.
const FIRST_PREVIEW_FACTS: usize = 128;

#[derive(Default)]
struct Demand {
    facts: BTreeMap<RowValue, usize>,
    order: Vec<usize>,
    consumers: Vec<Consumer>,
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

enum Work {
    Open(DemandKey),
    Span {
        demand: DemandKey,
        work: SpanWork,
        reason: Reason,
    },
    InternSpan {
        demand: DemandKey,
        row: SpanRow,
        reason: Reason,
        next_guard: usize,
        guard_prefix: usize,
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

struct Request {
    first_fact: usize,
    partial_root: Option<DemandKey>,
    offered_facts: usize,
    preview: Option<Preview>,
    blocked: bool,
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
    Preview(TableClaim),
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
    shapes: Vec<usize>,
}

impl SpanStore {
    fn new() -> Self {
        Self {
            arena: TableArena {
                nodes: Vec::new(),
                guards: Vec::new(),
                spans: Vec::new(),
            },
            by_span: HashMap::new(),
            by_guard_prefix: HashMap::new(),
            by_term: HashMap::new(),
            shapes: Vec::new(),
        }
    }

    fn step(&mut self, input: &Input, work: SpanWork) -> SpanWorkStep {
        let result = work.step(input, &mut self.arena.nodes, &mut self.arena.guards);
        self.index_new_node();
        result
    }

    fn index_new_node(&mut self) {
        if let Some(&node) = self.arena.nodes.get(self.shapes.len()) {
            let descriptor = match node {
                Node::App(a, b) => Node::App(self.shapes[a], self.shapes[b]),
                childless => childless,
            };
            let next = self.by_term.len();
            let identity = *self.by_term.entry(descriptor).or_insert(next);
            self.shapes.push(identity);
        }
    }

    fn extend_guard_prefix(&mut self, prefix: usize, index: usize) -> Option<usize> {
        let shape = self.shapes[*self.arena.guards.get(index)?];
        let next = self.by_guard_prefix.len().checked_add(1)?;
        Some(*self.by_guard_prefix.entry((prefix, shape)).or_insert(next))
    }

    fn store(&mut self, row: SpanRow, guards: usize) -> RowValue {
        let identity = SpanIdentity {
            left: self.shapes[row.left],
            right: self.shapes[row.right],
            guards,
            width: row.width,
            visible_width: row.visible_width,
        };
        let next = self.arena.spans.len();
        let stored = *self.by_span.entry(identity).or_insert_with(|| {
            self.arena.spans.push(row);
            next
        });
        RowValue::Span(stored)
    }
}

pub(crate) struct Saturation {
    closed: BTreeMap<DemandKey, Demand>,
    facts: Vec<Fact>,
    current: Option<Request>,
    spans: SpanStore,
}

impl Saturation {
    pub(crate) fn new() -> Self {
        Self {
            closed: BTreeMap::new(),
            facts: Vec::new(),
            current: None,
            spans: SpanStore::new(),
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
            preview: None,
            blocked: false,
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
            let progress = match preview.tick(&self.facts, rows, &self.spans.arena) {
                Some(snapshot) => {
                    request.offered_facts = preview.fact_end;
                    request.preview = None;
                    Progress::Preview(snapshot)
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
        if fact_end < FIRST_PREVIEW_FACTS.max(request.offered_facts.saturating_mul(2)) {
            return None;
        }
        let table = request.opened.get(&root)?;
        if *table.order.last()? < request.offered_facts {
            return None;
        }
        let first_new = table
            .order
            .partition_point(|&fact| fact < request.offered_facts);
        let new_rows = table.order.len() - first_new;
        Some(Preview {
            root,
            first_new_fact: request.offered_facts,
            fact_end,
            last_value: None,
            facts: Vec::with_capacity(fact_end),
            rows: Vec::with_capacity(new_rows),
            arena: TableArena {
                nodes: Vec::new(),
                guards: Vec::new(),
                spans: Vec::new(),
            },
        })
    }

    fn partial(&mut self, request: &mut Request) -> Option<TableExport> {
        let root = request.partial_root?;
        let table = request.opened.remove(&root)?;
        if !table
            .order
            .last()
            .is_some_and(|&fact| fact >= request.offered_facts)
        {
            return None;
        }
        // The initial request owns all fact IDs. Keep the derivation arena
        // and stream only root rows added after the last preview.
        Some(TableExport {
            demands: BTreeMap::new().into_iter(),
            facts: std::mem::take(&mut self.facts),
            current: Some((root, table.facts.into_iter(), Vec::new())),
            finished: Vec::new(),
            first_new_fact: request.offered_facts,
            arena: Some(std::mem::replace(&mut self.spans, SpanStore::new()).arena),
        })
    }

    fn insert(
        &mut self,
        request: &mut Request,
        demand: DemandKey,
        value: RowValue,
        reason: Reason,
    ) -> Option<()> {
        let table = request.opened.get_mut(&demand)?;
        let Entry::Vacant(slot) = table.facts.entry(value) else {
            return Some(());
        };
        let fact = self.facts.len();
        slot.insert(fact);
        table.order.push(fact);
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
            table.order.len()
        } else {
            let table = request.demand(source);
            table.consumers.push(consumer);
            table.order.len()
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

    fn open(&mut self, request: &mut Request, scope: Scope<'_>, key: DemandKey) -> Option<()> {
        let copy = |converse| Consumer {
            demand: key,
            route: Route::Copy { converse },
        };
        match *scope.input.instructions.get(key.instruction)? {
            Instruction::Zero => (),
            Instruction::Span { .. } => match restricted_seed(scope, key) {
                Seed::Pair(left, right) => {
                    self.insert(request, key, RowValue::Ground((left, right)), Reason::Leaf)?
                }
                Seed::Empty => (),
                Seed::Unsupported if key.left.is_none() && key.right.is_none() => {
                    let work = SpanWork::source(
                        scope.input,
                        key.instruction,
                        self.spans.arena.guards.len(),
                    )?;
                    request.work.push_front(Work::Span {
                        demand: key,
                        work,
                        reason: Reason::Leaf,
                    });
                }
                Seed::Unsupported => request.blocked = true,
            },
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
            Work::Span {
                demand,
                work,
                reason,
            } => {
                let result = self.spans.step(scope.input, work);
                match result {
                    // Readback writes a contiguous guard window in the shared arena.
                    SpanWorkStep::Pending(work) => request.work.push_front(Work::Span {
                        demand,
                        work,
                        reason,
                    }),
                    SpanWorkStep::Ready(row) => request.work.push_back(Work::InternSpan {
                        demand,
                        row,
                        reason,
                        next_guard: row.first_guard,
                        guard_prefix: 0,
                    }),
                    SpanWorkStep::Empty => (),
                    SpanWorkStep::Unavailable | SpanWorkStep::DiscardReadback => {
                        request.blocked = true
                    }
                }
                Some(())
            }
            Work::InternSpan {
                demand,
                row,
                reason,
                next_guard,
                guard_prefix,
            } => {
                if next_guard == row.end_guard {
                    let value = self.spans.store(row, guard_prefix);
                    self.insert(request, demand, value, reason)
                } else {
                    let guard_prefix = self.spans.extend_guard_prefix(guard_prefix, next_guard)?;
                    request.work.push_back(Work::InternSpan {
                        demand,
                        row,
                        reason,
                        next_guard: next_guard + 1,
                        guard_prefix,
                    });
                    Some(())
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
                self.deliver(request, fact, consumer)
            }
            Work::Replay {
                source,
                consumer,
                next,
                end,
            } => {
                let fact = *self.read_table(request, source)?.order.get(next)?;
                if next + 1 < end {
                    request.work.push_back(Work::Replay {
                        source,
                        consumer,
                        next: next + 1,
                        end,
                    });
                }
                self.deliver(request, fact, consumer)
            }
        }
    }

    fn deliver(&mut self, request: &mut Request, id: usize, consumer: Consumer) -> Option<()> {
        let fact = *self.facts.get(id)?;
        let demand = consumer.demand;
        match consumer.route {
            Route::Copy { converse } => {
                let value = if converse {
                    let Some((left, right)) = fact.value.ground() else {
                        request.blocked = true;
                        return Some(());
                    };
                    RowValue::Ground((right, left))
                } else {
                    fact.value
                };
                self.insert(request, demand, value, Reason::One(id))
            }
            Route::Meet {
                opposite,
                from_right,
            } => {
                if fact.value.ground().is_none() {
                    request.blocked = true;
                    return Some(());
                }
                let peers = self.read_table(request, opposite)?;
                if let Some(other) = peers
                    .facts
                    .get(&fact.value)
                    .copied()
                    .filter(|&other| other <= id)
                {
                    let (left, right) = if from_right { (other, id) } else { (id, other) };
                    self.insert(request, demand, fact.value, Reason::Both(left, right))?;
                }
                Some(())
            }
            Route::SequenceOuter { inner, reverse } => {
                let Some(pair) = fact.value.ground() else {
                    request.blocked = true;
                    return Some(());
                };
                let source = demand.sequence_follow(inner, pair, reverse);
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
                let Some(first) = self.facts.get(outer_fact)?.value.ground() else {
                    request.blocked = true;
                    return Some(());
                };
                let Some(second) = fact.value.ground() else {
                    request.blocked = true;
                    return Some(());
                };
                let (left, right) = if reverse {
                    (id, outer_fact)
                } else {
                    (outer_fact, id)
                };
                let pair = sequence_pair(first, second, reverse);
                self.insert(
                    request,
                    demand,
                    RowValue::Ground(pair),
                    Reason::Both(left, right),
                )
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
            arena: Some(self.spans.arena),
        }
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
    arena: TableArena,
}

impl Preview {
    fn tick(
        &mut self,
        facts: &[Fact],
        rows: &BTreeMap<RowValue, usize>,
        arena: &TableArena,
    ) -> Option<TableClaim> {
        if self.facts.len() < self.fact_end {
            self.facts.push(facts[self.facts.len()]);
            return None;
        }
        if let Some(&node) = arena.nodes.get(self.arena.nodes.len()) {
            self.arena.nodes.push(node);
            return None;
        }
        if let Some(&guard) = arena.guards.get(self.arena.guards.len()) {
            self.arena.guards.push(guard);
            return None;
        }
        if let Some(&span) = arena.spans.get(self.arena.spans.len()) {
            self.arena.spans.push(span);
            return None;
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
                arena: Some(TableArena {
                    nodes: std::mem::take(&mut self.arena.nodes),
                    guards: std::mem::take(&mut self.arena.guards),
                    spans: std::mem::take(&mut self.arena.spans),
                }),
            }),
        }
    }
}

type OrderedRows = std::collections::btree_map::IntoIter<RowValue, usize>;

pub(crate) struct TableExport {
    demands: std::collections::btree_map::IntoIter<DemandKey, Demand>,
    facts: Vec<Fact>,
    current: Option<(DemandKey, OrderedRows, Vec<Row>)>,
    finished: Vec<DemandRows>,
    first_new_fact: usize,
    arena: Option<TableArena>,
}

impl TableExport {
    pub(crate) fn tick(&mut self) -> Option<TableClaim> {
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
                self.current = Some((demand, table.facts.into_iter(), Vec::new()));
                None
            }
            None => Some(TableClaim {
                facts: std::mem::take(&mut self.facts),
                demands: std::mem::take(&mut self.finished),
                arena: self.arena.take(),
            }),
        }
    }
}
