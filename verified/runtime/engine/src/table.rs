//! Resumable delta propagation over keyed ground-term demands.

use rwlog_certificate::ground::{Scope, Seed};
use rwlog_certificate::source::Instruction;
use rwlog_certificate::table::{
    restricted_seed, DemandKey, DemandRows, Fact, Pair, Reason, Row, TableClaim,
};
use std::collections::{btree_map::Entry, BTreeMap, VecDeque};

#[derive(Default)]
struct Demand {
    facts: BTreeMap<Pair, usize>,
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
    SequenceLeft {
        right: usize,
    },
    SequenceRight {
        left_fact: usize,
    },
}

enum Work {
    Open(DemandKey),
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
    Closed,
    Blocked(Option<TableExport>),
}

pub(crate) struct Saturation {
    closed: BTreeMap<DemandKey, Demand>,
    facts: Vec<Fact>,
    current: Option<Request>,
}

impl Saturation {
    pub(crate) fn new() -> Self {
        Self {
            closed: BTreeMap::new(),
            facts: Vec::new(),
            current: None,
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

    /// Service one activation, delivery, or seal. A blocked leaf leaves the
    /// positive work queue live and prevents the request from closing.
    pub(crate) fn tick(&mut self, scope: Scope<'_>) -> Option<Progress> {
        let mut request = self.current.take()?;
        if let Some(work) = request.work.pop_front() {
            if self.service(&mut request, scope, work).is_none() {
                self.facts.truncate(request.first_fact);
                return None;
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

    fn partial(&mut self, request: &mut Request) -> Option<TableExport> {
        let root = request.partial_root?;
        let rows = request.opened.remove(&root)?.facts;
        if rows.is_empty() {
            return None;
        }
        // The initial request owns all fact IDs. Keep the root's rows and
        // their derivation arena, including facts from other demands.
        Some(TableExport {
            demands: BTreeMap::new().into_iter(),
            facts: std::mem::take(&mut self.facts),
            current: Some((root, rows.into_iter(), Vec::new())),
            finished: Vec::new(),
        })
    }

    fn insert(
        &mut self,
        request: &mut Request,
        demand: DemandKey,
        pair: Pair,
        reason: Reason,
    ) -> Option<()> {
        let table = request.opened.get_mut(&demand)?;
        let Entry::Vacant(slot) = table.facts.entry(pair) else {
            return Some(());
        };
        let fact = self.facts.len();
        slot.insert(fact);
        table.order.push(fact);
        self.facts.push(Fact {
            demand,
            pair,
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
                    self.insert(request, key, (left, right), Reason::Leaf)?
                }
                Seed::Empty => (),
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
                self.subscribe(
                    request,
                    key.sequence_left(left),
                    Consumer {
                        demand: key,
                        route: Route::SequenceLeft { right },
                    },
                );
            }
        }
        Some(())
    }

    fn service(&mut self, request: &mut Request, scope: Scope<'_>, work: Work) -> Option<()> {
        match work {
            Work::Open(key) => self.open(request, scope, key),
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
                let (left, right) = fact.pair;
                let pair = if converse {
                    (right, left)
                } else {
                    (left, right)
                };
                self.insert(request, demand, pair, Reason::One(id))
            }
            Route::Meet {
                opposite,
                from_right,
            } => {
                if let Some(&other) = self.read_table(request, opposite)?.facts.get(&fact.pair) {
                    // Deliver the match from its newer premise.
                    if other <= id {
                        let (left, right) = if from_right { (other, id) } else { (id, other) };
                        self.insert(request, demand, fact.pair, Reason::Both(left, right))?;
                    }
                }
                Some(())
            }
            Route::SequenceLeft { right } => {
                let source = demand.sequence_right(right, fact.pair.1);
                self.subscribe(
                    request,
                    source,
                    Consumer {
                        demand,
                        route: Route::SequenceRight { left_fact: id },
                    },
                );
                Some(())
            }
            Route::SequenceRight { left_fact } => {
                let pair = (self.facts.get(left_fact)?.pair.0, fact.pair.1);
                self.insert(request, demand, pair, Reason::Both(left_fact, id))
            }
        }
    }

    pub(crate) fn export(self) -> TableExport {
        TableExport {
            demands: self.closed.into_iter(),
            facts: self.facts,
            current: None,
            finished: Vec::new(),
        }
    }
}

type OrderedRows = std::collections::btree_map::IntoIter<Pair, usize>;

pub(crate) struct TableExport {
    demands: std::collections::btree_map::IntoIter<DemandKey, Demand>,
    facts: Vec<Fact>,
    current: Option<(DemandKey, OrderedRows, Vec<Row>)>,
    finished: Vec<DemandRows>,
}

impl TableExport {
    pub(crate) fn tick(&mut self) -> Option<TableClaim> {
        if let Some((demand, source, rows)) = &mut self.current {
            if let Some((pair, fact)) = source.next() {
                rows.push(Row { pair, fact });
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
            }),
        }
    }
}
