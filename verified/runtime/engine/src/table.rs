//! Resumable delta propagation over finite ground-symbol demands.

use rwlog_certificate::ground::{self, Scope, Seed};
use rwlog_certificate::machine::Input;
use rwlog_certificate::source::Instruction;
use rwlog_certificate::table::{dependencies, Fact, Pair, Reason, Row, TableClaim};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

#[derive(Default)]
struct Demand {
    facts: BTreeMap<Pair, usize>,
    order: Vec<usize>,
    by_left: HashMap<usize, Vec<usize>>,
    by_right: HashMap<usize, Vec<usize>>,
    consumers: Vec<Consumer>,
}

#[derive(Clone, Copy)]
struct Consumer {
    demand: usize,
    from_right: bool,
}

struct DemandSpec {
    id: usize,
    dependencies: (Option<usize>, Option<usize>),
}

enum Stage {
    Discover {
        pending: Vec<usize>,
        seen: HashSet<usize>,
        found: Vec<DemandSpec>,
    },
    Allocate {
        next: usize,
        found: Vec<DemandSpec>,
    },
    Connect {
        found: std::vec::IntoIter<DemandSpec>,
        previous: usize,
    },
    Propagate,
}

enum Delivery {
    Consumers {
        fact: usize,
        next: usize,
    },
    Replay {
        source: usize,
        consumer: Consumer,
        next: usize,
        previous: usize,
    },
    Join {
        fact: usize,
        consumer: Consumer,
        opposite: usize,
        key: usize,
        next: usize,
    },
}

pub(crate) struct Saturation {
    demands: Vec<Option<Demand>>,
    facts: Vec<Fact>,
    ready: VecDeque<usize>,
    delivery: Vec<Delivery>,
    stage: Option<Stage>,
}

impl Saturation {
    pub(crate) fn new(instructions: usize) -> Self {
        Self {
            demands: (0..instructions).map(|_| None).collect(),
            facts: Vec::new(),
            ready: VecDeque::new(),
            delivery: Vec::new(),
            stage: None,
        }
    }

    /// The compiler only consults this between completed requests.
    pub(crate) fn contains_demand(&self, id: usize) -> bool {
        matches!(self.demands.get(id), Some(Some(_)))
    }

    pub(crate) fn is_empty(&self, id: usize) -> bool {
        self.demands
            .get(id)
            .and_then(Option::as_ref)
            .is_some_and(|table| table.facts.is_empty())
    }

    fn insert(&mut self, demand: usize, pair: Pair, reason: Reason) -> Option<()> {
        let table = self.demands.get_mut(demand)?.as_mut()?;
        let std::collections::btree_map::Entry::Vacant(slot) = table.facts.entry(pair) else {
            return Some(());
        };
        let fact = self.facts.len();
        slot.insert(fact);
        table.order.push(fact);
        table.by_left.entry(pair.0).or_default().push(fact);
        table.by_right.entry(pair.1).or_default().push(fact);
        self.facts.push(Fact {
            demand,
            pair,
            reason,
        });
        self.ready.push_back(fact);
        Some(())
    }

    pub(crate) fn request(&mut self, root: usize) {
        self.stage = Some(Stage::Discover {
            pending: vec![root],
            seen: HashSet::new(),
            found: Vec::new(),
        });
    }

    /// Continue the active request. An unsupported demand consumes the request
    /// without making an offer. Only a fully closed request can be sealed.
    pub(crate) fn tick(&mut self, scope: Scope<'_>) -> Option<bool> {
        if let Some(delivery) = self.delivery.pop() {
            self.deliver(scope.input, delivery)?;
            return Some(false);
        }
        self.stage = match self.stage.take()? {
            Stage::Discover {
                mut pending,
                mut seen,
                mut found,
            } => {
                if let Some(id) = pending.pop() {
                    if !self.contains_demand(id) && seen.insert(id) {
                        let dependencies = dependencies(scope, id)?;
                        pending.extend(dependencies.0);
                        pending.extend(dependencies.1);
                        found.push(DemandSpec { id, dependencies });
                    }
                    Some(Stage::Discover {
                        pending,
                        seen,
                        found,
                    })
                } else {
                    Some(Stage::Allocate { next: 0, found })
                }
            }
            Stage::Allocate { next, found } => {
                if let Some(spec) = found.get(next) {
                    self.demands[spec.id] = Some(Demand::default());
                    Some(Stage::Allocate {
                        next: next + 1,
                        found,
                    })
                } else {
                    Some(Stage::Connect {
                        found: found.into_iter(),
                        previous: self.facts.len(),
                    })
                }
            }
            Stage::Connect {
                mut found,
                previous,
            } => {
                if let Some(spec) = found.next() {
                    let demand = spec.id;
                    if let Some(source) = spec.dependencies.0 {
                        self.subscribe(
                            source,
                            Consumer {
                                demand,
                                from_right: false,
                            },
                            previous,
                        )?;
                    }
                    if let Some(source) = spec.dependencies.1 {
                        self.subscribe(
                            source,
                            Consumer {
                                demand,
                                from_right: true,
                            },
                            previous,
                        )?;
                    }
                    if let Seed::Pair(a, b) = ground::seed(scope, demand) {
                        self.insert(demand, (a, b), Reason::Leaf)?;
                    }
                    Some(Stage::Connect { found, previous })
                } else {
                    Some(Stage::Propagate)
                }
            }
            Stage::Propagate => {
                if let Some(fact) = self.ready.pop_front() {
                    self.delivery.push(Delivery::Consumers { fact, next: 0 });
                    Some(Stage::Propagate)
                } else {
                    None
                }
            }
        };
        Some(self.stage.is_none())
    }

    fn subscribe(&mut self, source: usize, consumer: Consumer, previous: usize) -> Option<()> {
        let table = self.demands.get_mut(source)?.as_mut()?;
        table.consumers.push(consumer);
        if let Some(&first) = table.order.first() {
            if first < previous {
                self.delivery.push(Delivery::Replay {
                    source,
                    consumer,
                    next: 0,
                    previous,
                });
            }
        }
        Some(())
    }

    fn deliver(&mut self, input: &Input, delivery: Delivery) -> Option<()> {
        match delivery {
            Delivery::Consumers { fact, next } => {
                let demand = self.facts[fact].demand;
                let table = self.demands[demand].as_ref()?;
                if let Some(&consumer) = table.consumers.get(next) {
                    self.delivery.push(Delivery::Consumers {
                        fact,
                        next: next + 1,
                    });
                    self.deliver_to(input, fact, consumer)?;
                }
            }
            Delivery::Replay {
                source,
                consumer,
                next,
                previous,
            } => {
                let table = self.demands[source].as_ref()?;
                if let Some(&fact) = table.order.get(next) {
                    if fact < previous {
                        self.delivery.push(Delivery::Replay {
                            source,
                            consumer,
                            next: next + 1,
                            previous,
                        });
                        self.deliver_to(input, fact, consumer)?;
                    }
                }
            }
            Delivery::Join {
                fact,
                consumer,
                opposite,
                key,
                next,
            } => {
                let table = self.demands[opposite].as_ref()?;
                let index = if consumer.from_right {
                    &table.by_right
                } else {
                    &table.by_left
                };
                if let Some(&other) = index.get(&key).and_then(|bucket| bucket.get(next)) {
                    // Each bucket contains increasing fact IDs. The newer
                    // fact delivers the join against the earlier one.
                    if other <= fact {
                        self.delivery.push(Delivery::Join {
                            fact,
                            consumer,
                            opposite,
                            key,
                            next: next + 1,
                        });
                        let a = self.facts[fact].pair;
                        let b = self.facts[other].pair;
                        let (output, reason) = if consumer.from_right {
                            ((b.0, a.1), Reason::Both(other, fact))
                        } else {
                            ((a.0, b.1), Reason::Both(fact, other))
                        };
                        self.insert(consumer.demand, output, reason)?;
                    }
                }
            }
        }
        Some(())
    }

    fn deliver_to(&mut self, input: &Input, id: usize, consumer: Consumer) -> Option<()> {
        let fact = self.facts[id];
        match input.instructions[consumer.demand] {
            Instruction::Conv { .. } => {
                self.insert(consumer.demand, (fact.pair.1, fact.pair.0), Reason::One(id))?;
            }
            Instruction::Or { .. } | Instruction::Call { .. } => {
                self.insert(consumer.demand, fact.pair, Reason::One(id))?;
            }
            Instruction::And { left, right } => {
                let opposite = if consumer.from_right { left } else { right };
                let opposite = self.demands[opposite]
                    .as_ref()?
                    .facts
                    .get(&fact.pair)
                    .copied();
                if let Some(other) = opposite {
                    if other <= id {
                        let (left, right) = if consumer.from_right {
                            (other, id)
                        } else {
                            (id, other)
                        };
                        self.insert(consumer.demand, fact.pair, Reason::Both(left, right))?;
                    }
                }
            }
            Instruction::Seq { left, right } => {
                let (opposite, key) = if consumer.from_right {
                    (left, fact.pair.0)
                } else {
                    (right, fact.pair.1)
                };
                self.delivery.push(Delivery::Join {
                    fact: id,
                    consumer,
                    opposite,
                    key,
                    next: 0,
                });
            }
            Instruction::Zero | Instruction::Span { .. } => return None,
        }
        Some(())
    }

    pub(crate) fn export(self) -> TableExport {
        TableExport {
            demands: self.demands.into_iter(),
            facts: self.facts,
            current: None,
            finished: Vec::new(),
        }
    }
}

type OrderedRows = std::collections::btree_map::IntoIter<Pair, usize>;

pub(crate) struct TableExport {
    demands: std::vec::IntoIter<Option<Demand>>,
    facts: Vec<Fact>,
    current: Option<(OrderedRows, Vec<Row>)>,
    finished: Vec<Option<Vec<Row>>>,
}

impl TableExport {
    pub(crate) fn tick(&mut self) -> Option<TableClaim> {
        if let Some((source, rows)) = &mut self.current {
            if let Some((pair, fact)) = source.next() {
                rows.push(Row { pair, fact });
            } else {
                self.finished.push(Some(std::mem::take(rows)));
                self.current = None;
            }
            return None;
        }
        match self.demands.next() {
            Some(Some(table)) => {
                self.current = Some((table.facts.into_iter(), Vec::new()));
                None
            }
            Some(None) => {
                self.finished.push(None);
                None
            }
            None => Some(TableClaim {
                facts: std::mem::take(&mut self.facts),
                demands: std::mem::take(&mut self.finished),
            }),
        }
    }
}
