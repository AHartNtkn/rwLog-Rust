//! Demand-driven saturation over the finite ground-symbol fragment.

use rwlog_certificate::ground::{self, Scope, Seed};
use rwlog_certificate::machine::Input;
use rwlog_certificate::source::Instruction;
use rwlog_certificate::table::{dependencies, Fact, Pair, Reason, Row, TableClaim};
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Default)]
struct Demand {
    facts: HashMap<Pair, usize>,
    by_left: HashMap<usize, Vec<usize>>,
    by_right: HashMap<usize, Vec<usize>>,
    consumers: Vec<Consumer>,
}

#[derive(Clone, Copy)]
struct Consumer {
    demand: usize,
    from_right: bool,
}

pub(crate) struct Saturation {
    demands: Vec<Option<Demand>>,
    facts: Vec<Fact>,
    ready: VecDeque<usize>,
    work: usize,
}

impl Saturation {
    pub(crate) fn contains_demand(&self, id: usize) -> bool {
        matches!(self.demands.get(id), Some(Some(_)))
    }

    fn spend(&mut self) -> Option<()> {
        self.work = self.work.checked_sub(1)?;
        Some(())
    }

    fn insert(&mut self, demand: usize, pair: Pair, reason: Reason) -> Option<()> {
        self.spend()?;
        let table = self.demands.get_mut(demand)?.as_mut()?;
        let std::collections::hash_map::Entry::Vacant(slot) = table.facts.entry(pair) else {
            return Some(());
        };
        let fact = self.facts.len();
        slot.insert(fact);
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

    pub(crate) fn new(instructions: usize, work: usize) -> Self {
        Self {
            demands: (0..instructions).map(|_| None).collect(),
            facts: Vec::new(),
            ready: VecDeque::new(),
            work,
        }
    }

    /// Validate the entire requested fragment before changing the active
    /// table graph. An unsupported demand leaves existing tables intact.
    fn discover(&mut self, scope: Scope<'_>, root: usize) -> Result<Option<Vec<usize>>, ()> {
        let mut pending = vec![root];
        let mut seen = HashSet::new();
        let mut discovered = Vec::new();
        while let Some(demand) = pending.pop() {
            self.spend().ok_or(())?;
            if self.demands.get(demand).ok_or(())?.is_some() || !seen.insert(demand) {
                continue;
            }
            let Some((left, right)) = dependencies(scope, demand) else {
                return Ok(None);
            };
            discovered.push(demand);
            if let Some(left) = left {
                pending.push(left);
            }
            if let Some(right) = right {
                pending.push(right);
            }
        }
        Ok(Some(discovered))
    }

    pub(crate) fn solve(&mut self, scope: Scope<'_>, root: usize) -> Result<bool, ()> {
        let Some(discovered) = self.discover(scope, root)? else {
            return Ok(false);
        };
        let previous = self.facts.len();
        for &demand in &discovered {
            self.demands[demand] = Some(Demand::default());
        }
        for demand in discovered {
            let (left, right) = dependencies(scope, demand).ok_or(())?;
            if let Some(left) = left {
                self.subscribe(
                    scope.input,
                    left,
                    Consumer {
                        demand,
                        from_right: false,
                    },
                    previous,
                )
                .ok_or(())?;
            }
            if let Some(right) = right {
                self.subscribe(
                    scope.input,
                    right,
                    Consumer {
                        demand,
                        from_right: true,
                    },
                    previous,
                )
                .ok_or(())?;
            }
            if let Seed::Pair(a, b) = ground::seed(scope, demand) {
                self.insert(demand, (a, b), Reason::Leaf).ok_or(())?;
            }
        }
        while let Some(fact) = self.ready.pop_front() {
            self.spend().ok_or(())?;
            self.deliver(scope.input, fact).ok_or(())?;
        }
        Ok(true)
    }

    fn subscribe(
        &mut self,
        input: &Input,
        source: usize,
        consumer: Consumer,
        previous: usize,
    ) -> Option<()> {
        let table = self.demands.get_mut(source)?.as_mut()?;
        table.consumers.push(consumer);
        let earlier: Vec<_> = table
            .facts
            .values()
            .copied()
            .filter(|&id| id < previous)
            .collect();
        for id in earlier {
            self.deliver_to(input, id, consumer)?;
        }
        Some(())
    }

    fn deliver(&mut self, input: &Input, id: usize) -> Option<()> {
        let fact = self.facts[id];
        let length = self.demands[fact.demand].as_ref()?.consumers.len();
        for offset in 0..length {
            let consumer = self.demands[fact.demand].as_ref()?.consumers[offset];
            self.deliver_to(input, id, consumer)?;
        }
        Some(())
    }

    fn deliver_to(&mut self, input: &Input, id: usize, consumer: Consumer) -> Option<()> {
        self.spend()?;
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
                        let both = if consumer.from_right {
                            (other, id)
                        } else {
                            (id, other)
                        };
                        self.insert(consumer.demand, fact.pair, Reason::Both(both.0, both.1))?;
                    }
                }
            }
            Instruction::Seq { left, right } => {
                let (opposite, key) = if consumer.from_right {
                    (left, fact.pair.0)
                } else {
                    (right, fact.pair.1)
                };
                let mut offset = 0;
                loop {
                    let table = self.demands[opposite].as_ref()?;
                    let index = if consumer.from_right {
                        &table.by_right
                    } else {
                        &table.by_left
                    };
                    let Some(&other) = index.get(&key).and_then(|bucket| bucket.get(offset)) else {
                        break;
                    };
                    // The later delivery handles this pair, including a fact
                    // that was inserted while processing this consumer.
                    if other > id {
                        break;
                    }
                    let pair = self.facts[other].pair;
                    let (result, proof) = if consumer.from_right {
                        ((pair.0, fact.pair.1), Reason::Both(other, id))
                    } else {
                        ((fact.pair.0, pair.1), Reason::Both(id, other))
                    };
                    self.insert(consumer.demand, result, proof)?;
                    offset += 1;
                }
            }
            Instruction::Zero | Instruction::Span { .. } => return None,
        }
        Some(())
    }

    pub(crate) fn certificate(self) -> TableClaim {
        let demands = self
            .demands
            .into_iter()
            .map(|table| {
                let table = table?;
                let mut rows: Vec<_> = table
                    .facts
                    .into_iter()
                    .map(|(pair, fact)| Row { pair, fact })
                    .collect();
                rows.sort_unstable_by_key(|row| row.pair);
                Some(rows)
            })
            .collect();
        TableClaim {
            facts: self.facts,
            demands,
        }
    }
}
