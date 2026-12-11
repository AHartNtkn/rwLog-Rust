//! A serialized coordinator for explicitly interleaved worker events.

pub type Fact = usize;
pub type WorkerId = usize;

#[cfg_attr(test, derive(Clone))]
pub struct Rule {
    pub owner: WorkerId,
    pub consequences: Vec<Fact>,
}

#[derive(Clone, Copy)]
pub enum Action {
    Expand(WorkerId),
    Deliver(Fact),
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Event {
    Expanded {
        fact: Fact,
        scanned: usize,
        sent: usize,
    },
    Published {
        fact: Fact,
        owner: WorkerId,
    },
    InvalidWorker,
    WorkerIdle,
    InvalidFact,
    NotInFlight,
}

pub enum Start {
    Ready(Coordinator),
    CapacityLimit,
    InvalidSeeds,
    InvalidRules,
}

#[derive(Clone, Copy)]
enum Phase {
    Unseen,
    InFlight,
    Pending,
    Expanded,
}

#[cfg_attr(test, derive(Clone))]
struct Worker {
    facts: Vec<Fact>,
    next: usize,
}

#[cfg_attr(test, derive(Clone))]
pub struct Coordinator {
    rules: Vec<Rule>,
    phases: Vec<Phase>,
    workers: Vec<Worker>,
    pending: usize,
    in_flight: usize,
}

// Every coordinator slot uses fewer than sixteen address-sized words.
const WORD_BYTES: usize = usize::BITS as usize / 8;
pub(crate) const MAX_SLOTS: usize = isize::MAX as usize / (16 * WORD_BYTES);

fn bounded(targets: &[Fact], facts: usize) -> bool {
    let mut index = 0;
    while index < targets.len() {
        if targets[index] >= facts {
            return false;
        }
        index += 1;
    }
    true
}

fn valid_rules(rules: &[Rule], workers: usize) -> bool {
    let mut index = 0;
    while index < rules.len() {
        let rule = &rules[index];
        if rule.owner >= workers || !bounded(&rule.consequences, rules.len()) {
            return false;
        }
        index += 1;
    }
    true
}

fn empty_workers(count: usize) -> Vec<Worker> {
    let mut workers = Vec::new();
    while workers.len() < count {
        workers.push(Worker {
            facts: Vec::new(),
            next: 0,
        });
    }
    workers
}

fn enqueue(workers: &mut Vec<Worker>, owner: WorkerId, fact: Fact) {
    workers[owner].facts.push(fact);
}

fn initialize(rules: Vec<Rule>, seeded: &[bool], worker_count: usize) -> Coordinator {
    let mut workers = empty_workers(worker_count);
    let mut phases = Vec::new();
    let mut pending = 0;
    let mut fact = 0;
    while fact < rules.len() {
        if seeded[fact] {
            let owner = rules[fact].owner;
            enqueue(&mut workers, owner, fact);
            phases.push(Phase::Pending);
            pending += 1;
        } else {
            phases.push(Phase::Unseen);
        }
        fact += 1;
    }
    Coordinator {
        rules,
        phases,
        workers,
        pending,
        in_flight: 0,
    }
}

/// Record every previously unseen consequence. The returned count is the
/// number of newly outstanding deliveries, including across worker owners.
fn send(targets: &[Fact], phases: &mut Vec<Phase>) -> usize {
    let mut sent = 0;
    let mut index = 0;
    while index < targets.len() {
        let target = targets[index];
        if let Phase::Unseen = phases[target] {
            phases[target] = Phase::InFlight;
            sent += 1;
        }
        index += 1;
    }
    sent
}

impl Coordinator {
    /// Fix the finite graph, owner assignment, and one seed bit per fact.
    pub fn start(rules: Vec<Rule>, seeded: &[bool], workers: usize, capacity: usize) -> Start {
        if capacity > MAX_SLOTS || rules.len() > capacity || workers > capacity {
            return Start::CapacityLimit;
        }
        if seeded.len() != rules.len() {
            return Start::InvalidSeeds;
        }
        if !valid_rules(&rules, workers) {
            return Start::InvalidRules;
        }
        Start::Ready(initialize(rules, seeded, workers))
    }

    /// Choose one worker expansion or one outstanding delivery.
    pub fn apply(&mut self, action: Action) -> Event {
        match action {
            Action::Expand(worker) => self.expand(worker),
            Action::Deliver(fact) => self.deliver(fact),
        }
    }

    fn expand(&mut self, worker: WorkerId) -> Event {
        if worker >= self.workers.len() {
            return Event::InvalidWorker;
        }
        let queue = &mut self.workers[worker];
        if queue.next >= queue.facts.len() {
            return Event::WorkerIdle;
        }
        let fact = queue.facts[queue.next];
        let targets = &self.rules[fact].consequences;
        let sent = send(targets, &mut self.phases);
        self.in_flight += sent;
        self.phases[fact] = Phase::Expanded;
        queue.next += 1;
        self.pending -= 1;
        Event::Expanded {
            fact,
            scanned: targets.len(),
            sent,
        }
    }

    fn deliver(&mut self, fact: Fact) -> Event {
        if fact >= self.phases.len() {
            return Event::InvalidFact;
        }
        if let Phase::InFlight = self.phases[fact] {
            let owner = self.rules[fact].owner;
            enqueue(&mut self.workers, owner, fact);
            self.phases[fact] = Phase::Pending;
            self.in_flight -= 1;
            self.pending += 1;
            Event::Published { fact, owner }
        } else {
            Event::NotInFlight
        }
    }

    pub fn ready(&self, worker: WorkerId) -> Option<Fact> {
        if worker >= self.workers.len() {
            return None;
        }
        let queue = &self.workers[worker];
        if queue.next < queue.facts.len() {
            Some(queue.facts[queue.next])
        } else {
            None
        }
    }

    pub fn published(&self, fact: Fact) -> bool {
        if fact >= self.phases.len() {
            return false;
        }
        match self.phases[fact] {
            Phase::Pending | Phase::Expanded => true,
            Phase::Unseen | Phase::InFlight => false,
        }
    }

    /// A delayed delivery can keep the coordinator open with empty queues.
    pub fn is_complete(&self) -> bool {
        self.pending == 0 && self.in_flight == 0
    }

    pub fn outstanding(&self) -> usize {
        self.in_flight
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rule(owner: usize, consequences: &[usize]) -> Rule {
        Rule {
            owner,
            consequences: consequences.to_vec(),
        }
    }

    fn start(rules: Vec<Rule>, seeds: &[bool], workers: usize) -> Coordinator {
        match Coordinator::start(rules, seeds, workers, 32) {
            Start::Ready(state) => state,
            _ => panic!("valid graph should be accepted"),
        }
    }

    #[test]
    fn delayed_message_keeps_idle_workers_open() {
        let mut state = start(vec![rule(0, &[1]), rule(1, &[])], &[true, false], 2);
        assert_eq!(
            state.apply(Action::Expand(0)),
            Event::Expanded {
                fact: 0,
                scanned: 1,
                sent: 1
            }
        );
        assert_eq!(state.ready(0), None);
        assert_eq!(state.ready(1), None);
        assert_eq!(state.outstanding(), 1);
        assert!(!state.published(1));
        assert!(!state.is_complete());
        assert_eq!(state.apply(Action::Expand(1)), Event::WorkerIdle);
        assert_eq!(
            state.apply(Action::Deliver(1)),
            Event::Published { fact: 1, owner: 1 }
        );
        assert_eq!(state.apply(Action::Deliver(1)), Event::NotInFlight);
        assert_eq!(state.ready(1), Some(1));
        assert!(!state.is_complete());
        assert_eq!(
            state.apply(Action::Expand(1)),
            Event::Expanded {
                fact: 1,
                scanned: 0,
                sent: 0
            }
        );
        assert!(state.is_complete());
        assert!(state.published(1));
    }

    #[test]
    fn every_small_interleaving_reaches_the_same_closure() {
        let state = start(
            vec![
                rule(0, &[1, 1, 2]),
                rule(1, &[3]),
                rule(0, &[3, 2]),
                rule(1, &[0]),
                rule(0, &[4]),
            ],
            &[true, false, false, false, false],
            2,
        );

        fn check(state: Coordinator, events: usize, scans: usize) -> usize {
            if state.is_complete() {
                assert_eq!(events, 7);
                assert_eq!(scans, 7);
                assert!((0..4).all(|fact| state.published(fact)));
                assert!(!state.published(4));
                return 1;
            }
            assert!(events < 9);
            let mut traces = 0;
            for worker in 0..2 {
                let mut next = state.clone();
                if let Event::Expanded { scanned, .. } = next.apply(Action::Expand(worker)) {
                    traces += check(next, events + 1, scans + scanned);
                }
            }
            for fact in 0..5 {
                let mut next = state.clone();
                if let Event::Published { .. } = next.apply(Action::Deliver(fact)) {
                    traces += check(next, events + 1, scans);
                }
            }
            assert!(traces > 0);
            traces
        }

        assert!(check(state, 0, 0) > 1);
    }

    #[test]
    fn validates_capacity_and_addresses() {
        assert!(matches!(
            Coordinator::start(vec![rule(0, &[])], &[true], 1, 0),
            Start::CapacityLimit
        ));
        assert!(matches!(
            Coordinator::start(vec![rule(0, &[])], &[], 1, 1),
            Start::InvalidSeeds
        ));
        assert!(matches!(
            Coordinator::start(vec![rule(0, &[1])], &[true], 1, 1),
            Start::InvalidRules
        ));
        assert!(matches!(
            Coordinator::start(vec![rule(1, &[])], &[true], 1, 1),
            Start::InvalidRules
        ));
        let mut empty = start(Vec::new(), &[], 0);
        assert!(empty.is_complete());
        assert_eq!(empty.apply(Action::Expand(0)), Event::InvalidWorker);
        assert_eq!(empty.apply(Action::Deliver(0)), Event::InvalidFact);
    }
}

#[path = "parallel_enabled.rs"]
pub(crate) mod enabled;
