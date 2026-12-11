//! Read the first enabled event from the coordinator's private state.

use super::{Coordinator, Phase};

pub(crate) enum Selection {
    Idle,
    Expand { worker: usize, probes: usize },
    Deliver { fact: usize, probes: usize },
}

fn first_ready(state: &Coordinator) -> Selection {
    let mut worker = 0;
    while worker < state.workers.len() {
        let queue = &state.workers[worker];
        if queue.next < queue.facts.len() {
            return Selection::Expand {
                worker,
                probes: worker + 1,
            };
        }
        worker += 1;
    }
    Selection::Idle
}

fn first_message(state: &Coordinator) -> Selection {
    let mut fact = 0;
    while fact < state.phases.len() {
        if let Phase::InFlight = state.phases[fact] {
            return Selection::Deliver {
                fact,
                probes: fact + 1,
            };
        }
        fact += 1;
    }
    Selection::Idle
}

pub(crate) fn choose(state: &Coordinator) -> Selection {
    if state.pending != 0 {
        first_ready(state)
    } else if state.in_flight != 0 {
        first_message(state)
    } else {
        Selection::Idle
    }
}
