//! Enqueue a ready component for resumable closure service.

use std::collections::VecDeque;

use crate::producer::{ProducerError, Work};
use crate::queue::{schedule, Fifo, Ticketed};

pub trait WaitingRoots {
    fn reserve_one(&mut self) -> bool;
    fn push_root(&mut self, root: usize);
}

impl WaitingRoots for VecDeque<usize> {
    fn reserve_one(&mut self) -> bool {
        self.try_reserve(1).is_ok()
    }

    fn push_root(&mut self, root: usize) {
        self.push_back(root);
    }
}

/// Reserve space for the root before scheduling a visit. A failed admission
/// leaves both request flags and the queued roots unchanged.
pub fn request<Job, Publish, Reduce, Key, Waiting, Queue>(
    root: usize,
    quiet: bool,
    requested: &mut bool,
    scheduled: &mut bool,
    waiting: &mut Waiting,
    pending: &mut Queue,
    allocated: &mut u64,
) -> Result<(), ProducerError>
where
    Waiting: WaitingRoots,
    Queue: Fifo<Ticketed<Work<Job, Publish, Reduce, Key>>>,
{
    if *requested || !quiet {
        return Ok(());
    }
    if !waiting.reserve_one() {
        return Err(ProducerError::Capacity);
    }
    if !*scheduled {
        let Some(next) = schedule(pending, *allocated, Work::Closure) else {
            return Err(ProducerError::Capacity);
        };
        *allocated = next;
        *scheduled = true;
    }
    waiting.push_root(root);
    *requested = true;
    Ok(())
}
