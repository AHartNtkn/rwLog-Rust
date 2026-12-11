//! Ticketed access to the runtime queue, independent of its element type.

use crate::dispatch_ticket;
use std::collections::VecDeque;

/// The scheduler needs only a rear append and a front pop.
pub trait Fifo<T> {
    fn append(&mut self, item: T);
    fn take_front(&mut self) -> Option<T>;
}

impl<T> Fifo<T> for VecDeque<T> {
    fn append(&mut self, item: T) {
        self.push_back(item);
    }

    fn take_front(&mut self) -> Option<T> {
        self.pop_front()
    }
}

pub struct Ticketed<T> {
    pub ticket: u64,
    pub work: T,
}

pub enum Dispatched<T> {
    Idle,
    Invalid,
    Ready { next: u64, work: T },
}

/// Reserve the next unique ticket and append before returning it.
pub fn schedule<T, Storage: Fifo<Ticketed<T>>>(
    storage: &mut Storage,
    allocated: u64,
    work: T,
) -> Option<u64> {
    let Some(after) = allocated.checked_add(1) else {
        return None;
    };
    storage.append(Ticketed {
        ticket: allocated,
        work,
    });
    Some(after)
}

/// Pop the next queued item, checking its ticket before dispatch.
pub fn dispatch<T, Storage: Fifo<Ticketed<T>>>(
    storage: &mut Storage,
    first: u64,
    allocated: u64,
) -> Dispatched<T> {
    let Some(item) = storage.take_front() else {
        return Dispatched::Idle;
    };
    let Some(next) = dispatch_ticket(first, allocated, item.ticket) else {
        return Dispatched::Invalid;
    };
    Dispatched::Ready {
        next,
        work: item.work,
    }
}
