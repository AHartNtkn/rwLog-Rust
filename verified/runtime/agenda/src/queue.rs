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

pub enum Offer<T> {
    Idle,
    Invalid,
    Ready(T),
}

/// Remove at most one item and advance the service frontier only for a valid ticket.
pub fn offer<T, Storage: Fifo<Ticketed<T>>>(
    storage: &mut Storage,
    first: &mut u64,
    allocated: u64,
) -> Offer<T> {
    let Some(item) = storage.take_front() else {
        return Offer::Idle;
    };
    let Some(next) = dispatch_ticket(*first, allocated, item.ticket) else {
        return Offer::Invalid;
    };
    *first = next;
    Offer::Ready(item.work)
}

pub trait Pump<Work, Effect, Error> {
    fn failed(&self) -> bool;
    fn offer(&mut self) -> Offer<Work>;
    fn run(&mut self, work: Work) -> Result<Effect, Error>;
    fn fail(&mut self, error: Error) -> Effect;
}

/// Service one checked offer. All failed operations leave a sticky failure.
pub fn pump<State: Pump<Work, Effect, Error>, Work, Effect, Error>(
    state: &mut State,
    invalid: Error,
) -> Option<Effect> {
    if state.failed() {
        return None;
    }
    let result = match state.offer() {
        Offer::Idle => return None,
        Offer::Invalid => Err(invalid),
        Offer::Ready(work) => state.run(work),
    };
    Some(match result {
        Ok(effect) => effect,
        Err(error) => state.fail(error),
    })
}

/// Charge a credit for an offer regardless of the work's effect.
pub fn pulse<State: Pump<Work, Effect, Error>, Work, Effect, Error>(
    state: &mut State,
    invalid: Error,
) -> Option<()> {
    if pump(state, invalid).is_some() {
        Some(())
    } else {
        None
    }
}
