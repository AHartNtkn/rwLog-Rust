//! Each requested endpoint pair owns its own list of suspended consumers.
//! A continuation waits for at most two premises, in order. Later readers
//! of a solved premise skip subscription and resume immediately.
use crate::family::{Record, Source};
use crate::leaf;

pub type Key = (usize, usize, usize);
pub type Resume = (Key, Option<Key>);

#[derive(Clone, Copy)]
pub enum Job {
    Roots(usize, usize),
    Expand(Key, usize),
    Need(Key, Option<Resume>),
    Emit(Key),
    Wake(Key, usize),
}

pub struct Slot {
    pub asked: bool,
    pub listeners: Vec<Resume>,
}

pub struct Effect {
    pub ask: bool,
    pub emit: bool,
    pub listen: Option<Resume>,
    pub first: Option<Job>,
    pub second: Option<Job>,
}

fn schedule(first: Option<Job>, second: Option<Job>) -> Effect {
    Effect {
        ask: false,
        emit: false,
        listen: None,
        first,
        second,
    }
}

fn resume(r: Resume) -> Job {
    match r.1 {
        Some(key) => Job::Need(key, Some((r.0, None))),
        None => Job::Emit(r.0),
    }
}

fn rule(head: Key, a: Key, b: Option<Key>) -> Job {
    Job::Need(a, Some((head, b)))
}

// Seed a conjunction with the extensional operand. In a composition
// this sends the output restriction through a constructor before asking
// the recursive producer for the corresponding input prefix.
fn join<S: Source>(s: &S, head: Key, a: Key, b: Key) -> Job {
    match s.record(b.0) {
        Some((1, _, _, _, _)) => rule(head, b, Some(a)),
        _ => rule(head, a, Some(b)),
    }
}

fn expand<S: Source>(s: &S, w: usize, key: Key, m: usize, record: Record) -> Effect {
    let (_, x, y) = key;
    let (op, a, b, _, _) = record;
    match op {
        1 => {
            if leaf::accepts(s.terms(), s.ground(), a, b, x, y) {
                schedule(Some(Job::Emit(key)), None)
            } else {
                schedule(None, None)
            }
        }
        2 => schedule(
            Some(rule(key, (a, x, y), None)),
            Some(rule(key, (b, x, y), None)),
        ),
        3 => schedule(Some(join(s, key, (a, x, y), (b, x, y))), None),
        4 => {
            let more = if m + 1 < w {
                Some(Job::Expand(key, m + 1))
            } else {
                None
            };
            schedule(Some(join(s, key, (a, x, m), (b, m, y))), more)
        }
        5 => schedule(Some(rule(key, (a, y, x), None)), None),
        6 => schedule(Some(rule(key, (a, x, y), None)), None),
        _ => schedule(None, None),
    }
}

pub fn target(job: Job, root: usize) -> Key {
    match job {
        Job::Roots(x, y) => (root, x, y),
        Job::Expand(k, _) | Job::Need(k, _) | Job::Emit(k) | Job::Wake(k, _) => k,
    }
}

pub fn run<S: Source>(s: &S, w: usize, root: usize, job: Job, slot: &Slot, known: bool) -> Effect {
    match job {
        Job::Roots(x, y) => {
            let next = if y + 1 < w {
                Some(Job::Roots(x, y + 1))
            } else if x + 1 < w {
                Some(Job::Roots(x + 1, 0))
            } else {
                None
            };
            schedule(Some(Job::Need((root, x, y), None)), next)
        }
        Job::Expand(k, m) => match s.record(k.0) {
            Some(record) => expand(s, w, k, m, record),
            None => schedule(None, None),
        },
        Job::Need(k, continuation) => {
            let first = if slot.asked {
                None
            } else {
                Some(Job::Expand(k, 0))
            };
            let (listen, second) = match continuation {
                Some(r) if known => (None, Some(resume(r))),
                other => (other, None),
            };
            Effect {
                ask: true,
                emit: false,
                listen,
                first,
                second,
            }
        }
        Job::Emit(k) => {
            if known {
                schedule(None, None)
            } else {
                Effect {
                    ask: false,
                    emit: true,
                    listen: None,
                    first: Some(Job::Wake(k, 0)),
                    second: None,
                }
            }
        }
        Job::Wake(k, i) => match slot.listeners.get(i) {
            Some(&r) => schedule(Some(resume(r)), Some(Job::Wake(k, i + 1))),
            None => schedule(None, None),
        },
    }
}
