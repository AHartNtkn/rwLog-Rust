//! Numeric entry points into the checked term system for the family unit.
//! These are gate-local roots so stock extraction retains the cross-crate
//! term methods even when no protected reference operation calls them.

use rwlog_term::direct::System;

pub fn new() -> System {
    System::new()
}

pub fn fresh(state: &mut System) -> usize {
    state.fresh()
}

pub fn symbol(state: &mut System, name: usize) -> usize {
    state.symbol(name)
}

pub fn apply(state: &mut System, left: usize, right: usize) -> usize {
    state.apply(left, right)
}

pub fn equate(state: &mut System, left: usize, right: usize) {
    state.equate(left, right)
}

pub fn solve(state: &mut System) -> u8 {
    state.solve()
}

pub fn inspect(state: &System, term: usize) -> Option<(u8, usize, usize)> {
    state.inspect(term)
}
