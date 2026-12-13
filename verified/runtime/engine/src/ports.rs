//! Stateless, numeric adapters between disjoint stock extraction units.
//! See FamilyPorts.lean and RelationalSource.lean for the concrete instances.
use super::PlanTape;
use rwlog_certificate::{ground, system};
use rwlog_family::{Record, Span};
use rwlog_relational::index::Radix;
use rwlog_term::direct::System;

pub(super) struct Arena(System);
pub(super) struct Index(Radix);
type Product = rwlog_family::Product<Arena, Index>;
pub(super) type Execution = rwlog_relational::demand::Execution<Product>;

impl rwlog_family::Index for Index {
    fn new() -> Self {
        Self(Radix::new())
    }
    fn get(&self, key: usize) -> Option<usize> {
        self.0.get_value(key)
    }
    fn set(&mut self, key: usize, value: usize) {
        self.0.insert_value(key, value);
    }
}

impl rwlog_family::Arena for Arena {
    fn new() -> Self {
        Self(system::new())
    }
    fn fresh(&mut self) -> usize {
        system::fresh(&mut self.0)
    }
    fn symbol(&mut self, name: usize) -> usize {
        system::symbol(&mut self.0, name)
    }
    fn apply(&mut self, x: usize, y: usize) -> usize {
        system::apply(&mut self.0, x, y)
    }
    fn equate(&mut self, x: usize, y: usize) {
        system::equate(&mut self.0, x, y)
    }
    fn solve(&mut self) -> u8 {
        system::solve(&mut self.0)
    }
    fn inspect(&self, id: usize) -> Option<Record> {
        system::inspect(&self.0, id)
    }
}

impl rwlog_family::Sorts for PlanTape {
    fn atom(&self, name: usize) -> Option<usize> {
        ground::atom_state(self.0.scope().automaton, name)
    }
    fn apply(&self, x: usize, y: usize) -> Option<usize> {
        ground::application_state(self.0.scope().automaton, x, y)
    }
    fn column(&self, name: usize) -> Option<usize> {
        ground::sort_column(self.0.scope().automaton, name)
    }
    fn member(&self, column: usize, state: usize) -> Option<bool> {
        ground::column_member(self.0.scope().automaton, column, state)
    }
    fn disequality(&self) -> Option<usize> {
        self.0.scope().input.disequality
    }
}

impl rwlog_relational::product::Product<PlanTape> for Product {
    fn new() -> Self {
        Product::new()
    }
    fn allocate(&mut self, width: usize) -> bool {
        Product::allocate(self, width)
    }
    fn include(
        &mut self,
        terms: &[Record],
        columns: &[usize],
        guards: &[usize],
        first: usize,
        end: usize,
        arguments: &[usize],
    ) -> bool {
        Product::include(self, terms, columns, guards, first, end, arguments)
    }
    fn step(&mut self, source: &PlanTape, interface: &[usize]) -> u8 {
        Product::step(self, source, interface)
    }
    fn finish(self) -> Span {
        Product::finish(self)
    }
}
