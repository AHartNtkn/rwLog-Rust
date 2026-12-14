//! Turn an arbitrary conjunction of finite or symbolic unions into a join.
//! Finite factors constrain shared ports through the ordinary join. Each
//! mixed union has one private selector. Only the chosen alternative is
//! instantiated, using the joint assignment of the constrained ports.

use crate::demand::{Patterns, Table};
use crate::join::Join;
use crate::planner::Region;
use crate::restriction::Domains;
use crate::trie::Trie;

pub type Record = (u8, usize, usize);
pub type Span = (Vec<Record>, Vec<usize>, Vec<usize>);

/// Numeric boundary to the separately extracted scoped product unit.
pub trait Product<P> {
    fn new() -> Self;
    fn allocate(&mut self, width: usize) -> bool;
    fn include(
        &mut self,
        terms: &[Record],
        columns: &[usize],
        guards: &[usize],
        first: usize,
        end: usize,
        arguments: &[usize],
    ) -> bool;
    fn step(&mut self, source: &P, interface: &[usize]) -> u8;
    fn finish(self) -> Span;
}

#[derive(Clone, Copy)]
pub(crate) enum Alternative {
    Source(usize, usize, usize, usize),
    Finite(usize, usize),
    Scoped(usize, usize),
}

/// The source roots are kept as handles. A table reference shares both its
/// DAG and its guard list until the selected factor is actually demanded.
pub(crate) struct Union {
    pub(crate) items: Vec<Alternative>,
    pub(crate) symbolic: bool,
}

impl Union {
    pub(crate) fn new() -> Self {
        Self {
            items: Vec::new(),
            symbolic: false,
        }
    }
}

pub(crate) struct Layout {
    pub(crate) unions: Vec<Union>,
    pub(crate) mixed: bool,
    pub(crate) incidence: Vec<Vec<usize>>,
    pub(crate) projection: Vec<usize>,
    ports: Vec<usize>,
    selectors: Vec<usize>,
    domains: Domains,
    ordered: Vec<usize>,
    visited: Vec<bool>,
    ranked: usize,
    slot: usize,
    factor: usize,
    label: usize,
    root: usize,
}

impl Layout {
    pub(crate) fn new() -> Self {
        Self {
            unions: Vec::new(),
            mixed: false,
            incidence: Vec::new(),
            projection: Vec::new(),
            ports: Vec::new(),
            selectors: Vec::new(),
            domains: Domains::new(),
            ordered: Vec::new(),
            visited: Vec::new(),
            ranked: 0,
            slot: 0,
            factor: 0,
            label: 0,
            root: 0,
        }
    }

    fn expose(&mut self, bucket: Vec<usize>) {
        self.projection.push(self.incidence.len());
        self.incidence.push(bucket);
    }

    fn schedule(&mut self, id: usize) {
        if !self.visited[id] {
            self.visited[id] = true;
            self.ordered.push(id);
        }
    }

    // The solver consumes equations in reverse. Import the most recently
    // determined subterms first so the solver starts at the restriction
    // and avoids rescanning a growing constructor chain for each binding.
    fn rank(&mut self, region: &Region) -> bool {
        if self.visited.len() < self.unions.len() {
            self.visited.push(false);
            return false;
        }
        let count = self.domains.agenda.len();
        if self.ranked < count {
            let (port, _) = self.domains.agenda[count - self.ranked - 1];
            let ids = &region.incidence[port];
            let mut i = 0;
            while i < ids.len() {
                self.schedule(ids[i]);
                i += 1;
            }
            self.ranked += 1;
            return false;
        }
        if self.ordered.len() < self.unions.len() {
            self.schedule(self.ranked - count);
            self.ranked += 1;
            return false;
        }
        true
    }

    /// Retain a shared port once regardless of the number of factors that
    /// constrain it. The selectors come after all finite assignments.
    pub(crate) fn prepare(
        &mut self,
        region: &Region,
        arena: &mut Trie,
        cursor: &mut Join,
        source: &[Record],
        tables: &[Table],
    ) -> bool {
        if self.slot < region.incidence.len() {
            self.domains.roots.push(None);
            let bucket = &region.incidence[self.slot];
            let mut finite = Vec::new();
            let mut i = 0;
            while i < bucket.len() {
                let id = bucket[i];
                if !self.unions[id].symbolic {
                    finite.push(id);
                    self.domains.seed(
                        self.slot,
                        &self.unions[id],
                        &region.factors[id].arguments,
                        tables,
                    );
                }
                i += 1;
            }
            if !finite.is_empty() {
                self.ports.push(self.slot);
                self.expose(finite);
            }
            self.slot += 1;
            return false;
        }
        if !self.domains.propagate(source, region, &self.unions, tables) {
            return false;
        }
        if !self.rank(region) {
            return false;
        }
        if self.factor == self.unions.len() {
            return true;
        }
        let id = self.ordered[self.factor];
        let union = &self.unions[id];
        if union.symbolic {
            if self.label == 0 {
                self.root = arena.root();
                let mut bucket = Vec::new();
                bucket.push(cursor.add_factor(self.root));
                self.selectors.push(id);
                self.expose(bucket);
            }
            if self.domains.admits(
                self.unions[id].items[self.label],
                &region.factors[id].arguments,
                source,
                tables,
            ) {
                arena.extend(self.root, self.label);
            }
            self.label += 1;
            if self.label < self.unions[id].items.len() {
                return false;
            }
            self.label = 0;
        }
        self.factor += 1;
        false
    }
}

pub(crate) struct Candidate<F> {
    product: F,
    selected: Vec<usize>,
    offset: usize,
}

impl<F> Candidate<F> {
    pub(crate) fn new<P>(selected: Vec<usize>) -> Self
    where
        F: Product<P>,
    {
        Self {
            product: F::new(),
            selected,
            offset: 0,
        }
    }

    pub(crate) fn finish<P>(self) -> Span
    where
        F: Product<P>,
    {
        self.product.finish()
    }

    /// First bind the common separator, then instantiate each selected
    /// factor in its own local scope, and finally project the solved DAG.
    pub(crate) fn step<P: Patterns>(
        &mut self,
        source: &P,
        layout: &Layout,
        region: &Region,
        tables: &[Table],
    ) -> u8
    where
        F: Product<P>,
    {
        if !self.product.allocate(region.incidence.len()) {
            return 0;
        }
        if self.offset < layout.ports.len() {
            if self.product.include(
                source.terms(),
                &self.selected,
                source.guards(),
                0,
                0,
                &layout.ports,
            ) {
                self.offset = layout.ports.len();
            }
            return 0;
        }
        let pos = self.offset - layout.ports.len();
        if pos == layout.selectors.len() {
            return self.product.step(source, &region.interface);
        }
        let factor = layout.selectors[pos];
        let args = &region.factors[factor].arguments;
        let branch = layout.unions[factor].items[self.selected[self.offset]];
        let done = match branch {
            Alternative::Source(x, y, first, end) => {
                let pair = [x, y];
                self.product
                    .include(source.terms(), &pair, source.guards(), first, end, args)
            }
            Alternative::Finite(table, row) => self.product.include(
                source.terms(),
                &tables[table].family.delta[row],
                source.guards(),
                0,
                0,
                args,
            ),
            Alternative::Scoped(table, row) => {
                let span = &tables[table].family.spans[row];
                self.product
                    .include(&span.0, &span.1, &span.2, 0, span.2.len(), args)
            }
        };
        if done {
            self.offset += 1;
        }
        0
    }
}
