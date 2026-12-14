//! Project forced values along shared subterms before opening choice domains.
//! Only handles into the immutable ground input are propagated. Pattern
//! handles are local to an alternative and never compared across scopes.

use crate::product::Record;

fn head(first: Record, second: Record) -> bool {
    if first.0 == 0 || second.0 == 0 {
        return true;
    }
    if first.0 != second.0 {
        return false;
    }
    first.0 != 1 || first.1 == second.1
}

/// A necessary condition only. The scoped product still matches the
/// complete terms, including repeated variables and residual constraints.
pub(crate) fn compatible(terms: &[Record], root: usize, source: &[Record], bound: usize) -> bool {
    let a = terms[root];
    let b = source[bound];
    if a.0 == 2 && b.0 == 2 {
        head(terms[a.1], source[b.1]) && head(terms[a.2], source[b.2])
    } else {
        head(a, b)
    }
}

/// When a column is known, an occurrence of another column inside it
/// determines that column too. A miss imposes no restriction.
pub(crate) fn project(
    terms: &[Record],
    root: usize,
    observed: usize,
    source: &[Record],
    bound: usize,
) -> Option<usize> {
    if root == observed {
        return Some(bound);
    }
    let a = terms[root];
    let b = source[bound];
    if a.0 == 2 && b.0 == 2 {
        if a.1 == observed {
            return Some(b.1);
        }
        if a.2 == observed {
            return Some(b.2);
        }
    }
    None
}

use crate::demand::Table;
use crate::planner::Region;
use crate::product::{Alternative, Union};

impl Alternative {
    fn column(self, tables: &[Table], index: usize) -> usize {
        match self {
            Self::Source(x, y, _, _) => {
                if index == 0 {
                    x
                } else {
                    y
                }
            }
            Self::Finite(table, row) => tables[table].family.delta[row][index],
            Self::Scoped(table, row) => tables[table].family.spans[row].1[index],
        }
    }

    fn terms<'a>(self, source: &'a [Record], tables: &'a [Table]) -> &'a [Record] {
        match self {
            Self::Scoped(table, row) => &tables[table].family.spans[row].0,
            _ => source,
        }
    }
}

/// Each port enters the agenda at most once. A second deduction need
/// not replace it: the full join still enforces every input equation.
pub(crate) struct Domains {
    pub(crate) roots: Vec<Option<usize>>,
    pub(crate) agenda: Vec<(usize, usize)>,
    next: usize,
    edge: usize,
    target: usize,
    label: usize,
    common: usize,
}

impl Domains {
    pub(crate) fn new() -> Self {
        Self {
            roots: Vec::new(),
            agenda: Vec::new(),
            next: 0,
            edge: 0,
            target: 0,
            label: 0,
            common: 0,
        }
    }

    fn pin(&mut self, port: usize, bound: usize) {
        if self.roots[port].is_none() {
            self.roots[port] = Some(bound);
            self.agenda.push((port, bound));
        }
    }

    /// A singleton finite factor fixes every column. Symbolic alternatives
    /// may have local variables, so none of their handles can seed a port.
    pub(crate) fn seed(
        &mut self,
        port: usize,
        factor: &Union,
        arguments: &[usize],
        tables: &[Table],
    ) {
        if factor.symbolic || factor.items.len() != 1 {
            return;
        }
        let mut i = 0;
        while i < arguments.len() {
            if arguments[i] == port {
                self.pin(port, factor.items[0].column(tables, i));
                return;
            }
            i += 1;
        }
    }

    /// Process one incidence, column or alternative. Never publish a
    /// projection derived from just a prefix of a union.
    pub(crate) fn propagate(
        &mut self,
        source: &[Record],
        region: &Region,
        unions: &[Union],
        tables: &[Table],
    ) -> bool {
        if self.next == self.agenda.len() {
            return true;
        }
        let (port, bound) = self.agenda[self.next];
        let edges = &region.incidence[port];
        if self.edge == edges.len() {
            self.next += 1;
            self.edge = 0;
            return false;
        }
        let id = edges[self.edge];
        let args = &region.factors[id].arguments;
        let union = &unions[id];
        if self.target == args.len() || union.items.is_empty() {
            self.edge += 1;
            self.target = 0;
            return false;
        }
        let target = args[self.target];
        // Another incident deduction may already have fixed this column.
        if self.roots[target].is_none() {
            let mut from = 0;
            while from < args.len() && args[from] != port {
                from += 1;
            }
            if from < args.len() {
                let item = union.items[self.label];
                let value = project(
                    item.terms(source, tables),
                    item.column(tables, from),
                    item.column(tables, self.target),
                    source,
                    bound,
                );
                if let Some(term) = value {
                    if self.label == 0 || self.common == term {
                        self.common = term;
                        self.label += 1;
                        if self.label < union.items.len() {
                            return false;
                        }
                        self.pin(target, term);
                    }
                }
            }
        }
        self.target += 1;
        self.label = 0;
        self.common = 0;
        false
    }

    /// All known columns must agree with the same alternative. Its label
    /// remains the index in the original union, even across rejected gaps.
    pub(crate) fn admits(
        &self,
        item: Alternative,
        arguments: &[usize],
        source: &[Record],
        tables: &[Table],
    ) -> bool {
        let mut i = 0;
        while i < arguments.len() {
            if let Some(bound) = self.roots[arguments[i]] {
                if !compatible(
                    item.terms(source, tables),
                    item.column(tables, i),
                    source,
                    bound,
                ) {
                    return false;
                }
            }
            i += 1;
        }
        true
    }
}
