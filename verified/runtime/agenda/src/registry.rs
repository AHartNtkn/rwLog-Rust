//! Indexed lookup and allocation of scoped producer tables.

use std::collections::HashMap;
use std::hash::Hash;

pub trait DemandMap<Key> {
    fn find(&self, demand: Key) -> Option<usize>;
    fn reserve_one(&mut self) -> bool;
    fn record(&mut self, demand: Key, table: usize);
}

impl<Key: Eq + Hash> DemandMap<Key> for HashMap<Key, usize> {
    fn find(&self, demand: Key) -> Option<usize> {
        self.get(&demand).copied()
    }

    fn reserve_one(&mut self) -> bool {
        self.try_reserve(1).is_ok()
    }

    fn record(&mut self, demand: Key, table: usize) {
        self.insert(demand, table);
    }
}

pub trait TableEntry<Key>: Sized {
    fn reserve_one(tables: &mut Vec<Self>) -> bool;
    fn empty(demand: Key) -> Self;
}

pub enum Resolved {
    Known(usize),
    Opened { table: usize, activations: usize },
}

/// A previously issued demand uses its existing table. A new demand
/// reserves space and checks its activation ticket before installing it.
pub fn demand<Key: Copy, Table: TableEntry<Key>, Index: DemandMap<Key>>(
    key: Key,
    tables: &mut Vec<Table>,
    ids: &mut Index,
    activations: usize,
    next_ticket: u64,
) -> Option<Resolved> {
    if let Some(table) = ids.find(key) {
        return Some(Resolved::Known(table));
    }
    let Some(owed) = activations.checked_add(1) else {
        return None;
    };
    let table = tables.len();
    if next_ticket == u64::MAX
        || table == usize::MAX
        || !Table::reserve_one(tables)
        || !ids.reserve_one()
    {
        return None;
    }
    let entry = Table::empty(key);
    ids.record(key, table);
    tables.push(entry);
    Some(Resolved::Opened {
        table,
        activations: owed,
    })
}

pub trait ActivateWork {
    fn activate(table: usize) -> Self;
}

/// A new table installs its activation in the same operation. A reused
/// table keeps its current cursor and queue position.
pub fn demand_active<
    Key: Copy,
    Table: TableEntry<Key>,
    Index: DemandMap<Key>,
    Work: ActivateWork,
    Queue: crate::queue::Fifo<crate::queue::Ticketed<Work>>,
>(
    key: Key,
    tables: &mut Vec<Table>,
    ids: &mut Index,
    activations: &mut usize,
    pending: &mut Queue,
    ticket: &mut u64,
) -> Option<usize> {
    let Some(resolved) = demand(key, tables, ids, *activations, *ticket) else {
        return None;
    };
    match resolved {
        Resolved::Known(table) => Some(table),
        Resolved::Opened {
            table,
            activations: owed,
        } => {
            let Some(next) = crate::queue::schedule(pending, *ticket, Work::activate(table)) else {
                return None;
            };
            *ticket = next;
            *activations = owed;
            Some(table)
        }
    }
}
