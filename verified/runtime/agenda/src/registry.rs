//! Indexed lookup and allocation of scoped producer tables.

use std::collections::HashMap;
use std::hash::Hash;

use crate::completion::Input;
use crate::delivery::{register_active, Consumer, DeliveryError, DeliveryWork, Reader};
use crate::Outstanding;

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

/// The physical producer and reader selected by a keyed subscription.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Registration {
    pub source: usize,
    pub reader: usize,
    pub consumer: Consumer,
    pub retained: usize,
}

impl From<Registration> for Input {
    fn from(registration: Registration) -> Self {
        Self {
            source: registration.source,
            reader: registration.reader,
        }
    }
}

pub trait TableReaders {
    fn retained(&self) -> usize;
    fn closed(&self) -> bool;
    fn readers_mut(&mut self) -> &mut Vec<Reader<Consumer>>;
}

pub trait TableRows<Row> {
    fn rows(&self) -> &[Row];
}

/// Read a retained payload by its physical table and row addresses.
pub fn retained_row<Row, Table: TableRows<Row>>(
    tables: &[Table],
    source: usize,
    index: usize,
) -> Option<&Row> {
    if source >= tables.len() {
        return None;
    }
    let rows = tables[source].rows();
    if index >= rows.len() {
        return None;
    }
    Some(&rows[index])
}

/// Read both frontiers from the same physical producer slot.
pub fn source_progress<Table: TableReaders>(
    tables: &[Table],
    source: usize,
) -> Result<(bool, usize), DeliveryError> {
    if source >= tables.len() {
        return Err(DeliveryError::Invalid);
    }
    let table = &tables[source];
    Ok((table.closed(), table.retained()))
}

/// Read the root slot installed by startup. A failed startup can leave it absent.
pub fn query_progress<Table: TableReaders>(
    tables: &[Table],
    root: Option<usize>,
) -> Result<(bool, usize), DeliveryError> {
    match root {
        Some(source) => source_progress(tables, source),
        None => Ok((false, 0)),
    }
}

/// Find or allocate the keyed producer and register the reader on that table.
/// Both the first activation and any catch-up use the shared FIFO.
pub fn subscribe<
    Key: Copy,
    Table: TableEntry<Key> + TableReaders,
    Index: DemandMap<Key>,
    Work: ActivateWork + DeliveryWork,
    Queue: crate::queue::Fifo<crate::queue::Ticketed<Work>>,
>(
    key: Key,
    consumer: Consumer,
    tables: &mut Vec<Table>,
    ids: &mut Index,
    outstanding: &mut Outstanding,
    pending: &mut Queue,
    ticket: &mut u64,
) -> Result<Registration, DeliveryError> {
    let Some(source) = demand_active(
        key,
        tables,
        ids,
        &mut outstanding.activations,
        pending,
        ticket,
    ) else {
        return Err(DeliveryError::Capacity);
    };
    if source >= tables.len() {
        return Err(DeliveryError::Invalid);
    }
    let table = &mut tables[source];
    let retained = table.retained();
    let registered = register_active(
        table.readers_mut(),
        retained,
        source,
        consumer,
        &mut outstanding.deliveries,
        pending,
        ticket,
    )?;
    Ok(Registration {
        source,
        reader: registered.reader,
        consumer,
        retained,
    })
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
