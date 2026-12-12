//! Local mutations for the scheduler's retained rows and reader prefixes.

use crate::completion::{check_table, TableClosure};
use crate::queue::{schedule, Fifo, Ticketed};
use crate::{consume_cursor, resume_prefix, CursorStep, Outstanding};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeliveryError {
    Invalid,
    Capacity,
}

pub trait DeliveryWork: Sized {
    fn consume(source: usize, reader: usize) -> Self;
    fn wake(source: usize, next: usize, limit: usize) -> Self;
    fn close_readers(source: usize, next: usize, limit: usize) -> Self;
}

pub struct Delivered<Route, Row> {
    pub consumed: Consumed,
    pub route: Route,
    pub row: Row,
}

/// Seal an idle producer and schedule its reader prefix before closing it.
pub fn seal_active<Work: DeliveryWork, Queue: Fifo<Ticketed<Work>>>(
    closed: &mut bool,
    row_work: usize,
    readers: usize,
    source: usize,
    pending: &mut Queue,
    ticket: &mut u64,
) -> Result<(), DeliveryError> {
    if row_work != 0 {
        return Err(DeliveryError::Invalid);
    }
    if *closed {
        return Ok(());
    }
    if readers != 0 {
        *ticket = schedule(pending, *ticket, Work::close_readers(source, 0, readers))
            .ok_or(DeliveryError::Capacity)?;
    }
    *closed = true;
    Ok(())
}

/// Read one consumer in the snapshot captured when its producer sealed.
pub fn close_notice(
    readers: &[Reader<Consumer>],
    closed: bool,
    next: usize,
    limit: usize,
) -> Option<(usize, Option<usize>)> {
    if !closed || next >= limit || limit > readers.len() {
        return None;
    }
    Some((readers[next].route.target(), resume_prefix(next, limit)))
}

pub trait CloseReadersHost<Error> {
    fn closed_readers(&self, source: usize) -> Result<(&[Reader<Consumer>], bool), Error>;
    fn resume_close_readers(
        &mut self,
        source: usize,
        next: usize,
        limit: usize,
    ) -> Result<(), Error>;
}

/// Check one reader's target and resume the sealed prefix on the shared agenda.
pub fn service_close_readers<Error, Host>(
    host: &mut Host,
    source: usize,
    next: usize,
    limit: usize,
    invalid: Error,
) -> Result<(), Error>
where
    Host: CloseReadersHost<Error> + TableClosure<Error>,
{
    let (readers, closed) = host.closed_readers(source)?;
    let (target, resume) = close_notice(readers, closed, next, limit).ok_or(invalid)?;
    check_table(host, target)?;
    if let Some(after) = resume {
        host.resume_close_readers(source, after, limit)?;
    }
    Ok(())
}

/// Consume one row through the registered route and retain its payload.
pub fn consume_payload<Route: Copy, Row: Clone>(
    readers: &mut Vec<Reader<Route>>,
    rows: &[Row],
    reader: usize,
    debt: usize,
) -> Result<Delivered<Route, Row>, DeliveryError> {
    let consumed = consume_reader(readers, rows.len(), reader, debt)?;
    Ok(Delivered {
        route: readers[reader].route,
        row: rows[consumed.position.row].clone(),
        consumed,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Consumer {
    Probe {
        target: usize,
    },
    Forward {
        target: usize,
    },
    Transport {
        target: usize,
        left: usize,
        right: usize,
    },
    Hide {
        target: usize,
        count: usize,
    },
    JoinLeft {
        target: usize,
    },
    JoinRight {
        target: usize,
    },
}

impl Consumer {
    pub fn target(self) -> usize {
        match self {
            Self::Probe { target }
            | Self::Forward { target }
            | Self::Transport { target, .. }
            | Self::Hide { target, .. }
            | Self::JoinLeft { target }
            | Self::JoinRight { target } => target,
        }
    }
}

pub struct Arrival {
    pub opposite_limit: usize,
    pub scheduled_pairs: usize,
}

pub trait RelaySink<Row, Error> {
    fn closed(&self, target: usize) -> Result<bool, Error>;
    fn forward(&mut self, target: usize, row: Row) -> Result<(), Error>;
    fn transport(
        &mut self,
        target: usize,
        left: usize,
        right: usize,
        row: Row,
    ) -> Result<(), Error>;
    fn hide(&mut self, target: usize, count: usize, row: Row) -> Result<(), Error>;
    fn join(
        &mut self,
        target: usize,
        source: usize,
        index: usize,
        left: bool,
        row: Row,
    ) -> Result<Arrival, Error>;
    fn resume_reader(&mut self, source: usize, reader: usize) -> Result<(), Error>;
    fn check_target(&mut self, target: usize) -> Result<(), Error>;
}

fn submit<Row, Error, Sink: RelaySink<Row, Error>>(
    sink: &mut Sink,
    target: usize,
    source: usize,
    index: usize,
    route: Consumer,
    row: Row,
) -> Result<Option<Arrival>, Error> {
    if sink.closed(target)? {
        return Ok(None);
    }
    match route {
        Consumer::Probe { .. } => (),
        Consumer::Forward { target } => sink.forward(target, row)?,
        Consumer::Transport {
            target,
            left,
            right,
        } => sink.transport(target, left, right, row)?,
        Consumer::Hide { target, count } => sink.hide(target, count, row)?,
        Consumer::JoinLeft { target } => {
            return Ok(Some(sink.join(target, source, index, true, row)?))
        }
        Consumer::JoinRight { target } => {
            return Ok(Some(sink.join(target, source, index, false, row)?))
        }
    }
    Ok(None)
}

/// Route a consumed row to its registered destination and account for the
/// remaining reader prefix on the same agenda.
pub fn relay<Row, Error, Sink: RelaySink<Row, Error>>(
    sink: &mut Sink,
    source: usize,
    reader: usize,
    delivered: Delivered<Consumer, Row>,
) -> Result<Option<Arrival>, Error> {
    let position = delivered.consumed.position;
    let target = delivered.route.target();
    let arrival = submit(
        sink,
        target,
        source,
        position.row,
        delivered.route,
        delivered.row,
    )?;
    if position.more {
        sink.resume_reader(source, reader)?;
    } else {
        sink.check_target(target)?;
    }
    Ok(arrival)
}

pub trait RegisteredRead<Row, Error> {
    fn take_payload(
        &mut self,
        source: usize,
        reader: usize,
    ) -> Result<Delivered<Consumer, Row>, Error>;
    fn record_deliveries(&mut self, remaining: usize);
}

/// Apply an installed reader's delivery and return the actual cursor step.
pub fn consume_active<Row, Error, Host>(
    host: &mut Host,
    source: usize,
    reader: usize,
) -> Result<(CursorStep, Option<Arrival>), Error>
where
    Host: RegisteredRead<Row, Error> + RelaySink<Row, Error>,
{
    let delivered = host.take_payload(source, reader)?;
    let position = delivered.consumed.position;
    host.record_deliveries(delivered.consumed.debt);
    let arrival = relay(host, source, reader, delivered)?;
    Ok((position, arrival))
}

/// Apply one wake and schedule the reader and scanner successors in FIFO order.
pub fn service_wake<Route, Work: DeliveryWork, Queue: Fifo<Ticketed<Work>>>(
    readers: &mut Vec<Reader<Route>>,
    rows: usize,
    source: usize,
    next: usize,
    limit: usize,
    pending: &mut Queue,
    ticket: &mut u64,
) -> Result<Woken, DeliveryError> {
    let outcome = wake_reader_checked(readers, rows, next, limit, *ticket)?;
    if outcome.armed {
        *ticket = schedule(pending, *ticket, Work::consume(source, next))
            .ok_or(DeliveryError::Capacity)?;
    }
    if let Some(after) = outcome.successor {
        *ticket = schedule(pending, *ticket, Work::wake(source, after, limit))
            .ok_or(DeliveryError::Capacity)?;
    }
    Ok(outcome)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Reader<Route> {
    pub route: Route,
    pub next: usize,
    pub queued: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Registered {
    pub reader: usize,
    pub queued: bool,
    pub debt: usize,
}

fn blocks_registration(retained: usize, ticket: u64) -> bool {
    ticket == u64::MAX && retained > 0
}

/// Register a route and immediately schedule its retained prefix when present.
pub fn register_active<Route, Work: DeliveryWork, Queue: Fifo<Ticketed<Work>>>(
    readers: &mut Vec<Reader<Route>>,
    retained: usize,
    source: usize,
    route: Route,
    debt: &mut usize,
    pending: &mut Queue,
    ticket: &mut u64,
) -> Result<Registered, DeliveryError> {
    if blocks_registration(retained, *ticket) {
        return Err(DeliveryError::Capacity);
    }
    let registered = register(readers, retained, route, *debt)?;
    *debt = registered.debt;
    if registered.queued {
        *ticket = schedule(pending, *ticket, Work::consume(source, registered.reader))
            .ok_or(DeliveryError::Capacity)?;
    }
    Ok(registered)
}

/// Append a reader and reserve its entire retained prefix.
pub fn register<Route>(
    readers: &mut Vec<Reader<Route>>,
    retained: usize,
    route: Route,
    debt: usize,
) -> Result<Registered, DeliveryError> {
    let reader = readers.len();
    let Some(debt) = debt.checked_add(retained) else {
        return Err(DeliveryError::Capacity);
    };
    if reader == usize::MAX {
        return Err(DeliveryError::Capacity);
    }
    let queued = retained > 0;
    readers.push(Reader {
        route,
        next: 0,
        queued,
    });
    Ok(Registered {
        reader,
        queued,
        debt,
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Publication {
    Duplicate,
    Appended { row: usize, readers: usize },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Committed {
    pub updated: Outstanding,
    pub publication: Publication,
}

/// Complete one publication obligation. A fresh leaf appends exactly
/// one row and reserves each existing reader's wake obligation.
pub fn commit_publication<Row>(
    rows: &mut Vec<Row>,
    leaf: &mut Option<usize>,
    readers: usize,
    row: Row,
    debt: Outstanding,
) -> Result<Committed, DeliveryError> {
    let Some(publications) = debt.publications.checked_sub(1) else {
        return Err(DeliveryError::Invalid);
    };
    if let Some(_) = *leaf {
        return Ok(Committed {
            updated: Outstanding {
                publications,
                ..debt
            },
            publication: Publication::Duplicate,
        });
    }
    let Some(deliveries) = debt.deliveries.checked_add(readers) else {
        return Err(DeliveryError::Capacity);
    };
    let index = rows.len();
    if index == usize::MAX {
        return Err(DeliveryError::Capacity);
    }
    rows.push(row);
    *leaf = Some(index);
    Ok(Committed {
        updated: Outstanding {
            publications,
            deliveries,
            ..debt
        },
        publication: Publication::Appended {
            row: index,
            readers,
        },
    })
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Woken {
    pub armed: bool,
    pub successor: Option<usize>,
}

fn wake_ticket_count(armed: bool, successor: Option<usize>) -> u64 {
    let consume = if armed { 1 } else { 0 };
    let continue_scan = if successor.is_some() { 1 } else { 0 };
    consume + continue_scan
}

/// A wake commits its flag only when every required successor fits.
fn wake_reader_checked<Route>(
    readers: &mut Vec<Reader<Route>>,
    rows: usize,
    next: usize,
    limit: usize,
    ticket: u64,
) -> Result<Woken, DeliveryError> {
    if next >= limit || limit > readers.len() {
        return Err(DeliveryError::Invalid);
    }
    let successor = resume_prefix(next, limit);
    let reader = &mut readers[next];
    let armed = if reader.next < rows {
        !reader.queued
    } else {
        false
    };
    if ticket
        .checked_add(wake_ticket_count(armed, successor))
        .is_none()
    {
        return Err(DeliveryError::Capacity);
    }
    reader.queued |= armed;
    Ok(Woken { armed, successor })
}

/// Arm the selected reader if it is dormant with unread rows.
/// Preserve the exact remaining part of the publication's reader prefix.
pub fn wake_reader<Route>(
    readers: &mut Vec<Reader<Route>>,
    rows: usize,
    next: usize,
    limit: usize,
) -> Result<Woken, DeliveryError> {
    wake_reader_checked(readers, rows, next, limit, 0)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Consumed {
    pub position: CursorStep,
    pub debt: usize,
}

/// Advance one live cursor, retaining its route and the immutable row index.
pub fn consume_reader<Route>(
    readers: &mut Vec<Reader<Route>>,
    rows: usize,
    index: usize,
    debt: usize,
) -> Result<Consumed, DeliveryError> {
    if index >= readers.len() {
        return Err(DeliveryError::Invalid);
    }
    let reader = &mut readers[index];
    if !reader.queued {
        return Err(DeliveryError::Invalid);
    }
    let Some(position) = consume_cursor(reader.next, rows) else {
        return Err(DeliveryError::Invalid);
    };
    let Some(debt) = debt.checked_sub(1) else {
        return Err(DeliveryError::Invalid);
    };
    reader.next = position.next;
    reader.queued = position.more;
    Ok(Consumed { position, debt })
}
