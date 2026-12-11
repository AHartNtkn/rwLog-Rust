//! Bounded traversal of indexed scoped terms and alpha-renaming.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Alpha {
    Retained(usize),
    Fresh(usize),
    Invalid,
}

pub(crate) fn alpha(previous: Option<usize>, assigned: usize) -> Alpha {
    match previous {
        Some(slot) if slot < assigned => Alpha::Retained(slot),
        Some(_) => Alpha::Invalid,
        None => Alpha::Fresh(assigned),
    }
}

use crate::AnswerError;
use rwlog_term::{Head, Hop, View};

pub(crate) trait AlphaIndex {
    fn name(&self, source: usize) -> Option<usize>;
    fn allocated(&self) -> usize;
    fn record(&mut self, source: usize, local: usize) -> Result<(), AnswerError>;
}

pub(crate) fn local_slot<Index: AlphaIndex>(
    names: &mut Index,
    source: usize,
) -> Result<usize, AnswerError> {
    match alpha(names.name(source), names.allocated()) {
        Alpha::Retained(existing) => Ok(existing),
        Alpha::Fresh(local) => {
            names.record(source, local)?;
            Ok(local)
        }
        Alpha::Invalid => Err(AnswerError::Malformed),
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Frame<K> {
    Enter(K),
    Follow {
        original: K,
        cursor: K,
    },
    Exit {
        original: K,
        resolved: K,
        left: K,
        right: K,
    },
}

pub(crate) enum Root<K> {
    Link(K),
    Variable(usize),
    Symbol,
    Application(K, K),
}

pub(crate) fn root_from_hop(hop: Hop) -> Root<View> {
    match hop {
        Hop::Link(next) => Root::Link(next),
        Hop::Ready(Head::Var(slot)) => Root::Variable(slot),
        Hop::Ready(Head::Sym(_)) => Root::Symbol,
        Hop::Ready(Head::App(left, right)) => Root::Application(left, right),
    }
}

pub(crate) trait ReadStore<K> {
    fn lookup(&self, key: K) -> Option<usize>;
    fn inspect(&self, key: K) -> Result<Root<K>, AnswerError>;
    fn remember(&mut self, key: K, value: usize) -> Result<(), AnswerError>;
    fn variable(&mut self, original: K, cursor: K, slot: usize) -> Result<(), AnswerError>;
    fn symbol(&mut self, original: K, cursor: K) -> Result<(), AnswerError>;
    fn application(
        &mut self,
        original: K,
        cursor: K,
        left: usize,
        right: usize,
    ) -> Result<(), AnswerError>;
    fn push(stack: &mut Vec<Frame<K>>, frame: Frame<K>) -> Result<(), AnswerError>;
}

/// Cache the resolved handle under both views along the same binding path.
pub(crate) fn save<Store: ReadStore<View>>(
    store: &mut Store,
    original: View,
    resolved: View,
    term: usize,
) -> Result<(), AnswerError> {
    if original.term != resolved.term || original.offset != resolved.offset {
        store.remember(resolved, term)?;
    }
    store.remember(original, term)
}

fn take_last<K: Copy>(stack: &mut Vec<Frame<K>>) -> Option<Frame<K>> {
    if stack.is_empty() {
        return None;
    }
    let last = stack.len() - 1;
    let item = stack[last];
    stack.resize(last, item);
    Some(item)
}

fn process_active<K: Copy, S: ReadStore<K>>(
    pending: &mut Vec<Frame<K>>,
    store: &mut S,
) -> Result<(), AnswerError> {
    match take_last(pending).ok_or(AnswerError::Malformed)? {
        Frame::Enter(original) => match store.lookup(original) {
            Some(_) => {}
            None => S::push(
                pending,
                Frame::Follow {
                    original,
                    cursor: original,
                },
            )?,
        },
        Frame::Follow { original, cursor } => {
            if let Some(cached) = store.lookup(cursor) {
                store.remember(original, cached)?;
            } else {
                match store.inspect(cursor)? {
                    Root::Link(next) => S::push(
                        pending,
                        Frame::Follow {
                            original,
                            cursor: next,
                        },
                    )?,
                    Root::Variable(slot) => store.variable(original, cursor, slot)?,
                    Root::Symbol => store.symbol(original, cursor)?,
                    Root::Application(left, right) => {
                        S::push(
                            pending,
                            Frame::Exit {
                                original,
                                resolved: cursor,
                                left,
                                right,
                            },
                        )?;
                        S::push(pending, Frame::Enter(right))?;
                        S::push(pending, Frame::Enter(left))?;
                    }
                }
            }
        }
        Frame::Exit {
            original,
            resolved,
            left,
            right,
        } => {
            let left = store.lookup(left).ok_or(AnswerError::Malformed)?;
            let right = store.lookup(right).ok_or(AnswerError::Malformed)?;
            store.application(original, resolved, left, right)?;
        }
    }
    Ok(())
}

/// Consume one retained stack item. A previously completed root returns
/// its existing arena handle in the same ticket.
pub(crate) fn service<K: Copy, S: ReadStore<K>>(
    pending: &mut Vec<Frame<K>>,
    store: &mut S,
    root: K,
) -> Result<Option<usize>, AnswerError> {
    if pending.is_empty() {
        if let Some(cached) = store.lookup(root) {
            return Ok(Some(cached));
        }
        S::push(pending, Frame::Enter(root))?;
    }
    process_active(pending, store)?;
    if pending.is_empty() {
        Ok(Some(store.lookup(root).ok_or(AnswerError::Malformed)?))
    } else {
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alpha_checks_existing_codes_before_reuse() {
        assert_eq!(alpha(Some(1), 2), Alpha::Retained(1));
        assert_eq!(alpha(Some(2), 2), Alpha::Invalid);
        assert_eq!(alpha(None, 2), Alpha::Fresh(2));
    }
}

#[derive(Clone, Copy, Default)]
pub(crate) struct RowCursor {
    pub(crate) column: usize,
    pub(crate) constraint: usize,
}

pub(crate) enum Destination {
    Column(usize),
    Constraint,
}

pub(crate) struct RowItem<K> {
    root: K,
    destination: Destination,
    after: RowCursor,
}

pub(crate) trait RowSink<K, Row> {
    fn reify(&mut self, root: K) -> Result<Option<usize>, AnswerError>;
    fn column(&mut self, slot: usize, value: usize) -> Result<(), AnswerError>;
    fn constraint(&mut self, value: usize) -> Result<(), AnswerError>;
    fn finish(&mut self) -> Row;
}

fn next_root<K: Copy>(
    columns: &[(usize, K)],
    constraints: &[K],
    cursor: RowCursor,
) -> Option<RowItem<K>> {
    if let Some(&(slot, root)) = columns.get(cursor.column) {
        Some(RowItem {
            root,
            destination: Destination::Column(slot),
            after: RowCursor {
                column: cursor.column + 1,
                ..cursor
            },
        })
    } else if let Some(&root) = constraints.get(cursor.constraint) {
        Some(RowItem {
            root,
            destination: Destination::Constraint,
            after: RowCursor {
                constraint: cursor.constraint + 1,
                ..cursor
            },
        })
    } else {
        None
    }
}

/// Hold the current root across pauses. Advance the cursor only after
/// committing its handle to the output row.
pub(crate) fn service_row<K: Copy, Row, S: RowSink<K, Row>>(
    sink: &mut S,
    columns: &[(usize, K)],
    constraints: &[K],
    cursor: &mut RowCursor,
) -> Result<Option<Row>, AnswerError> {
    let Some(item) = next_root(columns, constraints, *cursor) else {
        return Ok(Some(sink.finish()));
    };
    let Some(value) = sink.reify(item.root)? else {
        return Ok(None);
    };
    match item.destination {
        Destination::Column(slot) => sink.column(slot, value)?,
        Destination::Constraint => sink.constraint(value)?,
    }
    *cursor = item.after;
    Ok(None)
}
