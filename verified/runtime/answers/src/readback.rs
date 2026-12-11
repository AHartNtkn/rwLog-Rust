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
