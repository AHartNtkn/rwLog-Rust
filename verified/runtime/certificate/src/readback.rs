//! Resumable term readback into one dense output scope per span.

use crate::machine::{Input, Row};
use crate::source::{TermRecord, APPLICATION, SYMBOL, VARIABLE};
use rwlog_term::{hop, Head, Hop, Node, TermId, View};

pub(super) fn take_last<T: Copy>(items: &mut Vec<T>) -> Option<T> {
    if items.is_empty() {
        return None;
    }
    let index = items.len() - 1;
    let item = items[index];
    items.resize(index, item);
    Some(item)
}

fn same_node(left: Node, right: Node) -> bool {
    match (left, right) {
        (Node::Var(a), Node::Var(b)) | (Node::Sym(a), Node::Sym(b)) => a == b,
        (Node::App(f, x), Node::App(g, y)) => f == g && x == y,
        _ => false,
    }
}

pub(super) enum Scope {
    Source,
    Solved(Vec<Option<View>>),
}

fn source_head(terms: &[TermRecord], view: View) -> Option<Head> {
    let Some(&(tag, first, second)) = terms.get(view.term) else {
        return None;
    };
    match tag {
        VARIABLE => Some(Head::Var(first)),
        SYMBOL => Some(Head::Sym(first)),
        APPLICATION if first < view.term && second < view.term => Some(Head::App(
            View {
                term: first,
                offset: 0,
            },
            View {
                term: second,
                offset: 0,
            },
        )),
        _ => None,
    }
}

impl Scope {
    fn inspect(&self, source: &[TermRecord], nodes: &[Node], view: View) -> Option<Hop> {
        match self {
            Self::Source => match source_head(source, view) {
                Some(head) => Some(Hop::Ready(head)),
                None => None,
            },
            Self::Solved(bindings) => match hop(nodes, bindings, view) {
                Ok(value) => Some(value),
                Err(_) => None,
            },
        }
    }
}

#[derive(Clone, Copy)]
enum Frame {
    Visit(View),
    Apply(View),
}

#[derive(Clone, Copy)]
enum TermPhase {
    Stack,
    Memo(View, usize),
    Inspect(View, View),
    Variable(View, usize, usize),
    Intern(View, Node, usize),
}

struct Reifier {
    phase: TermPhase,
    stack: Vec<Frame>,
    values: Vec<TermId>,
    memo: Vec<(View, TermId)>,
    names: Vec<usize>,
}

enum TermStep {
    Pending,
    Ready(TermId),
    Malformed,
}

impl Reifier {
    fn new() -> Self {
        Self {
            phase: TermPhase::Stack,
            stack: Vec::new(),
            values: Vec::new(),
            memo: Vec::new(),
            names: Vec::new(),
        }
    }

    fn record(&mut self, root: View, result: TermId) {
        self.memo.push((root, result));
        self.values.push(result);
        self.phase = TermPhase::Stack;
    }

    fn step(&mut self, scope: &Scope, source: &[TermRecord], nodes: &mut Vec<Node>) -> TermStep {
        match self.phase {
            TermPhase::Stack => match take_last(&mut self.stack) {
                None => {
                    return match take_last(&mut self.values) {
                        Some(term) => TermStep::Ready(term),
                        None => TermStep::Malformed,
                    }
                }
                Some(Frame::Visit(view)) => self.phase = TermPhase::Memo(view, 0),
                Some(Frame::Apply(view)) => {
                    let Some(x) = take_last(&mut self.values) else {
                        return TermStep::Malformed;
                    };
                    let Some(f) = take_last(&mut self.values) else {
                        return TermStep::Malformed;
                    };
                    self.phase = TermPhase::Intern(view, Node::App(f, x), 0);
                }
            },
            TermPhase::Memo(view, at) => match self.memo.get(at) {
                Some(&(key, value)) if key.term == view.term && key.offset == view.offset => {
                    self.values.push(value);
                    self.phase = TermPhase::Stack;
                }
                Some(_) => self.phase = TermPhase::Memo(view, at + 1),
                None => self.phase = TermPhase::Inspect(view, view),
            },
            TermPhase::Inspect(original, view) => match scope.inspect(source, nodes, view) {
                Some(Hop::Link(next)) => self.phase = TermPhase::Inspect(original, next),
                Some(Hop::Ready(Head::Var(slot))) => {
                    self.phase = TermPhase::Variable(original, slot, 0)
                }
                Some(Hop::Ready(Head::Sym(symbol))) => {
                    self.phase = TermPhase::Intern(original, Node::Sym(symbol), 0);
                }
                Some(Hop::Ready(Head::App(left, right))) => {
                    self.stack.push(Frame::Apply(original));
                    self.stack.push(Frame::Visit(right));
                    self.stack.push(Frame::Visit(left));
                    self.phase = TermPhase::Stack;
                }
                None => return TermStep::Malformed,
            },
            TermPhase::Variable(view, original, at) => match self.names.get(at) {
                Some(&slot) if slot == original => {
                    self.phase = TermPhase::Intern(view, Node::Var(at), 0)
                }
                Some(_) => self.phase = TermPhase::Variable(view, original, at + 1),
                None => {
                    self.names.push(original);
                    self.phase = TermPhase::Intern(view, Node::Var(at), 0);
                }
            },
            TermPhase::Intern(view, node, at) => match nodes.get(at) {
                Some(&found) if same_node(found, node) => self.record(view, at),
                Some(_) => self.phase = TermPhase::Intern(view, node, at + 1),
                None => {
                    nodes.push(node);
                    self.record(view, at);
                }
            },
        }
        TermStep::Pending
    }
}

#[derive(Clone, Copy)]
pub(super) struct GuardRange {
    pub(super) first: usize,
    pub(super) end: usize,
    pub(super) offset: usize,
}

impl GuardRange {
    pub(super) fn empty() -> Self {
        Self {
            first: 0,
            end: 0,
            offset: 0,
        }
    }
}

#[derive(Clone, Copy)]
enum Root {
    Left,
    Right,
    First(usize),
    Second(usize),
    Done,
}

pub(super) struct Readback {
    reifier: Reifier,
    scope: Scope,
    left: View,
    right: View,
    first: GuardRange,
    second: GuardRange,
    root: Root,
    running: bool,
    append_guard: Option<(TermId, usize)>,
    row: Row,
}

pub(super) enum ReadStep {
    Pending,
    Ready(Row),
    Malformed,
}

impl Readback {
    pub(super) fn new(
        scope: Scope,
        left: View,
        right: View,
        first: GuardRange,
        second: GuardRange,
        output_guard_start: usize,
    ) -> Self {
        Self {
            reifier: Reifier::new(),
            scope,
            left,
            right,
            first,
            second,
            root: Root::Left,
            running: false,
            append_guard: None,
            row: Row {
                left: 0,
                right: 0,
                width: 0,
                visible_width: 0,
                first_guard: output_guard_start,
                end_guard: output_guard_start,
            },
        }
    }

    fn guard_view(
        &self,
        input: &Input,
        guards: &[usize],
        at: usize,
        offset: usize,
    ) -> Option<View> {
        let values = match &self.scope {
            Scope::Source => &input.guards[..],
            Scope::Solved(_) => guards,
        };
        match values.get(at) {
            Some(&term) => Some(View { term, offset }),
            None => None,
        }
    }

    fn root_view(&self, input: &Input, guards: &[usize]) -> Option<View> {
        match self.root {
            Root::Left => Some(self.left),
            Root::Right => Some(self.right),
            Root::First(at) => self.guard_view(input, guards, at, self.first.offset),
            Root::Second(at) => self.guard_view(input, guards, at, self.second.offset),
            Root::Done => None,
        }
    }

    pub(super) fn step(
        &mut self,
        input: &Input,
        nodes: &mut Vec<Node>,
        guards: &mut Vec<usize>,
    ) -> ReadStep {
        // Deduplicate the canonical handles within this row in source order.
        if let Some((term, scan)) = self.append_guard {
            if scan == guards.len() {
                guards.push(term);
                self.append_guard = None;
            } else if guards[scan] == term {
                self.append_guard = None;
            } else {
                self.append_guard = Some((term, scan + 1));
            }
            return ReadStep::Pending;
        }
        match self.root {
            Root::First(at) if at == self.first.end => {
                self.root = Root::Second(self.second.first);
                return ReadStep::Pending;
            }
            Root::Second(at) if at == self.second.end => {
                self.root = Root::Done;
                return ReadStep::Pending;
            }
            Root::Done => {
                self.row.width = self.reifier.names.len();
                self.row.end_guard = guards.len();
                return ReadStep::Ready(self.row);
            }
            _ => {}
        }
        if !self.running {
            let Some(view) = self.root_view(input, guards) else {
                return ReadStep::Malformed;
            };
            self.reifier.stack.push(Frame::Visit(view));
            self.running = true;
            return ReadStep::Pending;
        }
        let term = match self.reifier.step(&self.scope, &input.terms, nodes) {
            TermStep::Pending => return ReadStep::Pending,
            TermStep::Malformed => return ReadStep::Malformed,
            TermStep::Ready(term) => term,
        };
        self.running = false;
        self.root = match self.root {
            Root::Left => {
                self.row.left = term;
                Root::Right
            }
            Root::Right => {
                self.row.right = term;
                self.row.visible_width = self.reifier.names.len();
                Root::First(self.first.first)
            }
            Root::First(at) => {
                self.append_guard = Some((term, self.row.first_guard));
                Root::First(at + 1)
            }
            Root::Second(at) => {
                self.append_guard = Some((term, self.row.first_guard));
                Root::Second(at + 1)
            }
            Root::Done => return ReadStep::Malformed,
        };
        ReadStep::Pending
    }
}
