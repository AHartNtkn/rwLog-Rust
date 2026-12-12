//! The public family gate. Unchecked proposals can consume one bounded
//! scheduling slot. Only an accepted exact family can replace the result.

use crate::answer::SpanReadout;
use crate::gate::{Advance, Query as Protected, Status};
use crate::recurrence::{self, RecurrenceClaim};
use rwlog_term::Node;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FamilyClaim {
    Recurrence(RecurrenceClaim),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExactAnswer {
    Span(SpanReadout),
    Recurrence(RecurrenceClaim),
}

#[derive(Clone, Copy)]
struct PublishedRecurrence {
    claim: RecurrenceClaim,
    index: usize,
    end: usize,
}

pub struct Query {
    protected: Protected,
    proposal: Option<FamilyClaim>,
    exact: Option<PublishedRecurrence>,
}

impl Query {
    pub fn new(protected: Protected, proposal: Option<FamilyClaim>) -> Self {
        Self {
            protected,
            proposal,
            exact: None,
        }
    }

    pub fn advance(&mut self, work: usize) -> Advance {
        if let Some(exact) = self.exact {
            return Advance {
                status: Status::Complete,
                spent: 0,
                first: exact.end,
                end: exact.end,
                graph_slots: 0,
            };
        }
        if work > 0 && matches!(self.protected.status(), Status::Pending) {
            if let Some(FamilyClaim::Recurrence(claim)) = self.proposal {
                self.proposal = None;
                let input = self.protected.input();
                let index = self.protected.published_len();
                if let Some(end) = index.checked_add(1) {
                    if recurrence::check(input, input.root, claim) {
                        self.exact = Some(PublishedRecurrence { claim, index, end });
                        return Advance {
                            status: Status::Complete,
                            spent: 1,
                            first: index,
                            end,
                            graph_slots: 1,
                        };
                    }
                }
                let mut advance = self.protected.advance(work - 1, false);
                advance.spent += 1;
                advance.graph_slots = 1;
                return advance;
            }
        }
        self.protected.advance(work, false)
    }

    pub fn status(&self) -> Status {
        if self.exact.is_some() {
            Status::Complete
        } else {
            self.protected.status()
        }
    }

    pub fn published_len(&self) -> usize {
        if let Some(exact) = self.exact {
            exact.end
        } else {
            self.protected.published_len()
        }
    }

    pub fn read_answer(&self, index: usize) -> Option<ExactAnswer> {
        if let Some(exact) = self.exact {
            if index == exact.index {
                return Some(ExactAnswer::Recurrence(exact.claim));
            }
        }
        match self.protected.read_answer(index) {
            Some(span) => Some(ExactAnswer::Span(span)),
            None => None,
        }
    }

    pub fn nodes(&self) -> &[Node] {
        self.protected.nodes()
    }
}
