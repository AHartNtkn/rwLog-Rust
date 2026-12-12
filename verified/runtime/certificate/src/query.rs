//! The public family gate. Only an accepted exact family can settle the
//! query ahead of the protected lane.

use crate::answer::SpanReadout;
use crate::family::{self, FamilyClaim, FamilyId, FamilyNode};
use crate::gate::{AdmittedSource, Advance, Query as Protected, Status};
use crate::ground::{Declarations, Scope};
use rwlog_term::Node;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExactAnswer {
    Span(SpanReadout),
    Family(FamilyId),
}

#[derive(Clone, Copy)]
struct PublishedFamily {
    root: FamilyId,
    index: usize,
    end: usize,
}

pub struct Query {
    protected: Protected,
    declarations: Declarations,
    family: Option<FamilyClaim>,
    exact: Option<PublishedFamily>,
}

impl Query {
    pub fn new(source: AdmittedSource) -> Self {
        Self {
            protected: source.protected,
            declarations: source.declarations,
            family: None,
            exact: None,
        }
    }

    pub fn scope(&self) -> Scope<'_> {
        Scope {
            input: self.protected.input(),
            sorts: &self.declarations,
        }
    }

    fn admit(&mut self, work: usize, proposal: Option<FamilyClaim>) {
        if work > 0 && self.family.is_none() {
            if let Some(claim) = proposal {
                if family::check(self.scope(), &claim) {
                    self.family = Some(claim);
                }
            }
        }
    }

    pub fn advance(
        &mut self,
        work: usize,
        graph_available: bool,
        proposal: Option<FamilyClaim>,
    ) -> Advance {
        self.admit(work, proposal);
        self.service(work, graph_available)
    }

    fn service(&mut self, work: usize, graph_available: bool) -> Advance {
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
            if let Some(checked) = &self.family {
                let index = self.protected.published_len();
                if let Some(root) = checked.entries.len().checked_sub(1) {
                    let root = FamilyId(root);
                    let size = family::publication_size(checked, root);
                    if let Some(end) = index.checked_add(size) {
                        self.exact = Some(PublishedFamily { root, index, end });
                        return Advance {
                            status: Status::Complete,
                            spent: 1,
                            first: index,
                            end,
                            graph_slots: 1,
                        };
                    }
                }
            }
        }
        self.protected.advance(work, graph_available)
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
            if index == exact.index && index < exact.end {
                return Some(ExactAnswer::Family(exact.root));
            }
        }
        match self.protected.read_answer(index) {
            Some(span) => Some(ExactAnswer::Span(span)),
            None => None,
        }
    }

    pub fn family_node(&self, id: FamilyId) -> Option<FamilyNode> {
        if self.exact.is_some() {
            if let Some(checked) = &self.family {
                if let Some(entry) = checked.entries.get(id.0) {
                    return Some(entry.node);
                }
            }
        }
        None
    }

    pub fn ground_pair(&self, id: FamilyId, index: usize) -> Option<(usize, usize)> {
        if self.exact.is_some() {
            if let Some(checked) = &self.family {
                return family::ground_pair(checked, id, index);
            }
        }
        None
    }

    pub fn contains(
        &self,
        id: FamilyId,
        nodes: &[Node],
        pair: (usize, usize),
        fuel: usize,
    ) -> Option<bool> {
        if self.exact.is_some() {
            if let Some(checked) = &self.family {
                return crate::family_membership::contains(
                    checked, nodes, id, pair.0, pair.1, fuel,
                );
            }
        }
        None
    }

    pub fn nodes(&self) -> &[Node] {
        self.protected.nodes()
    }
}
