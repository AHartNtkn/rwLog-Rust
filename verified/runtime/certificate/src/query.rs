//! The public family gate. Only an accepted exact family can settle the
//! query ahead of the protected lane.

use crate::answer::SpanReadout;
use crate::family::{self, FamilyClaim, FamilyId, FamilyNode};
use crate::gate::{AdmittedSource, Advance as ProtectedAdvance, Query as Protected, Status};
use crate::ground::{Automaton, Scope};
use crate::source_index;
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

struct Admission {
    claim: FamilyClaim,
    progress: family::CheckState,
}

pub struct Advance {
    pub report: ProtectedAdvance,
    pub optimizer_slots: usize,
}

pub struct Query {
    protected: Protected,
    automaton: Automaton,
    family: Option<FamilyClaim>,
    exact: Option<PublishedFamily>,
    admission: Option<Admission>,
}

impl Query {
    pub fn new(source: AdmittedSource) -> Self {
        Self {
            protected: source.protected,
            automaton: source.automaton,
            family: None,
            exact: None,
            admission: None,
        }
    }

    pub fn scope(&self) -> Scope<'_> {
        Scope {
            input: self.protected.input(),
            automaton: &self.automaton,
        }
    }

    fn stage(&mut self, work: usize, proposal: Option<FamilyClaim>) {
        if work > 0 && self.family.is_none() && self.admission.is_none() {
            if let Some(claim) = proposal {
                self.admission = Some(Admission {
                    claim,
                    progress: family::CheckState::Table,
                });
            }
        }
    }

    fn check_offer(&mut self, slots: usize) {
        if slots == 0 {
            return;
        }
        let Some(mut admission) = self.admission.take() else {
            return;
        };
        match family::check(self.scope(), &admission.claim, admission.progress, slots) {
            family::CheckState::Accepted => self.family = Some(admission.claim),
            family::CheckState::Rejected => (),
            progress => {
                admission.progress = progress;
                self.admission = Some(admission);
            }
        }
    }

    pub fn advance(
        &mut self,
        work: usize,
        graph_available: bool,
        proposal: Option<FamilyClaim>,
    ) -> Advance {
        self.stage(work, proposal);
        let checking = self.admission.is_some();
        let report = self.service(work, graph_available || checking);
        let optimizer_slots = if !matches!(report.status, Status::Pending) {
            self.admission = None;
            0
        } else if checking {
            self.check_offer(report.graph_slots);
            0
        } else {
            report.graph_slots
        };
        Advance {
            report,
            optimizer_slots,
        }
    }

    fn service(&mut self, work: usize, graph_available: bool) -> ProtectedAdvance {
        if let Some(exact) = self.exact {
            return ProtectedAdvance {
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
                        return ProtectedAdvance {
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
                    self.protected.input(),
                    checked,
                    nodes,
                    id,
                    pair.0,
                    pair.1,
                    fuel,
                );
            }
        }
        None
    }

    pub fn source_node(&self, id: usize) -> Option<Node> {
        source_index::node_at(&self.protected.input().terms, id)
    }

    pub fn nodes(&self) -> &[Node] {
        self.protected.nodes()
    }
}
