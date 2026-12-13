//! The public family gate. Only an accepted exact family can settle the
//! query ahead of the protected lane.

use crate::answer::SpanReadout;
use crate::family::{self, FamilyClaim, FamilyId, FamilyNode};
use crate::family_spans::SpanCompiler;
use crate::family_view::{self, FamilyView};
use crate::gate::{AdmittedSource, Advance as ProtectedAdvance, Query as Protected, Status};
use crate::ground::{Automaton, Scope};
use crate::publication::{Ledger, Slot};
use crate::{source_index, table};
use rwlog_term::Node;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExactAnswer {
    Span(SpanReadout),
    Family(FamilyId),
}

pub enum Offer {
    Exact(FamilyClaim),
    Partial(table::TableClaim),
}

#[derive(Clone, Copy)]
struct PublishedFamily {
    root: FamilyId,
    index: usize,
    end: usize,
}

enum Admission {
    Exact(FamilyClaim, family::CheckState),
    Compile(FamilyClaim, SpanCompiler),
    Partial(table::TableClaim, table::CheckState),
}

fn check_rows(
    scope: Scope<'_>,
    snapshot: &table::TableClaim,
    mut progress: table::CheckState,
    mut slots: usize,
) -> table::CheckState {
    while slots > 0 {
        slots -= 1;
        progress = table::check_step(scope, snapshot, progress);
        if matches!(progress.scan, table::Scan::RowsDone | table::Scan::Rejected) {
            return progress;
        }
    }
    progress
}

fn without_facts(mut snapshot: table::TableClaim) -> table::TableClaim {
    snapshot.facts = Vec::new();
    snapshot.products = Vec::new();
    snapshot.clashes = Vec::new();
    snapshot.clash_paths = Vec::new();
    snapshot
}

pub struct Advance {
    pub report: ProtectedAdvance,
    pub optimizer_slots: usize,
    pub first: u128,
    pub end: u128,
}

pub struct Query {
    protected: Protected,
    automaton: Automaton,
    partial: Vec<FamilyClaim>,
    family: Option<FamilyClaim>,
    exact: Option<PublishedFamily>,
    admission: Option<Admission>,
    ledger: Ledger,
}

impl Query {
    pub fn new(source: AdmittedSource) -> Self {
        Self {
            protected: source.protected,
            automaton: source.automaton,
            family: None,
            exact: None,
            admission: None,
            partial: Vec::new(),
            ledger: Ledger::new(),
        }
    }

    pub fn scope(&self) -> Scope<'_> {
        Scope {
            input: self.protected.input(),
            automaton: &self.automaton,
        }
    }

    fn stage(&mut self, work: usize, proposal: Option<Offer>) {
        if work > 0 && self.family.is_none() && self.admission.is_none() {
            match proposal {
                Some(Offer::Exact(claim)) => {
                    self.admission = Some(Admission::Exact(claim, family::CheckState::Table));
                }
                Some(Offer::Partial(snapshot)) => {
                    self.admission = Some(Admission::Partial(snapshot, table::CheckState::new()));
                }
                None => (),
            }
        }
    }

    fn check_offer(&mut self, slots: usize) {
        if slots == 0 {
            return;
        }
        let Some(admission) = self.admission.take() else {
            return;
        };
        match admission {
            Admission::Exact(mut claim, progress) => {
                match family::check(self.scope(), &claim, progress, slots) {
                    family::CheckState::Accepted => {
                        claim.table = match claim.table {
                            Some(snapshot) => Some(without_facts(snapshot)),
                            None => None,
                        };
                        self.admission = Some(Admission::Compile(claim, SpanCompiler::new()));
                    }
                    family::CheckState::Rejected => (),
                    next => self.admission = Some(Admission::Exact(claim, next)),
                }
            }
            Admission::Compile(mut claim, mut compiler) => {
                if compiler.advance(self.protected.input(), &claim.entries, slots) {
                    claim.arena = Some(compiler.arena);
                    self.family = Some(claim);
                } else {
                    self.admission = Some(Admission::Compile(claim, compiler));
                }
            }
            Admission::Partial(snapshot, progress) => {
                let next = check_rows(self.scope(), &snapshot, progress, slots);
                match next.scan {
                    table::Scan::RowsDone => self.publish_partial(snapshot),
                    table::Scan::Rejected => (),
                    _ => self.admission = Some(Admission::Partial(snapshot, next)),
                }
            }
        }
    }

    fn publish_partial(&mut self, snapshot: table::TableClaim) {
        let input = self.protected.input();
        let Some(rows) = table::rows(&snapshot, input.root) else {
            return;
        };
        if rows.is_empty() {
            return;
        }
        let width = input.instructions.len();
        let Some(slot) = self.partial.len().checked_add(1) else {
            return;
        };
        let Some(index) = slot.checked_mul(width) else {
            return;
        };
        let mut entries = Vec::new();
        entries.push(family::ClaimEntry {
            instruction: input.root,
            node: FamilyNode::Table(input.root),
            keys: family::ColumnKeys {
                left: None,
                right: None,
            },
            empty_from: None,
            empty: false,
        });
        if self.ledger.record_family(FamilyId(index)).is_some() {
            self.partial
                .push(FamilyClaim::new(entries, Some(without_facts(snapshot))));
        }
    }

    pub fn advance(
        &mut self,
        work: usize,
        graph_available: bool,
        proposal: Option<Offer>,
    ) -> Advance {
        let first = self.ledger.len();
        let active = self.exact.is_none();
        self.stage(work, proposal);
        let checking = self.admission.is_some();
        let report = self.service(work, graph_available || checking);
        self.record_public(active, report);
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
            first,
            end: self.ledger.len(),
        }
    }

    fn record_public(&mut self, active: bool, report: ProtectedAdvance) {
        if active {
            if let Some(exact) = self.exact {
                if exact.index < exact.end {
                    let _ = self.ledger.record_family(exact.root);
                }
            } else {
                let _ = self.ledger.record_reference(report.first, report.end);
            }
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

    pub fn published_len(&self) -> u128 {
        self.ledger.len()
    }

    pub fn read_answer(&self, index: u128) -> Option<ExactAnswer> {
        match self.ledger.read(index) {
            Some(Slot::Reference(row)) => match self.protected.read_answer(row) {
                Some(span) => Some(ExactAnswer::Span(span)),
                None => None,
            },
            Some(Slot::Family(id)) => Some(ExactAnswer::Family(id)),
            None => None,
        }
    }

    fn family_at(&self, id: FamilyId) -> Option<(&FamilyClaim, FamilyId)> {
        let width = self.protected.input().instructions.len();
        if width == 0 {
            return None;
        }
        let slot = id.0 / width;
        if slot == 0 {
            if self.exact.is_some() {
                if let Some(claim) = &self.family {
                    return Some((claim, id));
                }
            }
        } else if let Some(claim) = self.partial.get(slot - 1) {
            return Some((claim, FamilyId(id.0 % width)));
        }
        None
    }

    pub fn family_node(&self, id: FamilyId) -> Option<FamilyNode> {
        let Some((claim, local)) = self.family_at(id) else {
            return None;
        };
        match claim.entries.get(local.0) {
            Some(entry) => Some(entry.node),
            None => None,
        }
    }

    pub fn ground_pair(&self, id: FamilyId, index: usize) -> Option<(usize, usize)> {
        let Some((claim, local)) = self.family_at(id) else {
            return None;
        };
        family::ground_pair(claim, local, index)
    }

    pub fn materialize(&self, id: FamilyId, work: usize) -> Option<FamilyView<'_>> {
        if work == 0 {
            return None;
        }
        let Some((claim, local)) = self.family_at(id) else {
            return None;
        };
        let Some(entry) = claim.entries.get(local.0) else {
            return None;
        };
        family_view::read(self.protected.input(), claim, local, entry.node)
    }

    pub fn contains(
        &self,
        id: FamilyId,
        nodes: &[Node],
        pair: (usize, usize),
        fuel: usize,
    ) -> Option<bool> {
        let Some((claim, local)) = self.family_at(id) else {
            return None;
        };
        crate::family_membership::contains(self.scope(), claim, nodes, local, pair.0, pair.1, fuel)
    }

    pub fn cardinality(&self, id: FamilyId) -> Option<crate::family_cardinality::FamilyCount<'_>> {
        let Some((claim, local)) = self.family_at(id) else {
            return None;
        };
        crate::family_cardinality::FamilyCount::new(claim, local)
    }

    pub fn source_node(&self, id: usize) -> Option<Node> {
        source_index::node_at(&self.protected.input().terms, id)
    }

    pub fn nodes(&self) -> &[Node] {
        self.protected.nodes()
    }
}
