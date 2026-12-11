//! Reusable checked evidence anchored to an immutable captured query.

use crate::{
    failure_capture::Captured,
    failure_replay::{
        self, AttemptStatus, EvaluationStatus, Exclusion, Probe, ProofEntry, Snapshot,
    },
};

pub type Pins = [Option<u32>; 2];

/// The calling query service's identifiers for this program and query snapshot.
#[derive(Clone, Copy)]
pub struct Scope {
    pub program: u64,
    pub query: u64,
}

pub(crate) struct Evidence {
    pub(crate) mask: Pins,
    pub(crate) grade: usize,
    pub(crate) certificate: Vec<ProofEntry>,
}

/// The table is owned and cannot be exchanged through the query service.
/// Evidence is detached from its table borrow between requests.
pub struct FailureSession {
    source: Scope,
    captured: Captured,
    evidence: Option<Evidence>,
}

#[derive(Clone, Copy)]
pub enum UpdateStatus {
    Stored,
    Witness,
    Paused,
    Invalid,
    WrongScope,
    NoEvidence,
    Inconclusive,
}

pub struct Update {
    pub status: UpdateStatus,
    pub charged: usize,
}

pub(crate) enum Permit {
    Ready(usize),
    Declined(Update),
}

pub(crate) fn permit(source: Scope, request: Scope, fuel: usize) -> Permit {
    if fuel == 0 {
        return Permit::Declined(Update {
            status: UpdateStatus::Inconclusive,
            charged: 0,
        });
    }
    if source.program != request.program || source.query != request.query {
        return Permit::Declined(Update {
            status: UpdateStatus::WrongScope,
            charged: 1,
        });
    }
    Permit::Ready(fuel - 1)
}

impl Evidence {
    pub(crate) fn view<'a>(&'a self, table: Snapshot<'a>) -> Exclusion<'a> {
        failure_replay::borrow_checked(table, &self.mask, self.grade, &self.certificate)
    }
}

pub(crate) enum Change {
    ReuseCertificate,
    Install(Vec<ProofEntry>),
    Declined(UpdateStatus),
}

fn from_evaluation(status: EvaluationStatus<'_>) -> Change {
    match status {
        EvaluationStatus::Exhausted(checked) => Change::Install(checked.into_checked()),
        EvaluationStatus::Witness(_) => Change::Declined(UpdateStatus::Witness),
        EvaluationStatus::Paused(_) => Change::Declined(UpdateStatus::Paused),
        EvaluationStatus::Invalid => Change::Declined(UpdateStatus::Invalid),
    }
}

fn from_attempt(status: AttemptStatus<'_>) -> Change {
    match status {
        AttemptStatus::Replayed(_) => Change::ReuseCertificate,
        AttemptStatus::ReplayPaused(_) => Change::Declined(UpdateStatus::Paused),
        AttemptStatus::Evaluated(status) => from_evaluation(status),
        AttemptStatus::Inconclusive => Change::Declined(UpdateStatus::Inconclusive),
    }
}

pub(crate) fn learn(
    snapshot: Snapshot<'_>,
    mask: &Pins,
    grade: usize,
    fuel: usize,
) -> (Change, usize) {
    let report = failure_replay::reevaluate(snapshot, mask, grade, fuel);
    (from_evaluation(report.status), report.charged)
}

pub(crate) fn weaken(
    snapshot: Snapshot<'_>,
    evidence: &Evidence,
    mask: &Pins,
    fuel: usize,
) -> (Change, usize) {
    let old = evidence.view(snapshot);
    let report = old.try_weaken(mask, fuel);
    (from_attempt(report.status), report.charged)
}

impl FailureSession {
    pub fn new(source: Scope, captured: Captured) -> Self {
        Self {
            source,
            captured,
            evidence: None,
        }
    }

    /// Learn a complete proof for the requested premises and grade. A failed
    /// learning attempt leaves any older evidence available.
    pub fn learn(
        mut self,
        request: Scope,
        mask: Pins,
        grade: usize,
        fuel: usize,
    ) -> (Update, Self) {
        let remaining = match permit(self.source, request, fuel) {
            Permit::Ready(remaining) => remaining,
            Permit::Declined(update) => return (update, self),
        };
        let (change, spent) = learn(self.captured.snapshot(), &mask, grade, remaining);
        let charged = 1 + spent;
        match change {
            Change::Install(certificate) => {
                self.evidence = Some(Evidence {
                    mask,
                    grade,
                    certificate,
                });
                (
                    Update {
                        status: UpdateStatus::Stored,
                        charged,
                    },
                    self,
                )
            }
            Change::Declined(status) => (Update { status, charged }, self),
            Change::ReuseCertificate => (
                Update {
                    status: UpdateStatus::Invalid,
                    charged,
                },
                self,
            ),
        }
    }

    /// Check a request against the cached premise and grade. The table is
    /// retained and the proof is reused without scanning any candidate rows.
    pub fn probe(&self, request: Scope, mask: Pins, grade: usize, fuel: usize) -> Probe {
        let remaining = match permit(self.source, request, fuel) {
            Permit::Ready(remaining) => remaining,
            Permit::Declined(update) => {
                return Probe {
                    answer: None,
                    charged: update.charged,
                }
            }
        };
        let Some(evidence) = &self.evidence else {
            return Probe {
                answer: None,
                charged: 1,
            };
        };
        let old = evidence.view(self.captured.snapshot());
        let checked = old.probe(&mask, grade, remaining);
        Probe {
            answer: checked.answer,
            charged: 1 + checked.charged,
        }
    }

    /// Promote the weaker premises only after checked replay or exhaustion.
    /// A witness or incomplete scan preserves the prior certificate.
    pub fn try_weaken(mut self, request: Scope, mask: Pins, fuel: usize) -> (Update, Self) {
        let remaining = match permit(self.source, request, fuel) {
            Permit::Ready(remaining) => remaining,
            Permit::Declined(update) => return (update, self),
        };
        let Some(old) = self.evidence else {
            return (
                Update {
                    status: UpdateStatus::NoEvidence,
                    charged: 1,
                },
                self,
            );
        };
        let (change, spent) = weaken(self.captured.snapshot(), &old, &mask, remaining);
        let charged = 1 + spent;
        match change {
            Change::ReuseCertificate => {
                self.evidence = Some(Evidence { mask, ..old });
                (
                    Update {
                        status: UpdateStatus::Stored,
                        charged,
                    },
                    self,
                )
            }
            Change::Install(certificate) => {
                self.evidence = Some(Evidence {
                    mask,
                    grade: old.grade,
                    certificate,
                });
                (
                    Update {
                        status: UpdateStatus::Stored,
                        charged,
                    },
                    self,
                )
            }
            Change::Declined(status) => {
                self.evidence = Some(old);
                (Update { status, charged }, self)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::Expr,
        failure_capture::{capture, CaptureStatus},
        span::Span,
        store::{Node, Store},
    };

    fn joined() -> Captured {
        let mut arena = Store::new();
        let left = arena.alloc(Node::Sym(0));
        let key = arena.alloc(Node::Sym(1));
        let right = arena.alloc(Node::Sym(2));
        let c = arena.alloc(Node::Nil);
        let query = Expr::Seq(
            Box::new(Expr::Span(Span { l: left, r: key, c })),
            Box::new(Expr::Span(Span {
                l: key,
                r: right,
                c,
            })),
        );
        let report = capture(&mut arena, &query, 5, 2);
        assert_eq!(report.charged, 5);
        match report.status {
            CaptureStatus::Ready(table) => table,
            CaptureStatus::Declined(_) => panic!("the join fits the snapshot allowance"),
        }
    }

    #[test]
    fn evidence_reuses_only_the_same_scope_and_compatible_premises() {
        let scope = Scope {
            program: 10,
            query: 20,
        };
        let foreign = Scope { query: 21, ..scope };
        let (learned, session) =
            FailureSession::new(scope, joined()).learn(scope, [Some(99), Some(88)], 2, 10);
        assert!(matches!(learned.status, UpdateStatus::Stored));
        assert_eq!(learned.charged, 10);
        let (paused, session) = session.try_weaken(scope, [Some(99), None], 5);
        assert!(matches!(paused.status, UpdateStatus::Paused));
        assert_eq!(paused.charged, 5);
        assert_eq!(
            session.probe(scope, [Some(99), None], 2, 4).answer,
            Some(false)
        );

        let (weaker, session) = session.try_weaken(scope, [Some(99), None], 6);
        assert!(matches!(weaker.status, UpdateStatus::Stored));
        assert_eq!(weaker.charged, 6);
        let probe = session.probe(scope, [Some(99), Some(2)], 1, 4);
        assert_eq!((probe.answer, probe.charged), (Some(true), 4));
        assert_eq!(
            session.probe(scope, [Some(99), None], 3, 4).answer,
            Some(false)
        );
        let rejected = session.probe(foreign, [Some(99), None], 2, 4);
        assert_eq!((rejected.answer, rejected.charged), (None, 1));

        let (witness, session) = session.try_weaken(scope, [None, None], 15);
        assert!(matches!(witness.status, UpdateStatus::Witness));
        assert_eq!(witness.charged, 15);
        assert_eq!(session.probe(scope, [None, None], 2, 4).answer, Some(false));
        assert_eq!(
            session.probe(scope, [Some(99), None], 2, 4).answer,
            Some(true)
        );
    }

    #[test]
    fn failed_replay_can_learn_a_different_paid_contradiction() {
        let scope = Scope {
            program: 10,
            query: 20,
        };
        let (_, session) =
            FailureSession::new(scope, joined()).learn(scope, [Some(99), Some(88)], 2, 10);
        let (replaced, session) = session.try_weaken(scope, [None, Some(88)], 15);
        assert!(matches!(replaced.status, UpdateStatus::Stored));
        assert_eq!(replaced.charged, 15);
        assert_eq!(
            session.probe(scope, [None, Some(88)], 2, 4).answer,
            Some(true)
        );
    }
}
