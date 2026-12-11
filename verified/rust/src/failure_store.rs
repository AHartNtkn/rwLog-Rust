//! Bounded multi-lemma reuse on one immutable, completely captured join.

use crate::{
    failure_capture::Captured,
    failure_replay::Snapshot,
    failure_session as single,
    failure_session::{Evidence, Permit, Pins, Scope, UpdateStatus},
};

const MAX_LEMMAS: usize = crate::producer_streams::MAX_SLOTS;

pub struct FailureStore {
    source: Scope,
    captured: Captured,
    lemmas: Vec<Evidence>,
    capacity: usize,
}

pub enum Start {
    Ready(FailureStore),
    CapacityLimit(Captured),
}

pub enum ProbeStatus {
    Hit(usize),
    Miss,
    WorkLimit,
    WrongScope,
}

pub struct Probe {
    pub status: ProbeStatus,
    pub examined: usize,
    pub charged: usize,
}

pub enum Edit {
    Appended(usize),
    Replaced(usize),
    CapacityLimit,
    InvalidSlot,
    Declined(UpdateStatus),
}

pub struct Update {
    pub status: Edit,
    pub charged: usize,
}

enum Setup {
    Ready(usize),
    Declined(Update),
}

fn prepare_update(source: Scope, request: Scope, fuel: usize) -> Setup {
    let remaining = match single::permit(source, request, fuel) {
        Permit::Ready(remaining) => remaining,
        Permit::Declined(update) => {
            return Setup::Declined(Update {
                status: Edit::Declined(update.status),
                charged: update.charged,
            });
        }
    };
    if remaining == 0 {
        return Setup::Declined(Update {
            status: Edit::Declined(UpdateStatus::Paused),
            charged: 1,
        });
    }
    Setup::Ready(remaining - 1)
}

fn scan(table: Snapshot<'_>, lemmas: &[Evidence], mask: &Pins, grade: usize, fuel: usize) -> Probe {
    let mut index = 0;
    let mut remaining = fuel;
    while index < lemmas.len() {
        if remaining < 4 {
            return Probe {
                status: ProbeStatus::WorkLimit,
                examined: index,
                charged: fuel - remaining,
            };
        }
        let checked = lemmas[index].view(table).probe(mask, grade, 3);
        remaining -= 4;
        let visited = index;
        index += 1;
        if let Some(true) = checked.answer {
            return Probe {
                status: ProbeStatus::Hit(visited),
                examined: index,
                charged: fuel - remaining,
            };
        }
    }
    Probe {
        status: ProbeStatus::Miss,
        examined: index,
        charged: fuel - remaining,
    }
}

fn full_append(slot: usize, length: usize, capacity: usize) -> bool {
    slot == length && length == capacity
}

impl FailureStore {
    pub fn new(source: Scope, captured: Captured, capacity: usize) -> Start {
        if capacity > MAX_LEMMAS {
            return Start::CapacityLimit(captured);
        }
        Start::Ready(Self {
            source,
            captured,
            lemmas: Vec::new(),
            capacity,
        })
    }

    pub(crate) fn watch_evidence(&self) -> &[Evidence] {
        &self.lemmas
    }

    /// The original captured query remains available for ordinary evaluation.
    pub fn snapshot(&self) -> Snapshot<'_> {
        self.captured.snapshot()
    }

    /// A hit reuses one verified lemma on the identical query snapshot.
    /// The probe pays one scope unit and four per inspected cache slot.
    /// No candidate rows are scanned. A miss or limit never proves failure.
    pub fn probe(&self, request: Scope, mask: Pins, grade: usize, fuel: usize) -> Probe {
        let remaining = match single::permit(self.source, request, fuel) {
            Permit::Ready(remaining) => remaining,
            Permit::Declined(update) => {
                let status = match update.status {
                    UpdateStatus::WrongScope => ProbeStatus::WrongScope,
                    _ => ProbeStatus::WorkLimit,
                };
                return Probe {
                    status,
                    examined: 0,
                    charged: update.charged,
                };
            }
        };
        let checked = scan(self.snapshot(), &self.lemmas, &mask, grade, remaining);
        Probe {
            charged: 1 + checked.charged,
            ..checked
        }
    }

    pub(crate) fn clause_at(&self, slot: usize) -> Option<&Evidence> {
        if slot < self.lemmas.len() {
            Some(&self.lemmas[slot])
        } else {
            None
        }
    }

    fn install(mut self, slot: usize, entry: Evidence, charged: usize) -> (Update, Self) {
        let status = if slot == self.lemmas.len() {
            self.lemmas.push(entry);
            Edit::Appended(slot)
        } else {
            self.lemmas[slot] = entry;
            Edit::Replaced(slot)
        };
        (Update { status, charged }, self)
    }

    /// An existing slot opts into eviction on successful admission.
    /// The position just beyond the current table requests an append.
    /// Failed, incomplete, or witnessing checks never alter an older slot.
    pub fn learn_at(
        self,
        request: Scope,
        slot: usize,
        mask: Pins,
        grade: usize,
        fuel: usize,
    ) -> (Update, Self) {
        let remaining = match prepare_update(self.source, request, fuel) {
            Setup::Ready(remaining) => remaining,
            Setup::Declined(update) => return (update, self),
        };
        if slot > self.lemmas.len() {
            return (
                Update {
                    status: Edit::InvalidSlot,
                    charged: 2,
                },
                self,
            );
        }
        if full_append(slot, self.lemmas.len(), self.capacity) {
            return (
                Update {
                    status: Edit::CapacityLimit,
                    charged: 2,
                },
                self,
            );
        }
        let (change, spent) = single::learn(self.snapshot(), &mask, grade, remaining);
        let charged = 2 + spent;
        match change {
            single::Change::Install(certificate) => self.install(
                slot,
                Evidence {
                    mask,
                    grade,
                    certificate,
                },
                charged,
            ),
            single::Change::Declined(status) => (
                Update {
                    status: Edit::Declined(status),
                    charged,
                },
                self,
            ),
            single::Change::ReuseCertificate => (
                Update {
                    status: Edit::Declined(UpdateStatus::Invalid),
                    charged,
                },
                self,
            ),
        }
    }

    /// Check a weaker premise mask at a stored grade. Replay or bounded
    /// re-evaluation must produce complete evidence before the slot changes.
    pub fn try_weaken_at(
        mut self,
        request: Scope,
        slot: usize,
        mask: Pins,
        fuel: usize,
    ) -> (Update, Self) {
        let remaining = match prepare_update(self.source, request, fuel) {
            Setup::Ready(remaining) => remaining,
            Setup::Declined(update) => return (update, self),
        };
        if slot >= self.lemmas.len() {
            return (
                Update {
                    status: Edit::InvalidSlot,
                    charged: 2,
                },
                self,
            );
        }
        let old = &self.lemmas[slot];
        let grade = old.grade;
        let (change, spent) = single::weaken(self.snapshot(), old, &mask, remaining);
        let charged = 2 + spent;
        match change {
            single::Change::ReuseCertificate => {
                self.lemmas[slot].mask = mask;
                (
                    Update {
                        status: Edit::Replaced(slot),
                        charged,
                    },
                    self,
                )
            }
            single::Change::Install(certificate) => self.install(
                slot,
                Evidence {
                    mask,
                    grade,
                    certificate,
                },
                charged,
            ),
            single::Change::Declined(status) => (
                Update {
                    status: Edit::Declined(status),
                    charged,
                },
                self,
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::Expr,
        failure_capture::{capture, CaptureStatus},
        failure_replay::{reevaluate, EvaluationStatus},
        span::Span,
        store::{Node, Store},
    };

    const SOURCE: Scope = Scope {
        program: 1,
        query: 2,
    };

    fn joined(capacity: usize) -> FailureStore {
        let mut arena = Store::new();
        let l = arena.alloc(Node::Sym(0));
        let i = arena.alloc(Node::Sym(1));
        let r = arena.alloc(Node::Sym(2));
        let c = arena.alloc(Node::Nil);
        let source = Expr::Seq(
            Box::new(Expr::Span(Span { l, r: i, c })),
            Box::new(Expr::Span(Span { l: i, r, c })),
        );
        let CaptureStatus::Ready(captured) = capture(&mut arena, &source, 5, 2).status else {
            panic!("the complete finite join should fit");
        };
        let Start::Ready(store) = FailureStore::new(SOURCE, captured, capacity) else {
            panic!("the small store should fit");
        };
        store
    }

    #[test]
    fn reuse_checks_only_admitted_lemmas_with_paid_prefix_and_grade() {
        let (first, store) = joined(2).learn_at(SOURCE, 0, [Some(90), None], 4, 30);
        assert!(matches!(first.status, Edit::Appended(0)));
        let (second, store) = store.learn_at(SOURCE, 1, [None, Some(91)], 2, 30);
        assert!(matches!(second.status, Edit::Appended(1)));
        let limited = store.probe(SOURCE, [Some(0), Some(91)], 1, 5);
        assert!(matches!(limited.status, ProbeStatus::WorkLimit));
        assert_eq!((limited.examined, limited.charged), (1, 5));
        let reuse = store.probe(SOURCE, [Some(0), Some(91)], 1, 9);
        assert!(matches!(reuse.status, ProbeStatus::Hit(1)));
        assert_eq!((reuse.examined, reuse.charged), (2, 9));
        assert!(matches!(
            store.probe(SOURCE, [None, Some(91)], 3, 9).status,
            ProbeStatus::Miss
        ));
        assert!(matches!(
            store
                .probe(Scope { query: 3, ..SOURCE }, [None, Some(91)], 1, 9)
                .status,
            ProbeStatus::WrongScope
        ));
    }

    #[test]
    fn failed_learning_preserves_the_store_and_success_evicts_only_the_chosen_slot() {
        let (_, store) = joined(2).learn_at(SOURCE, 0, [Some(90), None], 2, 30);
        let (_, store) = store.learn_at(SOURCE, 1, [None, Some(91)], 2, 30);
        let (full, store) = store.learn_at(SOURCE, 2, [None, Some(92)], 2, 30);
        assert!(matches!(
            (full.status, full.charged),
            (Edit::CapacityLimit, 2)
        ));
        let (witness, store) = store.learn_at(SOURCE, 0, [None, None], 2, 30);
        assert!(matches!(
            witness.status,
            Edit::Declined(UpdateStatus::Witness)
        ));
        assert!(matches!(
            store.probe(SOURCE, [Some(90), None], 2, 9).status,
            ProbeStatus::Hit(0)
        ));
        let (replacement, store) = store.learn_at(SOURCE, 0, [None, Some(92)], 2, 30);
        assert!(matches!(replacement.status, Edit::Replaced(0)));
        assert!(matches!(
            store.probe(SOURCE, [Some(90), None], 2, 9).status,
            ProbeStatus::Miss
        ));
        assert!(matches!(
            store.probe(SOURCE, [None, Some(91)], 2, 9).status,
            ProbeStatus::Hit(1)
        ));
        let fallback = reevaluate(store.snapshot(), &[None, None], 2, 30);
        assert!(matches!(fallback.status, EvaluationStatus::Witness(_)));
    }

    #[test]
    fn successful_promotion_serves_a_broader_mask_and_failed_replay_keeps_it() {
        let (_, store) = joined(2).learn_at(SOURCE, 0, [Some(90), Some(91)], 2, 30);
        let (_, store) = store.learn_at(SOURCE, 1, [Some(92), None], 2, 30);
        let (promotion, store) = store.try_weaken_at(SOURCE, 0, [Some(90), None], 30);
        assert!(matches!(promotion.status, Edit::Replaced(0)));
        assert!(matches!(
            store.probe(SOURCE, [Some(90), Some(2)], 1, 5).status,
            ProbeStatus::Hit(0)
        ));
        let (witness, store) = store.try_weaken_at(SOURCE, 0, [None, None], 30);
        assert!(matches!(
            witness.status,
            Edit::Declined(UpdateStatus::Witness)
        ));
        assert!(matches!(
            store.probe(SOURCE, [Some(90), None], 2, 9).status,
            ProbeStatus::Hit(0)
        ));
        assert!(matches!(
            store.probe(SOURCE, [Some(92), None], 2, 9).status,
            ProbeStatus::Hit(1)
        ));
    }
}
