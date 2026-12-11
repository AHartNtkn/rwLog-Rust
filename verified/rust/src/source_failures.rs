//! Bounded exclusion reuse tied to an owned source search.

use crate::{
    eval::{Expr, Unfolding},
    failure_capture::{CaptureStatus, Decline},
    failure_session::{Pins, Scope},
    failure_store::{self, FailureStore},
    search::{Search, SearchInit},
    store::Store,
};

fn local_scope() -> Scope {
    Scope {
        program: 0,
        query: 0,
    }
}

/// One paid structural comparison. An incomplete comparison cannot be reused
/// as equality, even when every examined constructor was equal.
pub(crate) struct Compared {
    pub equal: Option<bool>,
    pub remaining: usize,
}

fn decided(equal: bool, remaining: usize) -> Compared {
    Compared {
        equal: Some(equal),
        remaining,
    }
}

pub(crate) fn compare(arena: &mut Store, left: &Expr, right: &Expr, fuel: usize) -> Compared {
    if fuel == 0 {
        return Compared {
            equal: None,
            remaining: 0,
        };
    }
    let remaining = fuel - 1;
    let (a, b, c, d) = match (left, right) {
        (Expr::Zero, Expr::Zero) => return decided(true, remaining),
        (Expr::Span(_), Expr::Span(_)) => {
            return decided(
                crate::revision_reuse::same_expr(arena, left, right),
                remaining,
            )
        }
        (Expr::Call(a), Expr::Call(b)) => return decided(a == b, remaining),
        (Expr::Conv(a), Expr::Conv(b)) => return compare(arena, a, b, remaining),
        (Expr::Or(a, b), Expr::Or(c, d))
        | (Expr::Seq(a, b), Expr::Seq(c, d))
        | (Expr::And(a, b), Expr::And(c, d)) => (a, b, c, d),
        _ => return decided(false, remaining),
    };
    let first = compare(arena, a, c, remaining);
    if let Some(true) = first.equal {
        compare(arena, b, d, first.remaining)
    } else {
        first
    }
}

/// The underlying search fixes the program, its arena and the actual query.
/// No external source IDs are needed to use an admitted exclusion.
pub struct SourceFailures {
    cursor: Search,
    lemmas: FailureStore,
}

pub enum Outcome {
    Ready(SourceFailures),
    CaptureDeclined(Decline, Search),
    LemmaCapacity(Search),
}

pub struct Start {
    pub outcome: Outcome,
    pub charged: usize,
}

pub enum CheckedStart {
    Ready(Start),
    Invalid(Unfolding),
}

pub enum QueryOutcome {
    Checked(failure_store::Probe),
    DifferentQuery,
    ComparisonLimit,
}

pub struct QueryProbe {
    pub outcome: QueryOutcome,
    /// Number of paid constructors inspected for the query check.
    pub compared: usize,
}

impl SourceFailures {
    pub fn start(
        cursor: Search,
        capture_fuel: usize,
        entry_capacity: usize,
        lemma_capacity: usize,
    ) -> Start {
        let (capture, cursor) = cursor.capture_failure_source(capture_fuel, entry_capacity);
        let outcome = match capture.status {
            CaptureStatus::Declined(reason) => Outcome::CaptureDeclined(reason, cursor),
            CaptureStatus::Ready(captured) => {
                match FailureStore::new(local_scope(), captured, lemma_capacity) {
                    failure_store::Start::Ready(lemmas) => Outcome::Ready(Self { cursor, lemmas }),
                    failure_store::Start::CapacityLimit(_) => Outcome::LemmaCapacity(cursor),
                }
            }
        };
        Start {
            outcome,
            charged: capture.charged,
        }
    }

    /// Run ordinary structural source validation before the optional capture.
    pub fn start_checked(
        unfolding: Unfolding,
        query: Expr,
        capture_fuel: usize,
        entry_capacity: usize,
        lemma_capacity: usize,
    ) -> CheckedStart {
        match Search::new_checked(unfolding, query) {
            SearchInit::Ready(cursor) => CheckedStart::Ready(Self::start(
                cursor,
                capture_fuel,
                entry_capacity,
                lemma_capacity,
            )),
            SearchInit::Invalid(unfolding) => CheckedStart::Invalid(unfolding),
        }
    }

    pub(crate) fn watch_evidence(&self) -> &[crate::failure_session::Evidence] {
        self.lemmas.watch_evidence()
    }

    pub fn into_search(self) -> Search {
        self.cursor
    }

    pub fn learn_at(
        self,
        slot: usize,
        mask: Pins,
        grade: usize,
        fuel: usize,
    ) -> (failure_store::Update, Self) {
        let Self { cursor, lemmas } = self;
        let (update, lemmas) = lemmas.learn_at(local_scope(), slot, mask, grade, fuel);
        (update, Self { cursor, lemmas })
    }

    pub(crate) fn clause_at(&self, slot: usize) -> Option<&crate::failure_session::Evidence> {
        self.lemmas.clause_at(slot)
    }

    pub fn try_weaken_at(
        self,
        slot: usize,
        mask: Pins,
        fuel: usize,
    ) -> (failure_store::Update, Self) {
        let Self { cursor, lemmas } = self;
        let (update, lemmas) = lemmas.try_weaken_at(local_scope(), slot, mask, fuel);
        (update, Self { cursor, lemmas })
    }

    pub(crate) fn service_table(&self) -> crate::failure_replay::Snapshot<'_> {
        self.lemmas.snapshot()
    }

    /// Probe the query captured at startup. A hit excludes only pairs in
    /// the requested mask and source grade. This does no source traversal.
    pub fn probe(&self, mask: Pins, grade: usize, fuel: usize) -> failure_store::Probe {
        self.lemmas.probe(local_scope(), mask, grade, fuel)
    }

    /// Check an explicit request in this source's term namespace, then
    /// spend any remaining fuel probing the admitted lemmas.
    /// The returned session always retains the ordinary cursor.
    pub fn probe_query(
        self,
        query: &Expr,
        mask: Pins,
        grade: usize,
        fuel: usize,
    ) -> (QueryProbe, Self) {
        let Self { cursor, lemmas } = self;
        let (comparison, cursor) = cursor.compare_failure_query(query, fuel);
        let compared = fuel - comparison.remaining;
        let session = Self { cursor, lemmas };
        let outcome = match comparison.equal {
            Some(true) => QueryOutcome::Checked(session.probe(mask, grade, comparison.remaining)),
            Some(false) => QueryOutcome::DifferentQuery,
            None => QueryOutcome::ComparisonLimit,
        };
        (QueryProbe { outcome, compared }, session)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::Answers,
        search::SearchStep,
        span::Span,
        store::{Node, TermId},
    };

    fn join(l: TermId, i: TermId, r: TermId, c: TermId) -> Expr {
        Expr::Seq(
            Box::new(Expr::Span(Span { l, r: i, c })),
            Box::new(Expr::Span(Span { l: i, r, c })),
        )
    }

    #[test]
    fn scoped_hits_use_actual_query_and_preserve_normal_search() {
        let mut arena = Store::new();
        let input = arena.alloc(Node::Sym(0));
        let middle = arena.alloc(Node::Sym(1));
        let output = arena.alloc(Node::Sym(2));
        let other = arena.alloc(Node::Sym(3));
        let nil = arena.alloc(Node::Nil);
        let original = join(input, middle, output, nil);
        let request = join(input, middle, output, nil);
        let different = join(input, middle, other, nil);
        let unfolded = Unfolding::new(arena, Vec::new());
        let CheckedStart::Ready(start) = SourceFailures::start_checked(unfolded, original, 5, 2, 1)
        else {
            panic!("source must validate");
        };
        assert_eq!(start.charged, 5);
        let Outcome::Ready(session) = start.outcome else {
            panic!("the two-row table must fit");
        };
        let mask = [None, Some(3)];
        let (learned, session) = session.learn_at(0, mask, 2, 40);
        assert!(matches!(learned.status, failure_store::Edit::Appended(0)));
        let observed = session.probe(mask, 1, 5);
        assert!(matches!(
            observed.status,
            failure_store::ProbeStatus::Hit(0)
        ));
        assert_eq!((observed.examined, observed.charged), (1, 5));
        assert!(matches!(
            session.probe(mask, 3, 5).status,
            failure_store::ProbeStatus::Miss
        ));

        let (short, session) = session.probe_query(&request, mask, 2, 2);
        assert!(matches!(short.outcome, QueryOutcome::ComparisonLimit));
        assert_eq!(short.compared, 2);
        let (wrong, session) = session.probe_query(&different, mask, 2, 8);
        assert!(matches!(wrong.outcome, QueryOutcome::DifferentQuery));
        assert_eq!(wrong.compared, 3);
        let (hit, session) = session.probe_query(&request, mask, 2, 8);
        let QueryOutcome::Checked(report) = hit.outcome else {
            panic!("exactly the original query");
        };
        assert!(matches!(report.status, failure_store::ProbeStatus::Hit(0)));
        assert_eq!(hit.compared + report.charged, 8);

        let SearchStep::Complete {
            depth,
            answers: Answers::Cons(_, _),
            ..
        } = session.into_search().advance()
        else {
            panic!("ordinary source query has a nonempty answer");
        };
        assert_eq!(depth, 0);
    }

    #[test]
    fn unsupported_capture_returns_the_ordinary_cursor() {
        let cursor = Search::new(Unfolding::new(Store::new(), Vec::new()), Expr::Zero);
        let start = SourceFailures::start(cursor, 1, 2, 1);
        assert_eq!(start.charged, 1);
        let Outcome::CaptureDeclined(Decline::Unsupported, cursor) = start.outcome else {
            panic!("only atomic compositions are recognized");
        };
        assert!(matches!(
            cursor.advance(),
            SearchStep::Complete {
                depth: 0,
                answers: Answers::Nil,
                ..
            }
        ));
    }
}
