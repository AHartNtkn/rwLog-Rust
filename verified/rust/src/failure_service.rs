//! Resumable finite join answers with checked conflict skipping.

use crate::{
    failure_conflict::{self, Event, Outcome, Report},
    failure_replay::Entry,
    failure_session::Pins,
    source_failures::SourceFailures,
};

pub type Pair = (u32, u32);

pub enum Stop {
    Complete,
    Paused,
    UnsupportedRow,
}

pub struct Batch {
    pub stop: Stop,
    pub answers: Vec<Pair>,
    /// Fuel used by this round. A whole-suffix skip costs one unit.
    pub charged: usize,
    pub rows_read: usize,
    pub rows_skipped: usize,
}

/// The borrowed source and fixed grade anchor every learned skip.
pub struct Cursor<'source> {
    source: &'source SourceFailures,
    grade: usize,
    position: usize,
    exclude: Option<Pins>,
}

enum Row {
    Empty,
    Pair(Pair),
    Covered,
    Unsupported,
}

fn covers_value(premise: Option<u32>, value: u32) -> bool {
    match premise {
        Some(atom) => atom == value,
        None => true,
    }
}

fn covered(exclude: &Option<Pins>, left: u32, right: u32) -> bool {
    match exclude {
        Some([input, output]) => covers_value(*input, left) && covers_value(*output, right),
        None => false,
    }
}

fn unconditional(exclude: &Option<Pins>) -> bool {
    match exclude {
        Some([input, output]) => input.is_none() && output.is_none(),
        None => false,
    }
}

fn read_row(entry: &Entry, grade: usize, exclude: &Option<Pins>) -> Row {
    let Entry::Candidate(row) = entry else {
        return Row::Empty;
    };
    if grade < 2 {
        return Row::Empty;
    }
    if row.left.bindings.len() != 2 || row.right.bindings.len() != 2 {
        return Row::Unsupported;
    }
    let Some(left) = row.left.bindings[0] else {
        return Row::Unsupported;
    };
    let Some(right) = row.right.bindings[1] else {
        return Row::Unsupported;
    };
    if covered(exclude, left, right) {
        return Row::Covered;
    }
    if row.left.join_values.len() != 1 || row.right.join_values.len() != 1 {
        return Row::Unsupported;
    }
    if row.left.join_values[0] == row.right.join_values[0] {
        Row::Pair((left, right))
    } else {
        Row::Empty
    }
}

fn batch(stop: Stop, answers: Vec<Pair>, rows_read: usize, rows_skipped: usize) -> Batch {
    Batch {
        stop,
        answers,
        charged: rows_read,
        rows_read,
        rows_skipped,
    }
}

struct Progress {
    position: usize,
    answers: Vec<Pair>,
    rows_read: usize,
    rows_skipped: usize,
}

fn scan(
    entries: &[Entry],
    grade: usize,
    exclude: &Option<Pins>,
    position: usize,
    fuel: usize,
) -> (Batch, usize) {
    let mut current = Progress {
        position,
        answers: Vec::new(),
        rows_read: 0,
        rows_skipped: 0,
    };
    while current.position < entries.len() {
        if current.rows_read == fuel {
            return (
                batch(
                    Stop::Paused,
                    current.answers,
                    current.rows_read,
                    current.rows_skipped,
                ),
                current.position,
            );
        }
        let out = read_row(&entries[current.position], grade, exclude);
        current.rows_read += 1;
        match out {
            Row::Unsupported => {
                let result = batch(
                    Stop::UnsupportedRow,
                    current.answers,
                    current.rows_read,
                    current.rows_skipped,
                );
                return (result, current.position);
            }
            Row::Pair(pair) => current.answers.push(pair),
            Row::Covered => current.rows_skipped += 1,
            Row::Empty => {}
        }
        current.position += 1;
    }
    (
        batch(
            Stop::Complete,
            current.answers,
            current.rows_read,
            current.rows_skipped,
        ),
        current.position,
    )
}

impl<'source> Cursor<'source> {
    pub fn new(source: &'source SourceFailures, grade: usize) -> Self {
        Self {
            source,
            grade,
            position: 0,
            exclude: None,
        }
    }

    /// Try a learned exclusion against the actual scoped decisions. A
    /// refusal leaves the cursor and any earlier checked skip unchanged.
    pub fn install(mut self, slot: usize, trail: &[Event], fuel: usize) -> (Report, Self) {
        let report = failure_conflict::analyze(self.source, slot, self.grade, trail, fuel);
        if let Outcome::Conflict(explanation) = &report.outcome {
            self.exclude = Some(explanation.premises);
        }
        (report, self)
    }

    /// Emit the next paid prefix in the source table's ordinary order.
    /// An omitted branch requires a check at this cursor's fixed grade.
    pub fn resume(mut self, fuel: usize) -> (Batch, Self) {
        let table = self.source.service_table();
        let entries = table.service_entries();
        if self.position < entries.len() && fuel > 0 && unconditional(&self.exclude) {
            let skipped = entries.len() - self.position;
            self.position = entries.len();
            let result = Batch {
                stop: Stop::Complete,
                answers: Vec::new(),
                charged: 1,
                rows_read: 0,
                rows_skipped: skipped,
            };
            return (result, self);
        }
        let (result, position) = scan(entries, self.grade, &self.exclude, self.position, fuel);
        self.position = position;
        (result, self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        eval::{Answers, Expr, Unfolding},
        failure_conflict::{Action, Refusal},
        failure_store::Edit,
        search::{Search, SearchStep},
        source_failures::Outcome as CaptureOutcome,
        span::Span,
        store::{Node, Store},
    };

    fn source(matchable: bool, mask: Pins) -> SourceFailures {
        let mut arena = Store::new();
        let x = arena.alloc(Node::Sym(0));
        let key = arena.alloc(Node::Sym(1));
        let y = arena.alloc(Node::Sym(2));
        let z = arena.alloc(Node::Sym(3));
        let blocked = arena.alloc(Node::Sym(9));
        let mismatch = arena.alloc(Node::Sym(10));
        let c = arena.alloc(Node::Nil);
        let query = Expr::Seq(
            Box::new(Expr::Or(
                Box::new(Expr::Span(Span {
                    l: blocked,
                    r: mismatch,
                    c,
                })),
                Box::new(Expr::Span(Span {
                    l: x,
                    r: if matchable { key } else { mismatch },
                    c,
                })),
            )),
            Box::new(Expr::Or(
                Box::new(Expr::Span(Span { l: key, r: y, c })),
                Box::new(Expr::Span(Span { l: key, r: z, c })),
            )),
        );
        let search = Search::new(Unfolding::new(arena, Vec::new()), query);
        let CaptureOutcome::Ready(source) = SourceFailures::start(search, 12, 5, 1).outcome else {
            panic!("the captured join and lemma store should fit");
        };
        let (learned, source) = source.learn_at(0, mask, 2, 50);
        assert!(matches!(learned.status, Edit::Appended(0)));
        source
    }

    #[test]
    fn resumes_after_covered_rows_and_preserves_ordinary_answer_order() {
        let source = source(true, [Some(9), None]);
        let (ordinary, _) = Cursor::new(&source, 2).resume(8);
        assert!(matches!(ordinary.stop, Stop::Complete));
        assert_eq!(ordinary.answers, [(0, 2), (0, 3)]);
        let trail = [
            Event {
                label: 0,
                action: Action::PinInput(9),
            },
            Event {
                label: 1,
                action: Action::Other,
            },
            Event {
                label: 2,
                action: Action::PinOutput(3),
            },
        ];
        let (checked, cursor) = Cursor::new(&source, 2).install(0, &trail, 4);
        assert!(matches!(checked.outcome, Outcome::Conflict(_)));
        let (first, cursor) = cursor.resume(3);
        assert!(matches!(first.stop, Stop::Paused));
        assert_eq!((first.rows_read, first.rows_skipped), (3, 2));
        assert!(first.answers.is_empty());
        let (refusal, cursor) = cursor.install(0, &[], 4);
        assert!(matches!(
            refusal.outcome,
            Outcome::Refused(Refusal::MissingPremise(_))
        ));
        assert_eq!(cursor.position, 3);
        assert_eq!(cursor.exclude, Some([Some(9), None]));
        let (second, cursor) = cursor.resume(1);
        assert!(matches!(second.stop, Stop::Paused));
        let (third, cursor) = cursor.resume(1);
        assert!(matches!(third.stop, Stop::Complete));
        assert_eq!([second.answers, third.answers].concat(), ordinary.answers);
        let (end, _) = cursor.resume(0);
        assert!(matches!(end.stop, Stop::Complete));
        assert!(matches!(
            source.into_search().advance(),
            SearchStep::Complete {
                answers: Answers::Cons(_, _),
                ..
            }
        ));
    }

    #[test]
    fn a_root_conflict_skips_the_suffix_with_one_fuel_unit() {
        let source = source(false, [None, None]);
        let (checked, cursor) = Cursor::new(&source, 2).install(0, &[], 1);
        assert!(matches!(checked.outcome, Outcome::Conflict(_)));
        let (paused, cursor) = cursor.resume(0);
        assert!(matches!(paused.stop, Stop::Paused));
        assert_eq!(cursor.position, 0);
        let (completed, _) = cursor.resume(1);
        assert!(matches!(completed.stop, Stop::Complete));
        assert_eq!(
            (
                completed.charged,
                completed.rows_read,
                completed.rows_skipped
            ),
            (1, 0, 5)
        );
        assert!(completed.answers.is_empty());
    }

    #[test]
    fn an_unchecked_grade_services_the_ordinary_rows() {
        let source = source(true, [Some(9), None]);
        let (refusal, cursor) = Cursor::new(&source, 3).install(0, &[], 1);
        assert!(matches!(
            refusal.outcome,
            Outcome::Refused(Refusal::GradeBeyondLemma)
        ));
        let (batch, _) = cursor.resume(5);
        assert!(matches!(batch.stop, Stop::Complete));
        assert_eq!((batch.rows_read, batch.rows_skipped), (5, 0));
        assert_eq!(batch.answers, [(0, 2), (0, 3)]);
    }
}
