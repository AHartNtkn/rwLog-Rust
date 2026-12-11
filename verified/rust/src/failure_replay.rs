//! Bounded failure checking on an immutable finite join snapshot.

/// Values are atomic labels in the checked snapshot encoding.
pub struct Fact {
    pub bindings: Vec<Option<u32>>,
    pub join_values: Vec<u32>,
    pub grade: usize,
}

pub struct Candidate {
    pub left: Fact,
    pub right: Fact,
    pub unfolded_calls: usize,
}

pub enum Entry {
    Alternative,
    Candidate(Candidate),
}

#[derive(Clone, Copy)]
pub enum Reason {
    GradeLimit,
    JoinMismatch(usize),
    IncompatibleFacts(usize),
    LeftDemand(usize),
    RightDemand(usize),
}

#[derive(Clone, Copy)]
pub enum ProofEntry {
    Alternative,
    Reject(Reason),
}

/// The covered entries are supplied by the finite join compiler. Borrowing
/// them binds a replay and any resulting exclusion to this exact table.
#[derive(Clone, Copy)]
pub struct Snapshot<'a> {
    parameters: usize,
    entries: &'a [Entry],
}

pub fn snapshot<'a>(parameters: usize, entries: &'a [Entry]) -> Snapshot<'a> {
    Snapshot {
        parameters,
        entries,
    }
}

pub struct Cursor<'a> {
    snapshot: Snapshot<'a>,
    mask: &'a [Option<u32>],
    grade: usize,
    certificate: &'a [ProofEntry],
    position: usize,
}

pub struct Exclusion<'a> {
    snapshot: Snapshot<'a>,
    mask: &'a [Option<u32>],
    grade: usize,
    certificate: &'a [ProofEntry],
}

pub enum Status<'a> {
    Rejected(Exclusion<'a>),
    Invalid,
    Suspended(Cursor<'a>),
}

pub struct Report<'a> {
    pub status: Status<'a>,
    pub charged: usize,
}

fn conflicts(left: Option<u32>, right: Option<u32>) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => left != right,
        _ => false,
    }
}

// A sum greater than any representable grade is outside every grade
// budget. Subtracting known lower bounds never wraps the sum.
fn above_grade(left: usize, right: usize, calls: usize, grade: usize) -> bool {
    if left > grade {
        return true;
    }
    let remaining = grade - left;
    if right > remaining {
        return true;
    }
    calls > remaining - right
}

fn check_reason(mask: &[Option<u32>], grade: usize, row: &Candidate, reason: Reason) -> bool {
    let left = &row.left;
    let right = &row.right;
    if left.bindings.len() != mask.len() || right.bindings.len() != mask.len() {
        return false;
    }
    if left.join_values.len() != right.join_values.len() {
        return false;
    }
    match reason {
        Reason::GradeLimit => above_grade(left.grade, right.grade, row.unfolded_calls, grade),
        Reason::JoinMismatch(i) => {
            i < left.join_values.len() && left.join_values[i] != right.join_values[i]
        }
        Reason::IncompatibleFacts(i) => {
            i < mask.len() && conflicts(left.bindings[i], right.bindings[i])
        }
        Reason::LeftDemand(i) => i < mask.len() && conflicts(left.bindings[i], mask[i]),
        Reason::RightDemand(i) => i < mask.len() && conflicts(right.bindings[i], mask[i]),
    }
}

fn check_entry(mask: &[Option<u32>], grade: usize, entry: &Entry, proof: ProofEntry) -> bool {
    match (entry, proof) {
        (Entry::Alternative, ProofEntry::Alternative) => true,
        (Entry::Candidate(row), ProofEntry::Reject(reason)) => {
            check_reason(mask, grade, row, reason)
        }
        _ => false,
    }
}

/// Replay also detects a missing or trailing proof entry. With no credit
/// for that comparison it retains its position as suspended.
pub fn replay<'a>(
    snapshot: Snapshot<'a>,
    mask: &'a [Option<u32>],
    grade: usize,
    certificate: &'a [ProofEntry],
    fuel: usize,
) -> Report<'a> {
    if mask.len() != snapshot.parameters {
        return Report {
            status: Status::Invalid,
            charged: 0,
        };
    }
    Cursor {
        snapshot,
        mask,
        grade,
        certificate,
        position: 0,
    }
    .resume(fuel)
}

struct Scan {
    position: usize,
    charged: usize,
    invalid: bool,
}

fn scan(
    entries: &[Entry],
    certificate: &[ProofEntry],
    mask: &[Option<u32>],
    grade: usize,
    mut position: usize,
    fuel: usize,
) -> Scan {
    let mut charged = 0;
    let mut invalid = false;
    while position < entries.len() && position < certificate.len() && charged < fuel {
        charged += 1;
        let entry = &entries[position];
        let proof = certificate[position];
        if !check_entry(mask, grade, entry, proof) {
            invalid = true;
            break;
        }
        position += 1;
    }
    Scan {
        position,
        charged,
        invalid,
    }
}

impl<'a> Cursor<'a> {
    /// Resume under the original mask, grade and certificate. Each checked
    /// slot spends one unit. Replayed candidates are never reconstructed.
    pub fn resume(self, fuel: usize) -> Report<'a> {
        let entries = self.snapshot.entries;
        let progress = scan(
            entries,
            self.certificate,
            self.mask,
            self.grade,
            self.position,
            fuel,
        );
        if progress.invalid {
            return Report {
                status: Status::Invalid,
                charged: progress.charged,
            };
        }
        if progress.position == entries.len() && progress.position == self.certificate.len() {
            return Report {
                status: Status::Rejected(Exclusion {
                    snapshot: self.snapshot,
                    mask: self.mask,
                    grade: self.grade,
                    certificate: self.certificate,
                }),
                charged: progress.charged,
            };
        }
        if progress.charged == fuel {
            Report {
                status: Status::Suspended(Cursor {
                    position: progress.position,
                    ..self
                }),
                charged: progress.charged,
            }
        } else {
            Report {
                status: Status::Invalid,
                charged: progress.charged + 1,
            }
        }
    }
}

fn has_value(available: Option<u32>, value: u32) -> bool {
    match available {
        Some(available) => available == value,
        None => false,
    }
}

fn implies(strong: &[Option<u32>], weak: &[Option<u32>]) -> bool {
    let mut i = 0;
    while i < weak.len() {
        let needed = weak[i];
        if let Some(value) = needed {
            let available = strong[i];
            if !has_value(available, value) {
                break;
            }
        }
        i += 1;
    }
    i == weak.len()
}

pub struct Probe {
    pub answer: Option<bool>,
    pub charged: usize,
}

impl<'a> Exclusion<'a> {
    /// Changing the mask starts a new replay over the same covered entries.
    /// An invalid or suspended result leaves this exclusion available at its
    /// original mask and grade.
    pub fn replay_at(&self, mask: &'a [Option<u32>], fuel: usize) -> Report<'a> {
        replay(self.snapshot, mask, self.grade, self.certificate, fuel)
    }

    /// Reserve one grade check and one implication check per public parameter.
    /// Inadequate credit or a malformed mask yields no decision.
    pub fn probe(&self, mask: &[Option<u32>], grade: usize, fuel: usize) -> Probe {
        if mask.len() != self.snapshot.parameters || self.mask.len() >= fuel {
            return Probe {
                answer: None,
                charged: 0,
            };
        }
        Probe {
            answer: Some(grade <= self.grade && implies(mask, self.mask)),
            charged: self.mask.len() + 1,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn row(binding: &[Option<u32>], key: &[u32], grade: usize) -> Fact {
        Fact {
            bindings: binding.to_vec(),
            join_values: key.to_vec(),
            grade,
        }
    }

    fn pair(left: Fact, right: Fact) -> Entry {
        Entry::Candidate(Candidate {
            left,
            right,
            unfolded_calls: 0,
        })
    }

    #[test]
    fn replays_through_irrelevant_but_not_decisive_pins() {
        let entries = [
            Entry::Alternative,
            pair(row(&[Some(1), None], &[0], 1), row(&[None, None], &[1], 1)),
            Entry::Alternative,
            pair(row(&[None, Some(1)], &[0], 1), row(&[None, None], &[0], 1)),
            pair(row(&[None, None], &[1], 1), row(&[None, None], &[0], 1)),
            Entry::Alternative,
            pair(row(&[None, None], &[0], 3), row(&[None, None], &[0], 1)),
        ];
        let proof = [
            ProofEntry::Alternative,
            ProofEntry::Reject(Reason::JoinMismatch(0)),
            ProofEntry::Alternative,
            ProofEntry::Reject(Reason::LeftDemand(1)),
            ProofEntry::Reject(Reason::JoinMismatch(0)),
            ProofEntry::Alternative,
            ProofEntry::Reject(Reason::GradeLimit),
        ];
        let snapshot = snapshot(2, &entries);
        let report = replay(snapshot, &[Some(0), Some(0)], 2, &proof, 2);
        assert_eq!(report.charged, 2);
        let Status::Suspended(cursor) = report.status else {
            panic!("remaining checks must suspend");
        };
        let report = cursor.resume(5);
        assert_eq!(report.charged, 5);
        let Status::Rejected(initial) = report.status else {
            panic!("every candidate has a checked reason");
        };
        let report = initial.replay_at(&[None, Some(0)], 7);
        assert_eq!(report.charged, 7);
        let Status::Rejected(generalized) = report.status else {
            panic!("the irrelevant pin can be removed");
        };
        assert_eq!(
            generalized.probe(&[Some(1), Some(0)], 1, 3).answer,
            Some(true)
        );
        assert_eq!(
            generalized.probe(&[Some(1), Some(0)], 3, 3).answer,
            Some(false)
        );
        assert_eq!(generalized.probe(&[Some(1), Some(0)], 2, 2).answer, None);
        assert_eq!(generalized.probe(&[None, None], 2, 3).answer, Some(false));
        assert!(matches!(
            generalized.replay_at(&[None, None], 7).status,
            Status::Invalid
        ));
        assert!(matches!(
            generalized.replay_at(&[None, Some(1)], 7).status,
            Status::Invalid
        ));
        assert!(matches!(
            replay(snapshot, &[None, Some(0)], 4, &proof, 7).status,
            Status::Invalid
        ));
        assert!(matches!(
            replay(snapshot, &[None, Some(0)], 2, &proof[..6], 7).status,
            Status::Invalid
        ));
    }

    #[test]
    fn validates_token_bounds_and_handles_overflow_as_a_grade_contradiction() {
        let entries = [
            Entry::Alternative,
            pair(row(&[None], &[0], usize::MAX), row(&[None], &[0], 1)),
        ];
        let snapshot = snapshot(1, &entries);
        let proof = [
            ProofEntry::Alternative,
            ProofEntry::Reject(Reason::GradeLimit),
        ];
        assert!(matches!(
            replay(snapshot, &[None], usize::MAX, &proof, 2).status,
            Status::Rejected(_)
        ));
        let invalid = [
            ProofEntry::Alternative,
            ProofEntry::Reject(Reason::LeftDemand(1)),
        ];
        assert!(matches!(
            replay(snapshot, &[None], 0, &invalid, 2).status,
            Status::Invalid
        ));
        let malformed = [pair(row(&[None], &[0], 1), row(&[None], &[], 1))];
        assert!(matches!(
            replay(super::snapshot(1, &malformed), &[None], 0, &proof[1..], 1).status,
            Status::Invalid
        ));
    }
}
