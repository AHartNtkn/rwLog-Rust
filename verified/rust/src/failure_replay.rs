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

impl<'a> Snapshot<'a> {
    pub(crate) fn service_entries(&self) -> &'a [Entry] {
        self.entries
    }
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

// Used only to borrow the certificate of a session that already checked it.
pub(crate) fn borrow_checked<'a>(
    snapshot: Snapshot<'a>,
    mask: &'a [Option<u32>],
    grade: usize,
    certificate: &'a [ProofEntry],
) -> Exclusion<'a> {
    Exclusion { snapshot, mask, grade, certificate }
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

fn probe_cost(entry: &Entry, parameters: usize, fuel: usize) -> Option<usize> {
    if fuel == 0 {
        return None;
    }
    match entry {
        Entry::Alternative => Some(1),
        Entry::Candidate(row) => {
            let locals = row.left.join_values.len();
            let remaining = fuel - 1;
            if locals > remaining {
                return None;
            }
            if parameters > (remaining - locals) / 3 {
                return None;
            }
            Some(1 + locals + 3 * parameters)
        }
    }
}

fn join_mismatch(mask: &[Option<u32>], grade: usize, row: &Candidate) -> usize {
    let mut i = 0;
    while i < row.left.join_values.len() {
        if check_reason(mask, grade, row, Reason::JoinMismatch(i)) {
            break;
        }
        i += 1;
    }
    i
}

fn binding_conflict(mask: &[Option<u32>], grade: usize, row: &Candidate) -> Option<Reason> {
    let mut i = 0;
    let mut reason = None;
    while i < mask.len() {
        if check_reason(mask, grade, row, Reason::IncompatibleFacts(i)) {
            reason = Some(Reason::IncompatibleFacts(i));
            break;
        }
        if check_reason(mask, grade, row, Reason::LeftDemand(i)) {
            reason = Some(Reason::LeftDemand(i));
            break;
        }
        if check_reason(mask, grade, row, Reason::RightDemand(i)) {
            reason = Some(Reason::RightDemand(i));
            break;
        }
        i += 1;
    }
    reason
}

enum Inspection {
    Rejected(ProofEntry),
    Witness,
    Invalid,
}

fn inspect(mask: &[Option<u32>], grade: usize, entry: &Entry) -> Inspection {
    let Entry::Candidate(row) = entry else {
        return Inspection::Rejected(ProofEntry::Alternative);
    };
    if row.left.bindings.len() != mask.len() || row.right.bindings.len() != mask.len() {
        return Inspection::Invalid;
    }
    if row.left.join_values.len() != row.right.join_values.len() {
        return Inspection::Invalid;
    }
    if check_reason(mask, grade, row, Reason::GradeLimit) {
        return Inspection::Rejected(ProofEntry::Reject(Reason::GradeLimit));
    }
    let local = join_mismatch(mask, grade, row);
    if local < row.left.join_values.len() {
        return Inspection::Rejected(ProofEntry::Reject(Reason::JoinMismatch(local)));
    }
    match binding_conflict(mask, grade, row) {
        Some(reason) => Inspection::Rejected(ProofEntry::Reject(reason)),
        None => Inspection::Witness,
    }
}

/// The inspected prefix owns one checked reason for each rejected entry.
pub struct Evaluation<'a> {
    snapshot: Snapshot<'a>,
    mask: &'a [Option<u32>],
    grade: usize,
    checked: Vec<ProofEntry>,
}

/// A compatible row at the first position after the checked prefix.
pub struct Witness<'a> {
    evaluation: Evaluation<'a>,
}

fn chosen_value(mask: Option<u32>, left: Option<u32>, right: Option<u32>) -> u32 {
    if let Some(value) = mask {
        return value;
    }
    if let Some(value) = left {
        return value;
    }
    match right {
        Some(value) => value,
        None => 0,
    }
}

impl Witness<'_> {
    pub fn position(&self) -> usize {
        self.evaluation.checked.len()
    }

    /// Read one public coordinate of the witness. All pinned coordinates
    /// and both facts agree on the chosen value.
    pub fn coordinate(&self, i: usize) -> Option<u32> {
        let evaluation = &self.evaluation;
        let position = evaluation.checked.len();
        if position >= evaluation.snapshot.entries.len() || i >= evaluation.mask.len() {
            return None;
        }
        let Entry::Candidate(row) = &evaluation.snapshot.entries[position] else {
            return None;
        };
        Some(chosen_value(
            evaluation.mask[i],
            row.left.bindings[i],
            row.right.bindings[i],
        ))
    }
}

pub enum EvaluationStatus<'a> {
    Exhausted(Evaluation<'a>),
    Witness(Witness<'a>),
    Paused(Evaluation<'a>),
    Invalid,
}

pub struct EvaluationReport<'a> {
    pub status: EvaluationStatus<'a>,
    pub charged: usize,
}

enum EvaluationStop {
    NoCredit,
    Witness,
    Invalid,
}

struct EvaluationScan {
    checked: Vec<ProofEntry>,
    charged: usize,
    stop: EvaluationStop,
}

fn evaluate_rows(
    entries: &[Entry],
    mask: &[Option<u32>],
    grade: usize,
    mut checked: Vec<ProofEntry>,
    fuel: usize,
) -> EvaluationScan {
    let mut charged = 0;
    let mut stop = EvaluationStop::NoCredit;
    while checked.len() < entries.len() {
        let entry = &entries[checked.len()];
        let Some(cost) = probe_cost(entry, mask.len(), fuel - charged) else {
            break;
        };
        charged += cost;
        match inspect(mask, grade, entry) {
            Inspection::Rejected(proof) => checked.push(proof),
            Inspection::Witness => {
                stop = EvaluationStop::Witness;
                break;
            }
            Inspection::Invalid => {
                stop = EvaluationStop::Invalid;
                break;
            }
        }
    }
    EvaluationScan {
        checked,
        charged,
        stop,
    }
}

pub fn reevaluate<'a>(
    snapshot: Snapshot<'a>,
    mask: &'a [Option<u32>],
    grade: usize,
    fuel: usize,
) -> EvaluationReport<'a> {
    if mask.len() != snapshot.parameters {
        return EvaluationReport {
            status: EvaluationStatus::Invalid,
            charged: 0,
        };
    }
    Evaluation {
        snapshot,
        mask,
        grade,
        checked: Vec::new(),
    }
    .resume(fuel)
}

impl<'a> Evaluation<'a> {
    /// Reserve a complete row probe before inspecting any of its premises.
    /// Pauses retain the checked prefix and the old snapshot, mask and grade.
    pub fn resume(self, fuel: usize) -> EvaluationReport<'a> {
        let Self {
            snapshot,
            mask,
            grade,
            checked,
        } = self;
        let scan = evaluate_rows(snapshot.entries, mask, grade, checked, fuel);
        let next = Evaluation {
            snapshot,
            mask,
            grade,
            checked: scan.checked,
        };
        let status = match scan.stop {
            EvaluationStop::NoCredit => {
                if next.checked.len() == snapshot.entries.len() {
                    EvaluationStatus::Exhausted(next)
                } else {
                    EvaluationStatus::Paused(next)
                }
            }
            EvaluationStop::Witness => EvaluationStatus::Witness(Witness { evaluation: next }),
            EvaluationStop::Invalid => EvaluationStatus::Invalid,
        };
        EvaluationReport {
            status,
            charged: scan.charged,
        }
    }

    pub(crate) fn into_checked(self) -> Vec<ProofEntry> {
        self.checked
    }

    /// Exhaustion makes the complete certificate available for reuse.
    pub fn exclusion(&self) -> Option<Exclusion<'_>> {
        if self.checked.len() == self.snapshot.entries.len() {
            Some(Exclusion {
                snapshot: self.snapshot,
                mask: self.mask,
                grade: self.grade,
                certificate: &self.checked,
            })
        } else {
            None
        }
    }
}

pub enum AttemptStatus<'a> {
    Replayed(Exclusion<'a>),
    ReplayPaused(Cursor<'a>),
    Evaluated(EvaluationStatus<'a>),
    Inconclusive,
}

pub struct Attempt<'a> {
    pub status: AttemptStatus<'a>,
    pub charged: usize,
}

impl<'a> Exclusion<'a> {
    /// Check the weakening and try reusing the certificate first. Failed
    /// replay is charged before examining rows for a new explanation.
    pub fn try_weaken(&self, mask: &'a [Option<u32>], fuel: usize) -> Attempt<'a> {
        if mask.len() != self.mask.len() || mask.len() >= fuel {
            return Attempt {
                status: AttemptStatus::Inconclusive,
                charged: 0,
            };
        }
        let proposal = 1 + mask.len();
        if !implies(self.mask, mask) {
            return Attempt {
                status: AttemptStatus::Inconclusive,
                charged: proposal,
            };
        }
        let replay = self.replay_at(mask, fuel - proposal);
        let charged = proposal + replay.charged;
        match replay.status {
            Status::Rejected(exclusion) => Attempt {
                status: AttemptStatus::Replayed(exclusion),
                charged,
            },
            Status::Suspended(cursor) => Attempt {
                status: AttemptStatus::ReplayPaused(cursor),
                charged,
            },
            Status::Invalid => {
                let result = reevaluate(self.snapshot, mask, self.grade, fuel - charged);
                Attempt {
                    status: AttemptStatus::Evaluated(result.status),
                    charged: charged + result.charged,
                }
            }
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

    #[test]
    fn rechecks_the_same_rows_and_charges_failed_learning() {
        let entries = [
            Entry::Alternative,
            pair(
                row(&[Some(1), None], &[0], 1),
                row(&[None, Some(0)], &[1], 1),
            ),
            Entry::Alternative,
            pair(
                row(&[Some(0), None], &[0], 1),
                row(&[None, Some(1)], &[0], 1),
            ),
        ];
        let proof = [
            ProofEntry::Alternative,
            ProofEntry::Reject(Reason::LeftDemand(0)),
            ProofEntry::Alternative,
            ProofEntry::Reject(Reason::RightDemand(1)),
        ];
        let snap = snapshot(2, &entries);
        let Status::Rejected(exclusion) = replay(snap, &[Some(0), Some(0)], 2, &proof, 4).status
        else {
            panic!("the initial exclusion checks");
        };
        let first = exclusion.try_weaken(&[None, Some(0)], 6);
        assert_eq!(first.charged, 6);
        let AttemptStatus::Evaluated(EvaluationStatus::Paused(cursor)) = first.status else {
            panic!("failed replay leaves only one marker's worth of credit");
        };
        let continued = cursor.resume(17);
        assert_eq!(continued.charged, 17);
        let EvaluationStatus::Exhausted(done) = continued.status else {
            panic!("alternate reasons cover every row");
        };
        let generalized = done.exclusion().expect("complete replayable certificate");
        assert_eq!(
            generalized.probe(&[Some(1), Some(0)], 2, 3).answer,
            Some(true)
        );
        let changed = generalized.try_weaken(&[None, None], 32);
        assert_eq!(changed.charged, 25);
        let AttemptStatus::Evaluated(EvaluationStatus::Witness(witness)) = changed.status else {
            panic!("removing the decisive pin enables a row");
        };
        assert_eq!(witness.position(), 3);
        assert_eq!(witness.coordinate(0), Some(0));
        assert_eq!(witness.coordinate(1), Some(1));
        assert_eq!(witness.coordinate(2), None);
        assert_eq!(generalized.probe(&[None, Some(0)], 2, 3).answer, Some(true));
    }
}
