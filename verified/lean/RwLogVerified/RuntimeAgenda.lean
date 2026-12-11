import RwlogAgenda.Funs
import RwLog.Runtime.SchedulerInvariant

/-! Refinement of the Rust cursor and lifecycle checks used by engine dispatch. -/

namespace RwLogVerified.RuntimeAgenda

open Aeneas Aeneas.Std Result
open rwlog_agenda

theorem consume_cursor_spec (next length : Usize) :
    consume_cursor next length ⦃ output =>
      match output with
      | none => length.val ≤ next.val
      | some read => next.val < length.val ∧ read.row = next ∧
          read.next.val = next.val + 1 ∧ (read.more = true ↔ next.val + 1 < length.val) ⦄ := by
  rw [consume_cursor]
  split
  · rw [WP.spec_ok]
    scalar_tac
  · step with Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac) as ⟨after, update⟩
    refine ⟨by scalar_tac, by scalar_tac, ?_⟩
    scalar_tac

theorem resume_prefix_spec (next limit : Usize) :
    resume_prefix next limit ⦃ output =>
      match output with
      | none => limit.val ≤ next.val + 1
      | some after => after.val = next.val + 1 ∧ after.val < limit.val ⦄ := by
  rw [resume_prefix]
  split
  · rw [WP.spec_ok]
    scalar_tac
  · step with Usize.add_spec (x := next) (y := 1#usize) (by scalar_tac) as ⟨after, update⟩
    split
    · rw [WP.spec_ok]
      exact ⟨by scalar_tac, by scalar_tac⟩
    · rw [WP.spec_ok]
      scalar_tac

/-- Success advances only the next expected ticket of the allocated range. -/
theorem dispatch_ticket_spec (first allocated ticket : U64) :
    dispatch_ticket first allocated ticket ⦃ output =>
      match output with
      | none => first.val ≠ ticket.val ∨ allocated.val ≤ ticket.val
      | some after => first.val = ticket.val ∧ ticket.val < allocated.val ∧ after.val = first.val + 1 ⦄ := by
  rw [dispatch_ticket]
  split
  · rw [WP.spec_ok]
    exact Or.inl (by scalar_tac)
  · split
    · rw [WP.spec_ok]
      exact Or.inr (by scalar_tac)
    · step with U64.add_spec (x := first) (y := 1#u64) (by scalar_tac) as ⟨after, update⟩
      exact ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩

/-- The capacity-refusal case of join admission includes both a cursor
mismatch and failure to represent the following row position. -/
def JoinAt (left : Bool) (row leftSeen rightSeen : Usize) (output : Option JoinStep) : Prop :=
  let own := if left then leftSeen.val else rightSeen.val
  match output with
  | none => row.val ≠ own ∨ Usize.max < row.val + 1
  | some update => row.val = own ∧
      (if left then
        update.left_seen.val = row.val + 1 ∧ update.right_seen = rightSeen ∧ update.opposite_limit = rightSeen
      else
        update.left_seen = leftSeen ∧ update.right_seen.val = row.val + 1 ∧ update.opposite_limit = leftSeen)

theorem join_prefix_spec (left : Bool) (row leftSeen rightSeen : Usize) :
    join_prefix left row leftSeen rightSeen ⦃ output => JoinAt left row leftSeen rightSeen output ⦄ := by
  cases left <;> simp [join_prefix, JoinAt]
  all_goals
    split
    · have checked := Usize.checked_add_bv_spec row 1#usize
      cases added : row.checked_add 1#usize <;> simp [added, lift] at checked ⊢ <;> scalar_tac
    · rw [WP.spec_ok]
      exact Or.inl (by scalar_tac)

/-- All six live counters must justify quiescence. The conditions use
unbounded logical counts rather than wrapping machine arithmetic. -/
def NoObligations (count : Outstanding) : Prop :=
  count.activations.val = 0 ∧ count.deliveries.val = 0 ∧ count.pairs.val = 0 ∧
    count.kernels.val = 0 ∧ count.reductions.val = 0 ∧ count.publications.val = 0

theorem outstanding_is_empty_spec (count : Outstanding) :
    count.is_empty ⦃ empty => empty = true ↔ NoObligations count ⦄ := by
  rw [Outstanding.is_empty]
  repeat' split
  all_goals rw [WP.spec_ok]
  all_goals simp only [NoObligations, decide_eq_true_eq]; scalar_tac

theorem classify_spec (queued : Bool) (count : Outstanding) (failed : Bool) :
    classify queued count failed ⦃ status =>
      (status = .Complete ↔ failed = false ∧ queued = false ∧ NoObligations count) ∧
      (status = .Pending ↔ failed = false ∧ queued = true) ∧
      (status = .Failed ↔ failed = true) ∧
      (status = .Unscheduled ↔ failed = false ∧ queued = false ∧ ¬ NoObligations count) ⦄ := by
  cases failed <;> cases queued
  · simp only [classify, Bool.false_eq_true, ite_false]
    step with outstanding_is_empty_spec count as ⟨empty, exactEmpty⟩
    cases empty <;> simp_all
  · simp [classify]
  · simp [classify]
  · simp [classify]

/-- The public status check also accounts for the actual FIFO ticket window. -/
theorem checked_lifecycle_spec (queued : Bool) (count : Outstanding) (failed : Bool)
    (first next : U64) :
    checked_lifecycle queued count failed first next ⦃ status =>
      (status = .Complete ↔ failed = false ∧ queued = false ∧ NoObligations count ∧ first = next) ∧
      (status = .Pending ↔ failed = false ∧ queued = true ∧ first < next) ∧
      (status = .Failed ↔ failed = true) ⦄ := by
  unfold checked_lifecycle
  step with classify_spec queued count failed as ⟨status, complete, pending, failure, quiet⟩
  cases status with
  | Pending =>
    simp only
    split <;> simp_all [WP.spec_ok]
  | Complete =>
    simp only
    split <;> simp_all [WP.spec_ok]
  | Failed => simp_all [WP.spec_ok]
  | Unscheduled => simp_all [WP.spec_ok]

open RwLog.Runtime.SchedulerInvariant

/-- Live delivery advances one owed row. Other readers' contributions are
unchanged, including reader roles sharing this producer. -/
theorem consume_cursor_delivery_debt (next length : Usize) (earlier later : List Nat) :
    consume_cursor next length ⦃ output =>
      match output with
      | none => length.val ≤ next.val
      | some read => debt length.val (earlier ++ next.val :: later) =
          1 + debt length.val (earlier ++ read.next.val :: later) ⦄ := by
  step with consume_cursor_spec next length as ⟨output, exactCursor⟩
  cases output with
  | none => exact exactCursor
  | some update =>
    obtain ⟨ready, _, incremented, _⟩ := exactCursor
    change debt length.val (earlier ++ next.val :: later) =
      1 + debt length.val (earlier ++ update.next.val :: later)
    rw [incremented]
    exact consume_debt _ _ _ _ ready

/-- The extracted cursor opens precisely the prior opposite prefix at the
unique event owning a pair. Bucket selection may reduce this prefix using
checked incompatibility, without moving its snapshot boundary. -/
theorem join_prefix_pair_owner (left : Bool) (row leftSeen rightSeen : Usize) (i j : Nat) :
    join_prefix left row leftSeen rightSeen ⦃ output =>
      match output with
      | none => True
      | some update =>
        Enters (leftSeen.val, rightSeen.val) (update.left_seen.val, update.right_seen.val) i j ↔
          if left then i = row.val ∧ j < update.opposite_limit.val
          else i < update.opposite_limit.val ∧ j = row.val ⦄ := by
  step with join_prefix_spec left row leftSeen rightSeen as ⟨output, exactJoin⟩
  cases output with
  | none => exact trivial
  | some update =>
    cases left with
    | false =>
      obtain ⟨same, l, r, limit⟩ := exactJoin
      change row.val = rightSeen.val at same
      change Enters (leftSeen.val, rightSeen.val) (update.left_seen.val, update.right_seen.val) i j ↔
        i < update.opposite_limit.val ∧ j = row.val
      rw [l, r, limit, same, right_enters]
    | true =>
      obtain ⟨same, l, r, limit⟩ := exactJoin
      change row.val = leftSeen.val at same
      change Enters (leftSeen.val, rightSeen.val) (update.left_seen.val, update.right_seen.val) i j ↔
        i = row.val ∧ j < update.opposite_limit.val
      rw [l, r, limit, same, left_enters]

end RwLogVerified.RuntimeAgenda
