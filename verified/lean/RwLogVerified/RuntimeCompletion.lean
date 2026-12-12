import RwLogVerified.RuntimeAgenda
import RwLog.Runtime.ScopedEngineCorrect

/-! Local table completion uses the closed input frontier and the table's
own row-producing obligations. A sealed empty input refutes a conjunction. -/

namespace RwLogVerified.RuntimeCompletion

open Aeneas Aeneas.Std Result rwlog_agenda
open completion (InputProgress)

def ProgressAt (closed : Bool) (cursor rows : Nat) : InputProgress → Prop
  | .Open => closed = false
  | .Unread => closed = true ∧ 0 < rows ∧ cursor ≠ rows
  | .Drained => closed = true ∧ 0 < rows ∧ cursor = rows
  | .Empty => closed = true ∧ rows = 0

/-- Read the actual local completion state using an immutable producer
row count and its consumer's independent cursor. -/
theorem input_progress_spec (closed : Bool) (cursor rows : Usize) :
    completion.input_progress closed cursor rows ⦃ out => ProgressAt closed cursor.val rows.val out ⦄ := by
  unfold completion.input_progress
  cases closed
  · exact (WP.spec_ok _).mpr rfl
  · simp only [ite_true]
    by_cases noRows : rows = 0#usize
    · rw [ite_eq_left noRows]
      exact (WP.spec_ok _).mpr ⟨rfl, by simp [noRows]⟩
    · have hasRows : 0 < rows.val := by scalar_tac
      rw [ite_eq_right noRows]
      split
      · rename_i exactCursor
        exact (WP.spec_ok _).mpr ⟨rfl, hasRows, congrArg UScalar.val exactCursor⟩
      · rename_i pending
        exact (WP.spec_ok _).mpr ⟨rfl, hasRows, fun equal => pending (UScalar.val_eq_imp _ _ equal)⟩

def Drained (input : InputProgress) : Prop := input = .Drained ∨ input = .Empty

def Ready (pending : Nat) (join : Bool) (left right : InputProgress) : Prop :=
  pending = 0 ∧ ((Drained left ∧ Drained right) ∨ (join = true ∧ (left = .Empty ∨ right = .Empty)))

/-- Native completion requires no remaining row-producing work and
either two drained inputs or a closed empty input to a conjunction. -/
theorem can_close_spec (pending : Usize) (join : Bool) (left right : InputProgress) :
    completion.can_close pending join left right ⦃ out => out = true ↔ Ready pending.val join left right ⦄ := by
  unfold completion.can_close
  by_cases idle : pending = 0#usize
  · rw [ite_eq_left idle]
    cases join <;> cases left <;> cases right <;>
      simp [completion.drained, Ready, Drained, idle, bind_ok, WP.spec_ok]
  · rw [ite_eq_right idle]
    have active : pending.val ≠ 0 := by scalar_tac
    simp [Ready, active, WP.spec_ok]

/-- Observations of a sealed producer are exact. A drained reader has
applied its whole retained prefix to its own input of the row operation. -/
structure InputAt {A : Type} (expected delivered : Set A) (progress : InputProgress) : Prop where
  allDelivered : Drained progress → delivered = expected
  empty : progress = .Empty → expected = ∅

theorem input_at_of_cursor {A Row : Type} (denote : List Row → Set A)
    (expected : Set A) (retained : List Row) (closed : Bool) (cursor : Nat) (progress : InputProgress)
    (reported : ProgressAt closed cursor retained.length progress)
      (exactRows : closed = true → denote retained = expected)
    (noRows : denote [] = ∅) :
    InputAt expected (denote (retained.take cursor)) progress := by
  constructor
  · rintro (rfl | rfl)
    · rw [List.take_of_length_le (Nat.le_of_eq reported.2.2.symm)]
      exact exactRows reported.1
    · have empty := List.length_eq_zero_iff.mp reported.2
      simp [empty, noRows, ← exactRows reported.1]
  · intro status
    subst progress
    simpa [List.length_eq_zero_iff.mp reported.2, noRows] using (exactRows reported.1).symm

/-- With the bounded row operator's exactness and the input frontiers,
a local seal gives an exact table. The annihilation laws apply to joins,
including when their other reader still has work. -/
theorem ready_exact {A B C : Type} {pending : Nat} {join : Bool}
    {left right : InputProgress} {leftFull leftSeen : Set A} {rightFull rightSeen : Set B} {output : Set C}
    (combine : Set A → Set B → Set C) (ready : Ready pending join left right)
    (lhs : InputAt leftFull leftSeen left) (rhs : InputAt rightFull rightSeen right)
    (ran : pending = 0 → output = combine leftSeen rightSeen)
    (leftZero : join = true → ∀ input, combine ∅ input = ∅)
    (rightZero : join = true → ∀ input, combine input ∅ = ∅) :
    output = combine leftFull rightFull := by
  rw [ran ready.1]
  rcases ready.2 with ⟨doneLeft, doneRight⟩ | ⟨isJoin, emptyLeft | emptyRight⟩
  · rw [lhs.allDelivered doneLeft, rhs.allDelivered doneRight]
  · rw [lhs.allDelivered (.inr emptyLeft), lhs.empty emptyLeft, leftZero isJoin, leftZero isJoin]
  · rw [rhs.allDelivered (.inr emptyRight), rhs.empty emptyRight, rightZero isJoin, rightZero isJoin]

/-- Compose the actual Rust completion decision with the operator's
inference receipt and the exact reader observations. -/
theorem can_close_exact {A B C : Type} (pending : Usize) (join : Bool) (left right : InputProgress)
    {leftFull leftSeen : Set A} {rightFull rightSeen : Set B} {output : Set C}
    (combine : Set A → Set B → Set C)
    (lhs : InputAt leftFull leftSeen left) (rhs : InputAt rightFull rightSeen right)
    (ran : pending.val = 0 → output = combine leftSeen rightSeen)
    (leftZero : join = true → ∀ input, combine ∅ input = ∅)
    (rightZero : join = true → ∀ input, combine input ∅ = ∅) :
    completion.can_close pending join left right ⦃ sealed =>
      sealed = true → output = combine leftFull rightFull ⦄ := by
  apply WP.spec_mono (can_close_spec pending join left right)
  intro _ exactSeal sealed
  exact ready_exact combine (exactSeal.mp sealed) lhs rhs ran leftZero rightZero

/-- A complete public report requires the root seal. An exact root may
finish while unrelated work remains. -/
theorem query_lifecycle_spec (queued : Bool) (count : Outstanding) (failed : Bool)
    (first next : U64) (closedRoot : Bool) :
    completion.query_lifecycle queued count failed first next closedRoot ⦃ status =>
      (status = .Complete ↔
        closedRoot = true ∧ ((failed = false ∧ queued = false ∧ RuntimeAgenda.NoObligations count ∧ first = next) ∨
        (failed = false ∧ queued = true ∧ first < next))) ∧
      (status = .Pending ↔ failed = false ∧ queued = true ∧ first < next ∧ closedRoot = false) ∧
      (status = .Failed ↔ failed = true) ⦄ := by
  unfold completion.query_lifecycle
  step with RuntimeAgenda.checked_lifecycle_spec queued count failed first next as ⟨status, complete, pending, failure⟩
  cases status <;> cases closedRoot <;> simp_all [WP.spec_ok]

open RwLog RwLog.Optimized RwLog.Runtime ScopedEngineCorrect in
/-- A public completion observes the entire sealed relation. The proof uses
table denotation, so the physical form of retained answers is immaterial. -/
theorem query_completion_exact {P : Program} {query : Rel} {plan : DecodedPlan}
    (compiled : plan.SourceAt P query) (observed : Demand → Assignment → Prop)
    (sound : Supported plan plan.sorts.interp (fun _ => observed))
    (queued : Bool) (count : Outstanding) (failed : Bool) (first next : U64) (closedRoot : Bool)
    (settled : closedRoot = true →
      Saved (plan := plan) (M := plan.sorts.interp) ⟨plan.root, []⟩ (fun _ => observed)) :
    completion.query_lifecycle queued count failed first next closedRoot ⦃ status =>
      status = .Complete → rootReport plan (fun _ => observed) 0 = P.pairs query ⦄ := by
  refine WP.spec_mono (query_lifecycle_spec queued count failed first next closedRoot) ?_
  intro status ⟨complete, _, _⟩ finished
  obtain ⟨_, saved⟩ := settled (complete.mp finished).1
  refine le_antisymm (root_report_sound compiled sound 0) ?_
  intro pair found
  obtain ⟨span, derived, witnessed⟩ := mem_pairs_iff_derives.mp found
  obtain ⟨depth, stage⟩ := plan.root_symbolic_stage compiled derived
  obtain ⟨σ, lhs, rhs, source⟩ := stage witnessed
  exact ⟨σ, lhs, rhs, saved depth σ ⟨by simp [DemandSemantics.Holds], source⟩⟩

end RwLogVerified.RuntimeCompletion
