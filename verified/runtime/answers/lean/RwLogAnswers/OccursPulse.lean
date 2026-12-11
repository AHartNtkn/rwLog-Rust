import RwLogAnswers.CapturedViews
import RwLogVerified.Runtime.Term.Unification

/-! The live answer agenda supplies one credit at a time. The memoized
occurs budget is expressed at that actual extracted resume entry. -/

namespace RwLogAnswers.OccursBudget

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

noncomputable section

local instance : DecidableEq View := Classical.decEq _

/-- A native constructor comparison enters the memoized phase with the
single pending root and no remembered views. -/
theorem compared_starts_scan {M : Type} {members : M → Set View} {nodes : Slice Node} {symbol : Nat → Sym}
    {before after : KernelState M} {θ : Nat → Pat} {a b : Pat} {target : Usize} {rhs : View}
    (memoEmpty : members before.memo = ∅)
    (observed : Compared nodes symbol before θ a b (.Occurs target rhs) after) :
    PendingScan nodes after.bindings.deref target rhs 0 after.occurs.val (members after.memo) := by
  cases observed with
  | assign _ _ _ _ _ single =>
    simpa only [single, memoEmpty] using PendingScan.start

theorem Cursor.frames_length (cursor : Cursor View) : cursor.frames.length = cursor.tasks := by
  have size (ancestors : List (View × List View)) :
      (ancestors.flatMap (fun (key, rest) => unify.ScanFrame.Finish key ::
        rest.map unify.ScanFrame.Visit)).length =
      (ancestors.map fun frame => frame.2.length + 1).sum := by
    induction ancestors with
    | nil => rfl
    | cons frame ancestors ih =>
      rw [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ← ih]
      simp [Nat.add_comm]
  simp only [Cursor.frames, Cursor.tasks, List.length_append, List.length_map, size]

theorem PendingScan.stack_room {nodes : Slice Node} {env : Slice (Option View)} {target : Usize} {rhs : View}
    {symbol : Nat → Sym} {allowed : Finset View} {rank : View → Nat}
    (captured : CapturedViews nodes env symbol allowed rank) (seeded : rhs ∈ allowed)
    {used : Nat} {stack : List ScanFrame} {memo : Set View}
    (served : PendingScan nodes env target rhs used stack memo)
    (fits : 3 + 4 * allowed.card ≤ Usize.max) : stack.length + 2 ≤ Usize.max := by
  obtain ⟨_, cursor, related, accounted⟩ := served.account captured seeded
  have size : stack.length = cursor.tasks := by
    calc
      stack.length = stack.reverse.length := List.length_reverse.symm
      _ = cursor.tasks := by rw [related.stackAt, Cursor.frames_length]
  have limit := accounted.bound
  omega

/-- A live one-credit ticket executes exactly one scan event and records
its concrete resumable stack/memo update. -/
theorem one_credit_receipt {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) (nodes : Slice Node) (state : KernelState M) (target : Usize) (rhs : View)
    (active : state.phase = .Occurs target rhs)
    (inside : target.val < state.bindings.val.length)
    (room : state.occurs.val.length + 2 ≤ Usize.max)
    (valid : ∀ v, (.Visit v : ScanFrame) ∈ state.occurs.val →
      ∃ head, HeadAt nodes state.bindings.deref.val.length v head) :
    unify.Unification.resume impl state nodes (1#usize) ⦃ status after remaining =>
      remaining.val = 0 ∧ StatusAt status after.phase remaining ∧
        ScanReceipt nodes state.bindings.deref target rhs state.occurs.val (members state.memo)
          after.phase after.occurs.val (members after.memo) ⦄ := by
  let receipt (after : KernelState M) : Prop :=
    ScanReceipt nodes state.bindings.deref target rhs state.occurs.val (members state.memo)
      after.phase after.occurs.val (members after.memo)
  let validWork (held : KernelState M) (work : Usize) :=
    (work.val = 1 ∧ held = state) ∨ (work.val = 0 ∧ receipt held)
  have advance : ∀ held available remaining, remaining.val + 1 = available.val → validWork held available →
      unify.Unification.step impl held nodes ⦃ after => validWork after remaining ∧ True ⦄ := by
    intro held available remaining used heldAt
    rcases heldAt with ⟨one, same⟩ | ⟨empty, _⟩
    · subst held
      rw [unify.Unification.step.eq_def, active]
      step with native_scan_receipt laws nodes state target rhs inside room valid as ⟨phase, after, update⟩
      exact .inr ⟨by omega, update⟩
    · omega
  have start : validWork state (1#usize) := .inl ⟨rfl, rfl⟩
  apply WP.spec_mono (resume_budget_spec impl validWork (fun _ _ => True) nodes state (1#usize) start advance)
  rintro ⟨status, after, remaining⟩ ⟨⟨_, exactWork, _, _⟩, reported⟩
  rcases exactWork with ⟨notUsed, same⟩ | ⟨paid, update⟩
  · rw [same, active] at reported
    exact (by have zero := reported.2; omega : False).elim
  · exact ⟨paid, reported, update⟩

theorem bounded_occurs_pulse {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) (nodes : Slice Node) (state : KernelState M) (target : Usize) (rhs : View)
    (active : state.phase = .Occurs target rhs)
    (inside : target.val < state.bindings.val.length)
    {symbol : Nat → Sym} {allowed : Finset View} {rank : View → Nat}
    (captured : CapturedViews nodes state.bindings.deref symbol allowed rank) (seeded : rhs ∈ allowed)
    (fits : 3 + 4 * allowed.card ≤ Usize.max)
    {used : Nat} (served : PendingScan nodes state.bindings.deref target rhs used
      state.occurs.val (members state.memo)) :
    unify.Unification.resume impl state nodes (1#usize) ⦃ status after remaining =>
      remaining.val = 0 ∧
        ((status = .Paused ∧ after.phase = .Pending) ∨
          (status = .NoSolution ∧ after.phase = .Done .NoSolution) ∨
          (status = .Paused ∧ after.phase = .Occurs target rhs ∧
            PendingScan nodes state.bindings.deref target rhs (used + 1) after.occurs.val (members after.memo) ∧
            used + 1 ≤ 1 + 4 * allowed.card)) ⦄ := by
  obtain ⟨permitted, _⟩ := served.account captured seeded
  have valid (v : View) (seen : (.Visit v : ScanFrame) ∈ state.occurs.val) :
      ∃ head, HeadAt nodes state.bindings.deref.val.length v head := by
    obtain ⟨term, _, decoded, _⟩ := captured.ranked v (permitted v seen)
    exact valid_head ⟨term, decoded⟩
  have room := served.stack_room captured seeded fits
  step with one_credit_receipt laws nodes state target rhs active inside room valid
    as ⟨status, after, remaining, paid, reported, receipt⟩
  refine ⟨paid, ?_⟩
  rcases receipt.outcome with ended | failed | pending
  · rw [ended] at reported
    exact .inl ⟨reported.1, ended⟩
  · rw [failed] at reported
    exact .inr (.inl ⟨reported, failed⟩)
  · rw [pending] at reported
    have continuation := PendingScan.next served (pending ▸ receipt)
    exact .inr (.inr ⟨reported.1, pending, continuation, continuation.bound captured seeded⟩)

/-- At the service limit, the next native ticket finishes this phase and
still preserves the exact finite-term matching semantics. A successful
binding resumes equation processing. A refutation has no source unifier. -/
theorem occurs_phase_completes {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) (nodes : Slice Node) (state : KernelState M) (target : Usize) (rhs : View)
    (active : state.phase = .Occurs target rhs) (inside : target.val < state.bindings.val.length)
    {symbol : Nat → Sym} {allowed : Finset View} {rank : View → Nat}
    (injective : Function.Injective symbol) (well : ∃ θ, KernelWell members nodes symbol state θ)
    (pendingRoom : state.pending.val.length + 2 ≤ Usize.max)
    (captured : CapturedViews nodes state.bindings.deref symbol allowed rank) (seeded : rhs ∈ allowed)
    (fits : 3 + 4 * allowed.card ≤ Usize.max)
    (served : PendingScan nodes state.bindings.deref target rhs (1 + 4 * allowed.card)
      state.occurs.val (members state.memo)) :
    unify.Unification.resume impl state nodes (1#usize) ⦃ status after remaining =>
      RunAt members nodes symbol state (1#usize) status after remaining ∧ remaining.val = 0 ∧
        ((status = .Paused ∧ after.phase = .Pending) ∨
          (status = .NoSolution ∧ after.phase = .Done .NoSolution)) ⦄ := by
  have ready : CanRun members nodes symbol state (1#usize) :=
    ⟨well, pendingRoom, served.stack_room captured seeded fits⟩
  have semantic := resume_correct members impl laws nodes symbol injective state (1#usize) ready
  have pulse := bounded_occurs_pulse laws nodes state target rhs active inside captured seeded fits served
  apply WP.spec_mono (WP.spec_and semantic pulse)
  rintro ⟨status, after, remaining⟩ ⟨semantics, paid, succeeded | failed | continuing⟩
  · exact ⟨semantics, paid, .inl succeeded⟩
  · exact ⟨semantics, paid, .inr failed⟩
  · have beyond := continuing.2.2.2
    omega

end

end RwLogAnswers.OccursBudget
