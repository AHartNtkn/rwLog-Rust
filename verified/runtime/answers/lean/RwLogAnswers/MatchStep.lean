import RwLogAnswers.MatchMeasure

/-! Exact phase receipts for the extracted one-transition matching kernel. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term RwLogAnswers.OccursBudget

def MatchStepAt {M : Type} (members : M → Set View) (nodes : Slice Node) (symbol : Nat → Sym)
    (before : KernelState M) (θ : Nat → Pat) (after : KernelState M) : Prop :=
  match before.phase with
  | .Pending =>
    (before.pending.val = [] ∧ ∃ pending, pending.val = [] ∧
      after = { before with phase := .Done .Solved, pending }) ∨
    (∃ (left right : View) (pending : alloc.vec.Vec Equation),
      before.pending.val = pending.val ++ [(left, right)] ∧
      after = { before with phase := .Left left right, pending })
  | .Left l r =>
    (∃ next, Link nodes before.bindings.deref l next ∧ after = { before with phase := .Left next r }) ∨
    (∃ head, Ready nodes before.bindings.deref l head ∧ after = { before with phase := .Right l head r })
  | .Right l head r =>
    (∃ next, Link nodes before.bindings.deref r next ∧ after = { before with phase := .Right l head next }) ∨
    (∃ rightHead a b intermediate phase,
      Ready nodes before.bindings.deref r rightHead ∧
      TermAt nodes symbol before.bindings.val.length l a ∧ TermAt nodes symbol before.bindings.val.length r b ∧
      Compared nodes symbol before θ a b phase intermediate ∧ after = { intermediate with phase })
  | .Occurs target rhs =>
    ∃ term intermediate phase,
      TermAt nodes symbol before.bindings.val.length rhs term ∧
      ScanAt members nodes symbol θ before target rhs term phase intermediate ∧
      ScanReceipt nodes before.bindings.deref target rhs before.occurs.val (members before.memo)
        phase intermediate.occurs.val (members intermediate.memo) ∧ after = { intermediate with phase }
  | .Done _ => after = before

theorem scan_visit_valid {valid test : View → Prop} {stack : List ScanFrame} {v : View}
    (sound : SoundStack valid test stack) (queued : (.Visit v : ScanFrame) ∈ stack) : valid v := by
  induction sound with
  | nil => exact (List.not_mem_nil queued).elim
  | visit decoded _ ih =>
    rcases List.mem_cons.mp queued with same | there
    · exact unify.ScanFrame.Visit.inj same ▸ decoded
    · exact ih there
  | finish _ _ _ ih =>
    rcases List.mem_cons.mp queued with impossible | there
    · cases impossible
    · exact ih there

theorem match_step_receipt {M : Type} {impl : unify.OccursMemo M} {members : M → Set View}
    (laws : MemoLaws impl members) (nodes : Slice Node) (symbol : Nat → Sym)
    (injective : Function.Injective symbol) (before : KernelState M) (θ : Nat → Pat)
    (known : KernelWell members nodes symbol before θ)
    (pendingRoom : before.pending.val.length + 2 ≤ Usize.max)
    (occursRoom : before.occurs.val.length + 2 ≤ Usize.max) :
    unify.Unification.step impl before nodes ⦃ after => MatchStepAt members nodes symbol before θ after ⦄ := by
  rw [unify.Unification.step.eq_def]
  cases active : before.phase with
  | Done status =>
    apply (WP.spec_ok _).mpr
    simp [MatchStepAt, active]
  | Pending =>
    step with take_last_spec _ before.pending as ⟨entry, pending, taken⟩
    cases entry with
    | none =>
      exact (WP.spec_ok _).mpr (by rw [MatchStepAt, active]; exact .inl ⟨taken.1, pending, taken.2, rfl⟩)
    | some entry =>
      obtain ⟨left, right⟩ := entry
      exact (WP.spec_ok _).mpr (by rw [MatchStepAt, active]; exact .inr ⟨left, right, pending, taken, rfl⟩)
  | Left l r =>
    have ready := known.phase
    rw [active] at ready
    step with hop_spec nodes before.bindings.deref l as ⟨outcome, checked⟩
    cases outcome with
    | Err reason =>
      cases reason with
      | Limit => exact checked.elim
      | Malformed =>
        have read : ∃ head, HeadAt nodes before.bindings.deref.val.length l head := by
          simpa only [deref_list] using valid_head ready.2.2.1
        exact (checked read).elim
    | Ok hop =>
      cases hop with
      | Link next =>
        exact (WP.spec_ok _).mpr (by rw [MatchStepAt, active]; exact .inl ⟨next, checked, rfl⟩)
      | Ready head =>
        exact (WP.spec_ok _).mpr (by rw [MatchStepAt, active]; exact .inr ⟨head, checked, rfl⟩)
  | Right l head r =>
    have phase := known.phase
    rw [active] at phase
    obtain ⟨empty, memoEmpty, ⟨⟨a, rawL⟩, ⟨b, rawR⟩⟩, readyL⟩ := phase
    step with hop_spec nodes before.bindings.deref r as ⟨outcome, checked⟩
    cases outcome with
    | Err reason =>
      cases reason with
      | Limit => exact checked.elim
      | Malformed =>
        have read : ∃ h, HeadAt nodes before.bindings.deref.val.length r h := by
          simpa only [deref_list] using valid_head ⟨b, rawR⟩
        exact (checked read).elim
    | Ok hop =>
      cases hop with
      | Link next =>
        exact (WP.spec_ok _).mpr (by rw [MatchStepAt, active]; exact .inl ⟨next, checked, rfl⟩)
      | Ready h =>
        step with compare_spec impl nodes symbol injective before θ l r head h a b known.model
          readyL checked rawL rawR empty pendingRoom as ⟨phase, intermediate, compared⟩
        rw [MatchStepAt, active]
        exact .inr ⟨h, a, b, _, _, checked, rawL, rawR, compared, rfl⟩
  | Occurs target rhs =>
    have phase := known.phase
    rw [active] at phase
    obtain ⟨term, raw, inside, unused, different, invariants⟩ := phase
    have valid (v : View) (seen : (.Visit v : ScanFrame) ∈ before.occurs.val) :
        ∃ h, HeadAt nodes before.bindings.deref.val.length v h := by
      simpa only [deref_list] using valid_head (scan_visit_valid invariants.stack seen)
    have reports := WP.spec_and
      (scan_occurs_spec impl members laws nodes symbol θ before target rhs term known.model inside occursRoom invariants)
      (native_scan_receipt laws nodes before target rhs inside occursRoom valid)
    step with reports as ⟨phase, intermediate, semantic, receipt⟩
    rw [MatchStepAt, active]
    exact ⟨term, intermediate, phase, raw, semantic, receipt, rfl⟩

end RwLogAnswers
