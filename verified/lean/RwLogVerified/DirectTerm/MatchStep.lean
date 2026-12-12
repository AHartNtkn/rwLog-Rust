import RwLogVerified.DirectTerm.ScanWork

/-! Exact phase receipts for the extracted one-transition matching kernel. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result rwlog_certificate.rwlog_term RwLog

def MatchStepAt (rank : View → Nat) (nodes : Slice Node) (symbol : Nat → Sym)
    (before : KernelState) (θ : Nat → Pat) (after : KernelState) : Prop :=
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
      ScanAt nodes symbol θ before target rhs term phase intermediate ∧
      SmallerScan rank before phase intermediate ∧ after = { intermediate with phase }
  | .Done _ => after = before

theorem match_step_receipt (nodes : Slice Node) (symbol : Nat → Sym)
    (injective : Function.Injective symbol) (before : KernelState) (θ : Nat → Pat)
    (known : KernelWell nodes symbol before θ)
    (rank : View → Nat) (ranks : Ranks nodes symbol before.bindings.deref rank)
    (pendingRoom : before.pending.val.length + 2 ≤ Usize.max)
    (occursRoom : before.occurs.val.length + 2 ≤ Usize.max) :
    direct.Kernel.step before nodes ⦃ after => MatchStepAt rank nodes symbol before θ after ⦄ := by
  rw [direct.Kernel.step.eq_def]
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
        step with compare_spec nodes symbol injective before θ l r head h a b known.model
          readyL checked rawL rawR empty pendingRoom as ⟨phase, intermediate, compared⟩
        rw [MatchStepAt, active]
        exact .inr ⟨h, a, b, _, _, checked, rawL, rawR, compared, rfl⟩
  | Occurs target rhs =>
    have phase := known.phase
    rw [active] at phase
    obtain ⟨term, raw, inside, unused, different, invariants⟩ := phase
    have valid (v : View) (seen : (.Visit v : ScanFrame) ∈ before.occurs.val) :
        ValidView nodes symbol before.bindings.deref.val.length v := by
      simpa only [deref_list] using scan_visit_valid invariants.stack seen
    have reports := WP.spec_and
      (scan_occurs_spec nodes symbol θ before target rhs term known.model inside occursRoom invariants)
      (scan_work_spec nodes symbol rank before target rhs ranks valid inside occursRoom)
    step with reports as ⟨phase, intermediate, semantic, receipt⟩
    rw [MatchStepAt, active]
    exact ⟨term, intermediate, phase, raw, semantic, receipt, rfl⟩

end RwLogVerified.Runtime.Term
