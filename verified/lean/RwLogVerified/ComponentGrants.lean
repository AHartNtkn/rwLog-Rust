import RwLogVerified.ComponentResources

/-! Positive grants count public calls with a nonzero budget. Zero-work
polls may be interleaved freely. A component consumes exactly one slot per
positive grant until it or the protected evaluator completes. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std rwlog_certificate

inductive Grants : State → Nat → State → Prop where
  | stop (s : State) : Grants s 0 s
  | more {s m t : State} {work : Usize} {out : Report} {count : Nat}
      (call : step s work = .ok (out, m)) (rest : Grants m count t) :
      Grants s ((if work.val = 0 then 0 else 1) + count) t

variable {s t : State} {count spent : Nat}

theorem Run.grants (run : Run s spent t) : ∃ count, Grants s count t := by
  induction run with
  | stop => exact ⟨_, .stop _⟩
  | more call _ ih =>
    obtain ⟨_, rest⟩ := ih
    exact ⟨_, .more call rest⟩

private theorem prior {work : Usize} {first last : Gate.State} {events : List (Option machine.Step)}
    (trace : Gate.Service work true first events last)
    (pending : (Gate.stateQuery last).status = .Pending) :
    (Gate.stateQuery first).status = .Pending := by
  cases trace with
  | stop => exact pending
  | more _ served _ _ _ =>
    cases served with
    | tick before _ _ _ _ => exact before

private def Waiting (u : State) : Prop :=
  u.tables.closed = false ∧ (gateOf u).status = .Pending

private theorem charges (calls : Grants s count t) :
    ∃ work, Run s work t ∧ work ≤ count ∧ (Waiting t → Waiting s ∧ count ≤ work) := by
  induction calls with
  | stop => exact ⟨0, .stop _, le_rfl, fun h => ⟨h, le_rfl⟩⟩
  | @more s m t work out count call _ ih =>
    obtain ⟨paid, ran, within, waiting⟩ := ih
    have tr := step_transition call
    refine ⟨_, .more call ran, Nat.add_le_add ?_ within, ?_⟩
    · split
      · rename_i zero
        exact tr.budget.1.trans zero.le
      · exact tr.budget.2
    intro last
    obtain ⟨mid, enough⟩ := waiting last
    obtain ⟨_, served⟩ := tr.served
    obtain ⟨_, trace, _⟩ := Gate.advance_trace served
    have openRoot : s.tables.closed = false := by
      by_cases idle : out.reference.spent.val = 0
      · rw [← tr.idle idle]; exact mid.1
      · exact (tr.progress idle).1
    refine ⟨⟨openRoot, prior trace mid.2⟩, Nat.add_le_add ?_ enough⟩
    split
    · exact Nat.zero_le _
    · rename_i positive
      exact ((tr.paid positive openRoot).resolve_right (fun h => h mid.2)).ge

theorem Grants.accounted (calls : Grants s count t) :
    ∃ work, Run s work t ∧
      (t.tables.closed = false → (gateOf t).status = .Pending → count ≤ work) := by
  obtain ⟨_, run, _, charged⟩ := charges calls
  exact ⟨_, run, fun openRoot pending => (charged ⟨openRoot, pending⟩).2⟩

theorem Grants.exact_pending (calls : Grants s count t)
    (openRoot : t.tables.closed = false) (pending : (gateOf t).status = .Pending) :
    Run s count t := by
  obtain ⟨_, run, within, charged⟩ := charges calls
  exact Nat.le_antisymm within (charged ⟨openRoot, pending⟩).2 ▸ run

end RwLogVerified.Component
