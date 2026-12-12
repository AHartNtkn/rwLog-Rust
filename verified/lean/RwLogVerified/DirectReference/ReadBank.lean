import RwLogVerified.DirectReference.ReadOrder
import RwLogVerified.DirectTerm.Termination

/-! The actual matcher preserves the acyclic finite expansion rank at the
successful bank handed to readback. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result RwLog rwlog_certificate.rwlog_term

private theorem solution_keeps_bank {nodes : Slice Node} {spell : Nat → Sym}
    {before after : KernelState} {θ : Nat → Pat} {rank : View → Nat}
    (receipt : MatchStepAt rank nodes spell before θ after) (solved : after.phase = .Done .Solved) :
    after.bindings = before.bindings := by
  cases active : before.phase
  all_goals rw [MatchStepAt, active] at receipt
  case Done => exact congrArg (fun state : KernelState => state.bindings) receipt
  case Pending =>
    rcases receipt with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · rfl
    · cases solved
  case Left =>
    rcases receipt with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> cases solved
  case Right =>
    rcases receipt with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, compared, rfl⟩
    · cases solved
    · cases compared <;> cases solved
  case Occurs =>
    obtain ⟨_, _, phase, _, scan, _, rfl⟩ := receipt
    change phase = .Done .Solved at solved
    subst phase
    exact scan.2.2.elim

private theorem rank_unchanged {nodes : Slice Node} {spell : Nat → Sym} {before after : KernelState}
    {θ : Nat → Pat} {rank : View → Nat} (old : RankedMatch nodes spell before θ rank)
    (next : StepAt nodes spell before after) (same : after.bindings = before.bindings) :
    RankedMatch nodes spell after θ rank := by
  obtain ⟨witness, well⟩ := next.well
  have equal : witness = θ := model_unique (by simpa only [same] using well.model) old.correct.model
  exact ⟨equal ▸ well, same.symm ▸ old.expanded, same.symm ▸ old.ranks⟩

/-- Every actual non-rejecting matcher step preserves a finite expansion
rank, including the final transition exposing the solved bank. -/
theorem ranked_native_match_step {nodes : Slice Node} {spell : Nat → Sym}
    (distinct : Function.Injective spell) {before after : KernelState} {θ : Nat → Pat} {rank : View → Nat}
    (old : RankedMatch nodes spell before θ rank) (room : Room before) (step : NativeEdge nodes spell before after) :
    after.phase = .Done .NoSolution ∨ ∃ (next : Nat → Pat) (nextRank : View → Nat), RankedMatch nodes spell after next nextRank := by
  have native := match_step_receipt nodes spell distinct before θ old.correct rank old.ranks room.1 room.2
  rw [step.1] at native
  have physical := (WP.spec_ok _).mp native
  by_cases finished : ∃ status, before.phase = .Done status
  · obtain ⟨status, done⟩ := finished
    have identity : after = before := by simpa only [MatchStepAt, done] using physical
    exact .inr ⟨θ, rank, identity.symm ▸ old⟩
  · have outcome := measured_match_transition old physical step.2 (fun status done => finished ⟨status, done⟩)
    cases outcome with
    | solved accepted =>
      exact .inr ⟨θ, rank, rank_unchanged old step.2 (solution_keeps_bank physical accepted)⟩
    | rejected refused => exact .inl refused
    | next rankAt _ => exact .inr ⟨_, _, rankAt⟩

/-- A native trace reaching Solved preserves a finite expansion model for
the exact bank used by the protected reader. -/
theorem solved_trace_ranked {nodes : Slice Node} {spell : Nat → Sym} (distinct : Function.Injective spell)
    {start final : KernelState} {θ : Nat → Pat} {rank : View → Nat} {n : Nat}
    (old : RankedMatch nodes spell start θ rank)
    (trace : Trace (NativeEdge nodes spell) start n final)
    (space : ∀ i state, Trace (NativeEdge nodes spell) start i state → Room state)
    (solved : final.phase = .Done .Solved) :
    ∃ (model : Nat → Pat) (rank : View → Nat), RankedMatch nodes spell final model rank := by
  have observed :
      final.phase = .Done .NoSolution ∨ ∃ (model : Nat → Pat) (rank : View → Nat), RankedMatch nodes spell final model rank := by
    clear solved
    induction trace with
    | root => exact .inr ⟨θ, rank, old⟩
    | extend path step ih =>
      rcases ih with rejected | ⟨other, size, ranked⟩
      · left
        have same := step.1
        rw [direct.Kernel.step.eq_def, rejected] at same
        cases Result.ok_injective same
        exact rejected
      · exact ranked_native_match_step distinct ranked (space _ _ path) step
  rcases observed with impossible | ranked
  · rw [solved] at impossible
    cases impossible
  · exact ranked

end RwLogVerified.Runtime.Term

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate.rwlog_term

/-- The protected cursor takes its expansion rank from the solved native
bank, even when the semantic solver witness was introduced independently. -/
theorem solved_bank_read_order (ctx : ReadContext) (final : Runtime.Term.KernelState)
    (scope : ctx.scope = .Solved final.bindings) (well : ctx.Well)
    {θ : Nat → Pat} {rank : Runtime.Term.View → Nat}
    (modeled : Runtime.Term.RankedMatch ctx.base ctx.spell final θ rank) :
    ∃ rank, ReadOrder ctx rank := by
  rw [ReadContext.Well, scope] at well
  have same := Runtime.Term.model_unique well modeled.correct.model
  exact ordered_solver_readback ctx final.bindings scope (same.symm ▸ modeled.expanded)

end RwLogVerified.DirectReference
