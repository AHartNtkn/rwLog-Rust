import RwLogVerified.SynthesisBatch.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisBatch

open RwLog.Optimized.Synthesis (Example Provenance Demand)
open RwLog.Optimized.SynthesisIndex (Index)
open SynthesisIndex (maxCells countResult)

variable {nm : Option Nat → Sym} {names : Nat → Name}

theorem max_examples_spec : synthesis_batch.MAX_EXAMPLES ⦃ bound => bound.val = maxCells ⦄ := by
  simpa only [synthesis_batch.MAX_EXAMPLES, synthesis_index.MAX_CELLS] using SynthesisIndex.max_cells_spec

def StartedAt {slots : Nat} (nm : Option Nat → Sym) (names : Nat → Name) (P : Program)
    (d : Demand slots) (cap : Nat) (model : List (Index slots)) (grammar : Provenance slots)
    (examples : List (Example slots)) (candidateLimit : U128) (plan : Plan) (session : eval.Unfolding) :
    synthesis_batch.Start → Prop
  | .Ready state => BatchAt nm names P d cap model grammar examples candidateLimit state ∧
      state.plan = plan ∧ state.session = session ∧ state.ordinal.val = 0 ∧ state.phase = .Read
  | .Refused returned raw error => returned = session ∧ raw = plan ∧ error = .ExampleLimit ∧
      maxCells < plan.examples.val.length

/-- Start at ordinal zero with exactly the requested bounded prefix. -/
theorem start_spec {slots cap : Nat} {d : Demand slots} (P : Program) (model : List (Index slots))
    (grammar : Provenance slots) (examples : List (Example slots)) (plan : Plan)
    (session : eval.Unfolding) (candidateLimit : U128)
    (hplan : PlanAt nm names P d cap model grammar examples plan) (hs : UnfoldingAt nm names P session) :
    synthesis_batch.start session plan candidateLimit ⦃ out =>
      StartedAt nm names P d cap model grammar examples candidateLimit plan session out ⦄ := by
  unfold synthesis_batch.start
  dsimp only
  step with max_examples_spec as ⟨bound, hbound⟩
  split
  · rw [WP.spec_ok]
    exact ⟨rfl, rfl, rfl, by scalar_tac⟩
  · have hsize : plan.examples.val.length ≤ maxCells := by scalar_tac
    have hcount : synthesis_index.Index.count plan.index plan.root ⦃ out =>
        countResult (some (packed grammar)) out ⦄ := by
      have hc := SynthesisIndex.count_spec plan.index plan.root model hplan.rows
      rwa [hplan.represented.index_at hplan.rows] at hc
    step with hcount as ⟨count, hcount'⟩
    cases count with
    | Err error =>
      have he : some (packed grammar) = none := hcount'.2
      contradiction
    | Ok count =>
      obtain ⟨idx, hi, hval⟩ := hcount'
      have hidx := Option.some.inj hi
      subst idx
      dsimp only
      split
      · have hi : candidateLimit.val ≤ (packed grammar).count := by scalar_tac
        rw [WP.spec_ok]
        exact ⟨⟨hplan, hs, hsize, (Nat.min_eq_left hi).symm, Nat.zero_le _, trivial⟩, rfl, rfl, rfl, rfl⟩
      · have hi : (packed grammar).count ≤ candidateLimit.val := by scalar_tac
        rw [WP.spec_ok]
        exact ⟨⟨hplan, hs, hsize, hval.trans (Nat.min_eq_right hi).symm, Nat.zero_le _, trivial⟩,
          rfl, rfl, rfl, rfl⟩

theorem cursor_spec (state : State) : synthesis_batch.cursor state ⦃ out => out = state.ordinal ⦄ := by
  rw [synthesis_batch.cursor, WP.spec_ok]

theorem end_spec (state : State) : synthesis_batch.end state ⦃ out => out = state.end ⦄ := by
  rw [synthesis_batch.end, WP.spec_ok]

theorem ticks_spec (state : State) : synthesis_batch.ticks state ⦃ out => out = state.session.arena.ticks ⦄ := by
  exact unfolding_ticks_spec state.session

theorem release_spec (state : State) :
    synthesis_batch.release state ⦃ session plan => session = state.session ∧ plan = state.plan ⦄ := by
  rw [synthesis_batch.release, WP.spec_ok]
  exact ⟨rfl, rfl⟩

end RwLogVerified.SynthesisBatch
