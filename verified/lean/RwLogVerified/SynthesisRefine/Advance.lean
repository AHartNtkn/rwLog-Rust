import RwLogVerified.SynthesisRefine.Entry

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog alloc.vec

namespace RwLogVerified.SynthesisRefine

open RwLog.Optimized.Synthesis (Example Provenance Demand Syntax satisfies_append)
open RwLog.Optimized.SynthesisIndex (Index)
open SynthesisBatch (Selected WorkBound packed)
open SynthesisObservation (Retained)
open SynthesisIndex (max_cells_lt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- A suffix step uses only the new examples. It returns the earlier accepted
evidence, now in the extended arena with the original ordinal and term handle. -/
theorem advance_spec {slots cap : Nat} {d : Demand slots} (hnm : Function.Injective nm)
    (state : State) (limits : synthesis_batch.Limits) (P : Program)
    (model : List (Index slots)) (grammar : Provenance slots) (earlier additional : List (Example slots))
    (p : Syntax slots) (h : ActiveAt nm names P d cap model grammar earlier additional p state)
    (hroom : ∀ witness position point, state.batch.phase = .Evaluate witness position point →
      ¬limits.depth > synthesis_batch.MAX_DEPTH → ¬limits.scans > synthesis_batch.MAX_SCANS →
      Room state.batch.session.arena (WorkBound (nm none) names P grammar additional state.batch limits)) :
    synthesis_refine.advance state limits ⦃ result =>
      Advanced nm names P d cap model grammar earlier additional p state limits result ⦄ := by
  unfold synthesis_refine.advance
  step with SynthesisBatch.advance_spec hnm state.batch limits P model grammar additional state.witness.next
    h.candidate.batch hroom as ⟨event, batch, taken⟩
  let after : State := { state with batch }
  have moved := h.candidate.with_batch taken
  have hplan : earlierPlan after = earlierPlan state := by
    unfold earlierPlan after
    dsimp only
    rw [taken.plan]
  have hchoice {q : Syntax slots} {raw : synthesis_witness.Witness}
      (hread : Selected nm after.batch.session.arena state.batch.plan grammar state.batch.ordinal raw q) : q = p := by
    have hold : (packed grammar).read state.batch.ordinal.val = some p := by
      rw [h.cursor]
      exact h.candidate.selected.read
    exact Option.some.inj (hread.read.symm.trans hold)
  have finish (outcome : synthesis_refine.Outcome) (ho : OutcomeAt earlier additional p outcome) :
      (do let result ← synthesis_refine.complete after outcome
          ok (synthesis_refine.Progress.Complete result)) ⦃ result =>
        Advanced nm names P d cap model grammar earlier additional p state limits result ⦄ := by
    step with complete_spec after outcome as ⟨result, hout⟩
    have hp := change_examples moved.batch.plan state.earlier moved.earlier_values
    have hs : SnapshotAt nm names P d cap model grammar earlier result.previous := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hout.plan]
        exact hp
      · rw [hout.session]
        exact moved.batch.session
      · rw [hout.session, hout.plan, hout.recorded]
        exact moved.recorded
    have hw : Selected nm result.previous.released.session.arena result.previous.released.plan grammar
        result.witness.ordinal result.witness p := by
      rw [hout.session, hout.plan, hout.witness]
      exact moved.selected
    have hevals : OutcomeAt earlier additional p result.outcome := by rwa [hout.outcome]
    have hkeep : Retained nm names P state.batch.session result.previous.released.session
        (WorkBound (nm none) names P grammar additional state.batch limits) := by
      rw [hout.session]
      exact taken.retained
    exact ⟨⟨hs, hout.witness, hout.additional.trans (congrArg synthesis_batch.Plan.examples taken.plan),
      hout.plan.trans hplan, hout.recorded, hw, h.candidate.earlier_checked, hevals⟩, hkeep⟩
  cases event with
  | Pending reason =>
    have hcursor : after.batch.ordinal = state.witness.ordinal := taken.event.1.trans h.cursor
    have hlimit : after.batch.end = state.witness.next := taken.endpos.trans h.limit
    rw [WP.spec_ok]
    exact ⟨⟨⟨moved, hcursor, hlimit⟩, rfl, hplan, rfl,
      congrArg synthesis_batch.Plan.examples taken.plan, taken.event⟩, taken.retained⟩
  | Done =>
    have he : state.witness.ordinal = state.witness.next := (h.cursor.symm.trans taken.event.1).trans h.limit
    have hn := h.candidate.selected.next
    have he' := congrArg UScalar.val he
    exact False.elim (by omega)
  | Accepted _ =>
    obtain ⟨_, _, q, hselected, hpass⟩ := taken.event
    have he := hchoice hselected
    subst q
    exact finish .Accepted ((satisfies_append earlier additional p).mpr ⟨h.candidate.earlier_checked, hpass⟩)
  | Refuted _ position =>
    obtain ⟨_, _, q, e, hselected, hpos, hchecked, hbad⟩ := taken.event
    have he := hchoice hselected
    subst q
    have hidx : position.val < additional.length := (List.getElem?_eq_some_iff.mp hpos).1
    have hin : position.val < state.batch.plan.examples.val.length :=
      h.candidate.batch.plan.examples.length_eq.symm ▸ hidx
    have hfit : state.earlier.val.length + position.val ≤ Usize.max :=
      (Nat.add_le_add_left hin.le _).trans (h.candidate.calls_fit.trans max_cells_lt.le)
    step with Usize.add_spec (x := state.earlier.len) (y := position) (by scalar_tac) as ⟨absolute, habsolute⟩
    have hsum : absolute.val = earlier.length + position.val := by
      simpa only [Vec.len_val, h.candidate.earlier_values.length_eq] using habsolute
    exact finish (.Refuted absolute) ⟨position.val, e, hsum, hpos, hchecked, hbad⟩

end RwLogVerified.SynthesisRefine
