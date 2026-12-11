import RwLogVerified.SynthesisBatch.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog

namespace RwLogVerified.SynthesisBatch

open RwLog.Optimized.Synthesis (Syntax Observation)
open SynthesisPoint (SymbolsAt InputsAt BuiltAt totalCost)

variable {nm : Option Nat → Sym} {names : Nat → Name}

theorem session_eq {before after : eval.Unfolding}
    (ha : after.arena = before.arena) (hd : after.definitions = before.definitions)
    (hm : after.memo = before.memo) : after = before := by
  cases before
  cases after
  simp_all

/-- The source point preflight charges only a cost that fits the allowance.
The representation and rollback come from the existing point builder. -/
theorem prepare_budget_spec {slots : Nat} (session : eval.Unfolding) (P : Program)
    (request : synthesis_point.Request) (environment : Slice U128) (symbols : synthesis_point.Symbols)
    (allowance : Usize) (p : Syntax slots) (o : Observation slots)
    (hs : UnfoldingAt nm names P session) (hsy : SymbolsAt nm symbols)
    (hinput : InputsAt nm session.arena request environment p o) :
    synthesis_point.prepare session request environment symbols allowance ⦃ out next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      BuiltAt nm names session.arena next.arena request environment allowance p o out ∧
      (match out with
        | .Ok _ => totalCost request.argument request.result environment.val ≤ allowance.val
        | .Err _ => True) ⦄ := by
  by_cases hcost : totalCost request.argument request.result environment.val ≤ allowance.val
  · step with SynthesisPoint.prepare_spec nm names session P request environment symbols allowance
      p o hs hsy hinput as ⟨out, next, hstate, hdefs, hmemo, hbuilt⟩
    exact ⟨hstate, hdefs, hmemo, hbuilt, by cases out with | Ok _ => exact hcost | Err _ => exact True.intro⟩
  · unfold synthesis_point.prepare eval.Unfolding.prepare_synthesis_point synthesis_point.build
    step with SynthesisPoint.room_spec session.arena allowance as ⟨b, _⟩
    split
    · step with SynthesisPoint.reserve_spec allowance request.argument environment request.result as ⟨r, hr⟩
      split
      · rename_i hc
        exact False.elim (hcost (hr.mp hc))
      · simp only [bind_ok]
        apply (WP.spec_ok _).mpr
        cases session
        exact ⟨hs, rfl, rfl, ⟨rfl, rfl, fun h => hcost h.2⟩, trivial⟩
    · simp only [bind_ok]
      apply (WP.spec_ok _).mpr
      cases session
      exact ⟨hs, rfl, rfl, ⟨rfl, rfl, fun h => hcost h.2⟩, trivial⟩

end RwLogVerified.SynthesisBatch
