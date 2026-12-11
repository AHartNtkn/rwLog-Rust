import RwLog.Runtime.OpenCalls
import RwlogAgenda.Funs

/-! The native activation gate can replace an instruction only when the
closed upper producer excludes its call-dependent branches. -/

namespace RwLogVerified.RuntimeOpenCalls

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime rwlog_agenda

theorem resolve_probe_spec (closed empty : Bool) (original withoutCalls : Usize)
    (graph : Graph) (sorts : Sorts) (env : Name → PRel) (key : DemandSemantics.Bindings)
    (denote : Usize → Assignment → Prop)
    (originalAt : ∀ σ, denote original σ ↔ graph.holds sorts.interp env σ)
    (withoutAt : ∀ σ, denote withoutCalls σ ↔ graph.holds sorts.interp ⊥ σ)
    (emptyAt : closed = true → empty = true → ∀ σ, DemandSemantics.Holds key σ →
      ¬OpenCalls.Possible sorts.interp graph σ) :
    completion.resolve_probe closed empty original withoutCalls ⦃ out =>
      match out with
      | none => closed = false
      | some selected => closed = true ∧ selected = (if empty then withoutCalls else original) ∧
          ∀ σ, DemandSemantics.Holds key σ → (denote selected σ ↔ graph.holds sorts.interp env σ) ⦄ := by
  cases closed with
  | false => simp [completion.resolve_probe, WP.spec_ok]
  | true =>
    cases empty with
    | false => simp [completion.resolve_probe, WP.spec_ok, originalAt]
    | true =>
      simp only [completion.resolve_probe, ↓reduceIte, WP.spec_ok, true_and]
      intro σ requested
      exact (withoutAt σ).trans (OpenCalls.exact_of_empty env graph key (emptyAt rfl rfl) σ requested).symm

end RwLogVerified.RuntimeOpenCalls
