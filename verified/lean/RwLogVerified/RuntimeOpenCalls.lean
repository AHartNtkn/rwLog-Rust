import RwLogVerified.GraphOpenCalls
import RwlogAgenda.Funs

/-! The native activation gate can replace an instruction only when the
closed upper producer excludes its call-dependent branches. -/

namespace RwLogVerified.RuntimeOpenCalls

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime rwlog_agenda

theorem resolve_probe_spec (closed empty more : Bool) (original withoutCalls : Usize)
    (graph : Graph) (sorts : Sorts) (env : Name → PRel) (key : DemandSemantics.Bindings)
    (denote : Usize → Assignment → Prop)
    (originalAt : ∀ σ, denote original σ ↔ graph.holds sorts.interp env σ)
    (withoutAt : ∀ σ, denote withoutCalls σ ↔ graph.holds sorts.interp ⊥ σ)
    (emptyAt : closed = true → empty = true → ∀ σ, DemandSemantics.Holds key σ →
      ¬OpenCalls.Possible sorts.interp graph σ) :
    completion.resolve_probe closed empty original withoutCalls more ⦃ out =>
      match out with
      | .Wait => closed = false
      | .Continue => closed = true ∧ empty = false ∧ more = true
      | .Activate selected => closed = true ∧ (empty = true ∨ more = false) ∧
          selected = (if empty then withoutCalls else original) ∧
          ∀ σ, DemandSemantics.Holds key σ → (denote selected σ ↔ graph.holds sorts.interp env σ) ⦄ := by
  cases closed with
  | false => simp [completion.resolve_probe, WP.spec_ok]
  | true =>
    cases empty with
    | false => cases more <;> simp [completion.resolve_probe, WP.spec_ok, originalAt]
    | true =>
      simp only [completion.resolve_probe, ↓reduceIte, WP.spec_ok, true_and, true_or]
      intro σ requested
      exact (withoutAt σ).trans (OpenCalls.exact_of_empty env graph key (emptyAt rfl rfl) σ requested).symm

/-- A probe over a finite graft can select a backing instruction for the original demand. -/
theorem resolve_grafted_probe_spec (closed empty more : Bool) (original withoutCalls : Usize)
    (P : Program) (graph expanded : Graph) (graft : GraphOpenCalls.Grafted P graph expanded)
    (key : DemandSemantics.Bindings) (denote : Usize → Assignment → Prop)
    (originalAt : ∀ σ, denote original σ ↔ graph.holds P.sorts.interp (P.meaningAt P.sorts.interp) σ)
    (withoutAt : ∀ σ, denote withoutCalls σ ↔ expanded.holds P.sorts.interp ⊥ σ)
    (emptyAt : closed = true → empty = true → ∀ σ, DemandSemantics.Holds key σ →
      ¬OpenCalls.Possible P.sorts.interp expanded σ) :
    completion.resolve_probe closed empty original withoutCalls more ⦃ out =>
      match out with
      | .Wait => closed = false
      | .Continue => closed = true ∧ empty = false ∧ more = true
      | .Activate selected => closed = true ∧ (empty = true ∨ more = false) ∧
          selected = (if empty then withoutCalls else original) ∧
          ∀ σ, DemandSemantics.Holds key σ →
            (denote selected σ ↔ graph.holds P.sorts.interp (P.meaningAt P.sorts.interp) σ) ⦄ := by
  simpa only [graft.exact P.sorts.interp] using resolve_probe_spec closed empty more original withoutCalls
    expanded P.sorts (P.meaningAt P.sorts.interp) key denote
    (fun σ => (originalAt σ).trans (graft.exact P.sorts.interp σ).symm) withoutAt emptyAt

end RwLogVerified.RuntimeOpenCalls
