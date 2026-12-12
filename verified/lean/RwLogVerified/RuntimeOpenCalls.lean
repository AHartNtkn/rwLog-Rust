import RwLogVerified.GraphCompletionLayers
import RwLogVerified.RuntimeRootCompletion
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

open RuntimeRootCompletion
open RuntimeRelay (OnSuccess)

/-- The live controller can watch the retained layer only after reading a sealed
empty upper table. That watched instruction is exact for the original demand. -/
theorem observe_layer_spec {S Error : Type} (host : completion.RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) (state : S) (node upper : Usize)
    (nodes : alloc.vec.Vec GraphOpenCalls.Instruction)
    (root retained : Usize) (roots : GraphSpanDriver.Roots) (term : Usize → Pat) (raw : Nat → Graph)
    (P : Program) (q : Rel) (compiled : (GraphProgramDriver.decodePlan nodes root roots term P.sorts).SourceAt P q)
    (order : GraphLowering.Postorder nodes.val) (source : GraphOpenCalls.SourceTape term raw nodes.val)
    (depth : Nat) (key : DemandSemantics.Bindings) (denote : Usize → Assignment → Prop)
    (retainedAt : ∀ σ, denote retained σ ↔
      (GraphCompletionLayers.describedLayers nodes.val order term raw depth root.val).holds P.sorts.interp ⊥ σ)
    (refuted : view.closed state upper = true → view.count state upper = 0#usize →
      ∀ σ, DemandSemantics.Holds key σ →
      ¬ OpenCalls.Possible P.sorts.interp (GraphCompletionLayers.describedLayers nodes.val order term raw depth root.val) σ) :
    completion.observe_root host state node (.Test upper retained) ⦃ out =>
      OnSuccess out.1 fun phase =>
        ObservedAt view state node (.Test upper retained) phase out.2 ∧
        ∀ table, phase = .Read table →
          view.watch state node retained table out.2 ∧
          ∀ σ, DemandSemantics.Holds key σ →
            (denote retained σ ↔ (compileGraph q).holds P.sorts.interp (P.meaningAt P.sorts.interp) σ) ⦄ := by
  apply WP.spec_mono (observe_root_spec host view laws state node (.Test upper retained))
  rintro ⟨result, next⟩ stepAt
  cases result with
  | Err => trivial
  | Ok phase =>
    refine ⟨stepAt, fun table read => ?_⟩
    subst phase
    change ObservedAt view state node (.Test upper retained) (.Read table) next at stepAt
    have closed : view.closed state upper = true := by
      by_contra pending
      simp [ObservedAt, pending] at stepAt
    have empty : view.count state upper = 0#usize := by
      by_contra nonempty
      simp [ObservedAt, closed, nonempty] at stepAt
    obtain ⟨watched, same, effect⟩ : ∃ watched, completion.RootPhase.Read table = .Read watched ∧
        view.watch state node retained watched next := by
      simpa only [ObservedAt, closed, ↓reduceIte, empty] using stepAt
    cases completion.RootPhase.Read.inj same
    exact ⟨effect, fun σ needed => (retainedAt σ).trans
      (GraphCompletionLayers.compiled_layer_refutation nodes root roots term raw P q compiled
        order source P.sorts.interp depth key (refuted closed empty) σ needed)⟩

end RwLogVerified.RuntimeOpenCalls
