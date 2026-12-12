import RwLogVerified.GraphCompletionLayers
import RwLogVerified.RuntimeRootCompletion
import RwLogVerified.RuntimeActivation
import RwlogAgenda.Funs

/-! The native activation gate can replace an instruction only when the
closed upper producer excludes its call-dependent branches. -/

namespace RwLogVerified.RuntimeOpenCalls

open Aeneas Aeneas.Std RwLog RwLog.Optimized RwLog.Runtime rwlog_agenda

/-- The local gate uses the entries selected by native preparation.
The two indexed split instructions keep their meanings as the tape
grows. Only a closed empty upper demand justifies the call-free result. -/
theorem resolve_probe_spec (closed empty : Bool) (demand : rwlog_graph.activation.Demand)
    (probe : rwlog_graph.open_calls.CompletionProbe)
    {allocationPlan live : DecodedPlan} {M : Interp} {pattern : Nat → Pat}
    {identify : Usize → GTerm} {valid : Usize → Prop} {term : Usize → Pat}
    {original nodes : List GraphOpenCalls.Instruction} {graphs : Nat → Graph}
    {builder : GraphOpenCalls.Builder} (env : Name → PRel)
    (prepared : RuntimeActivation.PreparedAt allocationPlan M pattern identify valid demand none
      builder.cut.probes.val[demand.instruction.val]?.join (.Ok (.Probe probe)))
    (probes : GraphOpenCalls.ProbesAt term M original graphs builder)
    (keeps : GraphOpenCalls.tape original builder <+: nodes)
    (reads : GraphLowering.DecodesTape live term nodes)
    (originalAt : ∀ σ, (∃ depth, live.DerivesWithin M depth demand.instruction.val σ) ↔
      (graphs demand.instruction.val).holds M env σ)
    (emptyAt : closed = true → empty = true → ∀ σ,
      DemandSemantics.Holds (RuntimeDemand.decodeBindings identify demand.key) σ →
      ¬ ∃ depth, live.DerivesWithin M depth probe.with_call.val σ) :
    completion.resolve_probe closed empty demand.instruction probe.without_calls ⦃ out =>
      match out with
      | none => closed = false
      | some selected =>
        closed = true ∧ selected = (if empty then probe.without_calls else demand.instruction) ∧
          ∀ σ, DemandSemantics.Holds (RuntimeDemand.decodeBindings identify demand.key) σ →
            ((∃ depth, live.DerivesWithin M depth selected.val σ) ↔
              (graphs demand.instruction.val).holds M env σ) ⦄ := by
  have named : builder.cut.probes.val[demand.instruction.val]? = some (some probe) := by
    have selected := prepared.2.1
    cases lookup : builder.cut.probes.val[demand.instruction.val]? with
    | none => simp [lookup] at selected
    | some option => simpa [lookup] using selected
  obtain ⟨retained, upper, _⟩ := probes _ _ named
  cases closed with
  | false => simp [completion.resolve_probe, WP.spec_ok]
  | true =>
    cases empty with
    | false => simp [completion.resolve_probe, WP.spec_ok, originalAt]
    | true =>
      simp only [completion.resolve_probe, ↓reduceIte, WP.spec_ok, true_and]
      intro σ requested
      have refuted (assignment : Assignment)
          (holds : DemandSemantics.Holds (RuntimeDemand.decodeBindings identify demand.key) assignment) :
          ¬ OpenCalls.Possible M (graphs demand.instruction.val) assignment := by
        intro possible
        exact emptyAt rfl rfl assignment holds ⟨0, ((upper.extend keeps).exact_at live reads 0 assignment).mpr possible⟩
      have exactRetained : (∃ depth, live.DerivesWithin M depth probe.without_calls.val σ) ↔
          (graphs demand.instruction.val).holds M ⊥ σ := by
        constructor
        · rintro ⟨depth, derives⟩
          exact ((retained.extend keeps).exact_at live reads depth σ).mp derives
        · intro holds
          exact ⟨0, ((retained.extend keeps).exact_at live reads 0 σ).mpr holds⟩
      exact exactRetained.trans
        (OpenCalls.exact_of_empty env (graphs demand.instruction.val)
          (RuntimeDemand.decodeBindings identify demand.key) refuted σ requested).symm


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
