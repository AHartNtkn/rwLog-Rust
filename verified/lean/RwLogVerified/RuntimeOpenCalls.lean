import RwLogVerified.GraphCompletionLayers
import RwLogVerified.RuntimeRootCompletion
import RwLogVerified.RuntimeActivation
import RwLogVerified.RuntimeCompletion
import RwLog.Runtime.ScopedPublication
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


open ScopedEngineCorrect (BackingAt Demand)

/-- The compiler's recorded local split has a meaning in the current
append-only tape and is indexed by its original instruction. -/
structure ProbeContext (plan : DecodedPlan) (M : Interp) (original : Usize) where
  term : Usize → Pat
  source : List GraphOpenCalls.Instruction
  graphs : Nat → Graph
  builder : GraphOpenCalls.Builder
  nodes : List GraphOpenCalls.Instruction
  env : Name → PRel
  probe : rwlog_graph.open_calls.CompletionProbe
  named : builder.cut.probes.val[original.val]? = some (some probe)
  probes : GraphOpenCalls.ProbesAt term M source graphs builder
  keeps : GraphOpenCalls.tape source builder <+: nodes
  reads : GraphLowering.DecodesTape plan term nodes
  originalAt : ∀ σ, (graphs original.val).holds M env σ → ∃ depth, plan.DerivesWithin M depth original.val σ

/-- A resume ticket retains the native local probe decision and the
recorded split of the original instruction. -/
structure ResumeAt (plan : DecodedPlan) (M : Interp) (original instruction : Usize)
    extends ProbeContext plan M original where
  gate : completion.LocalProbe
  fromDemand : gate.original = original
  fromSplit : gate.retained = probe.without_calls
  selected : RuntimeCompletion.ProbeSelection gate (some instruction)

/-- If the callback resumed the original instruction, reuse its derivation.
If it resumed the call-free variant, embed that derivation into the original
meaning by allowing the original call environment. -/
theorem ResumeAt.backing {plan : DecodedPlan} {M : Interp} {original instruction : Usize}
    (resume : ResumeAt plan M original instruction) (key : DemandSemantics.Bindings) (σ : Assignment) :
    BackingAt plan M ⟨original.val, key⟩ instruction.val σ := by
  intro depth allowed
  have chosen := resume.selected.2
  cases empty : resume.gate.empty with
  | false =>
    have same : instruction = original := by simpa [empty, resume.fromDemand] using chosen
    exact ⟨depth, same ▸ allowed.2⟩
  | true =>
    have same : instruction = resume.probe.without_calls := by simpa [empty, resume.fromSplit] using chosen
    obtain ⟨retained, _, _⟩ := resume.probes _ _ resume.named
    have allowedAt : plan.DerivesWithin M depth resume.probe.without_calls.val σ := by
      rw [← same]
      exact allowed.2
    have without := ((retained.extend resume.keeps).exact_at plan resume.reads depth σ).mp allowedAt
    exact resume.originalAt σ ((resume.graphs original.val).holds_mono M bot_le σ without)

/-- Appending instructions preserves the decoding of the stored
call-free split and the original demand it backs. -/
def ProbeContext.extend {before after : DecodedPlan} {M : Interp} {original : Usize}
    (resume : ProbeContext before M original) (kept : before.nodes.toList <+: after.nodes.toList) :
    ProbeContext after M original :=
  { resume with
    reads := by
      intro pc code stored
      have decoded : before.nodes.toList[pc]? = some (GraphLowering.decodeInstruction resume.term code) := by
        simpa using resume.reads pc code stored
      obtain ⟨tail, longer⟩ := kept
      have found : after.nodes.toList[pc]? = some (GraphLowering.decodeInstruction resume.term code) := by
        rw [← longer, List.getElem?_append_left (List.getElem?_eq_some_iff.mp decoded).1, decoded]
      simpa using found
    originalAt := by
      intro σ held
      obtain ⟨depth, derived⟩ := resume.originalAt σ held
      exact ⟨depth, DecodedPlan.DerivesWithin.extend _ derived kept⟩ }

def ResumeAt.extend {before after : DecodedPlan} {M : Interp} {original instruction : Usize}
    (resume : ResumeAt before M original instruction) (kept : before.nodes.toList <+: after.nodes.toList) :
    ResumeAt after M original instruction :=
  { resume with toProbeContext := resume.toProbeContext.extend kept }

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
