import RwLogVerified.NativeForwardEngine
import RwLogVerified.NativeGroundKey
import RwLogVerified.RuntimeConstructorIndex
import RwLogVerified.RuntimeRoutes

open Aeneas Aeneas.Std Result rwlog_native_graph RwLog RwLog.Runtime
open rwlog_engine (NativeEngine nativeStorage returnedBind)

namespace RwLogVerified.NativePruning

noncomputable section

open ScopedEngineCorrect (EmptyDemand)
open RuntimeDemand (Normal decodeBindings)
open RuntimeMetadata (FullReadout KeyCertified Grounds)
open RuntimeConstructorIndex (SourceFlagsAt)
open NativeForward (address)

/-- These are the two checked early exits in the actual activation selector.
The mandatory check is reached only after the constructor check returns false. -/
def PrunedBy (input : plan.Plan) (pc : Usize) (key : demand.GroundKey) : Prop :=
  constructors.refutes input.constructor_empty.deref input.nodes.deref.len pc = .ok true ∨
    constructors.refutes input.constructor_empty.deref input.nodes.deref.len pc = .ok false ∧
      plan.activation_from input.nodes.deref.len input.mandatory.deref pc key = .ok false

private theorem refutes_native (flags : Slice Bool) (count pc : Usize) :
    constructors.refutes flags count pc = rwlog_graph.constructors.refutes flags count pc := rfl

private theorem activation_from_native (count : Usize) (facts : Slice (Option demand.GroundKey))
    (pc : Usize) (key : demand.GroundKey) :
    plan.activation_from count facts pc key = rwlog_graph.plan.activation_from count facts pc key := by
  simp only [plan.activation_from, rwlog_graph.plan.activation_from, plan.read_mandatory,
    rwlog_graph.plan.read_mandatory, demand.GroundKey.EMPTY, rwlog_graph.demand.GroundKey.EMPTY]
  rfl

/-- The native tape directly returns `Install Empty` when the on-tape
instruction is excluded by either of the two pruning checks. -/
theorem prepared_empty {input : plan.Plan} {incoming : activation.Demand} {resolved : Option Usize}
    (inside : (address incoming resolved).val < input.nodes.val.length)
    (pruned : PrunedBy input (address incoming resolved) incoming.key) :
    input.prepare_activation incoming resolved = .ok (.Ok (.Install .Empty)) := by
  have selected : activation.activation_at input.nodes.deref input.constructor_empty.deref
      input.mandatory.deref input.slots.deref (address incoming resolved) incoming.key = .ok (.Ok .Empty) := by
    have range : ¬ address incoming resolved ≥ input.nodes.deref.len := by
      have len : input.nodes.deref.len.val = input.nodes.val.length := by simp [alloc.vec.Vec.deref]
      scalar_tac
    unfold activation.activation_at
    rw [ite_eq_right range]
    rcases pruned with early | ⟨passes, rejected⟩
    · rw [early, Std.bind_ok]
      rfl
    · rw [passes, Std.bind_ok]
      change Std.bind (plan.activation_from input.nodes.deref.len input.mandatory.deref
        (address incoming resolved) incoming.key) _ = _
      rw [rejected, Std.bind_ok]
      rfl
  unfold plan.Plan.prepare_activation activation.prepare
  cases resolved with
  | none =>
    change activation.activation_at input.nodes.deref input.constructor_empty.deref input.mandatory.deref
      input.slots.deref incoming.instruction incoming.key = _ at selected
    simp [selected, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_none]
  | some pc =>
    change activation.activation_at input.nodes.deref input.constructor_empty.deref input.mandatory.deref
      input.slots.deref pc incoming.key = _ at selected
    simp [selected, core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_none]

theorem constructor_excludes (decoded : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    {input : plan.Plan} {pc : Usize} {key : demand.GroundKey}
    (known : SourceFlagsAt decoded input.nodes.deref input.constructor_empty.val)
    (returned : constructors.refutes input.constructor_empty.deref input.nodes.deref.len pc = .ok true) :
    EmptyDemand decoded M ⟨pc.val, decodeBindings identify (NativeGroundKey.keyFields key)⟩ := by
  have checked := RuntimeConstructorIndex.actual_refutes decoded M input.nodes.deref input.nodes.deref.len pc
    input.constructor_empty.deref (decodeBindings identify (NativeGroundKey.keyFields key))
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using known)
  rw [← refutes_native, returned, WP.spec_ok] at checked
  exact checked rfl

theorem mandatory_excludes (decoded : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (valid : Usize → Prop) {input : plan.Plan} {pc : Usize} {key : demand.GroundKey}
    (present : pc.val < input.nodes.val.length)
    (known : FullReadout (KeyCertified decoded identify valid) input.nodes.deref input.mandatory.val)
    (normal : Normal (NativeGroundKey.keyFields key)) (ground : Grounds valid (NativeGroundKey.keyFields key))
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b)
    (returned : plan.activation_from input.nodes.deref.len input.mandatory.deref pc key = .ok false) :
    EmptyDemand decoded M ⟨pc.val, decodeBindings identify (NativeGroundKey.keyFields key)⟩ := by
  have checked := RuntimeRoutes.activation_from_spec decoded M identify valid input.nodes.deref input.mandatory.deref
    input.nodes.deref.len pc (NativeGroundKey.keyFields key) (by simp)
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using present) normal ground
    (by simpa only [alloc.vec.Vec.deref, Slice.from_val] using known) canonical
  change plan.activation_from input.nodes.deref.len input.mandatory.deref pc (NativeGroundKey.keyFields key) =
    .ok false at returned
  rw [← activation_from_native, returned, WP.spec_ok] at checked
  exact checked rfl

/-- Every suppressed demand is empty at every finite source derivation depth.
The native key is decoded against the same term identities as both summaries. -/
theorem empty_of_pruning (decoded : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (valid : Usize → Prop) {input : plan.Plan} {pc : Usize} {key : demand.GroundKey}
    (present : pc.val < input.nodes.val.length)
    (knownFlags : SourceFlagsAt decoded input.nodes.deref input.constructor_empty.val)
    (knownFacts : FullReadout (KeyCertified decoded identify valid) input.nodes.deref input.mandatory.val)
    (normal : Normal (NativeGroundKey.keyFields key)) (ground : Grounds valid (NativeGroundKey.keyFields key))
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b)
    (pruned : PrunedBy input pc key) :
    EmptyDemand decoded M ⟨pc.val, decodeBindings identify (NativeGroundKey.keyFields key)⟩ := by
  rcases pruned with returned | ⟨_, returned⟩
  · exact constructor_excludes decoded M identify knownFlags returned
  · exact mandatory_excludes decoded M identify valid present knownFacts normal ground canonical returned

/-- Connect the concrete planner's early exit directly to the certified absent
answer set at the tape address which `prepare_activation` actually reads. -/
theorem ready_and_empty (decoded : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (valid : Usize → Prop) {input : plan.Plan} {incoming : activation.Demand} {resolved : Option Usize}
    (present : (address incoming resolved).val < input.nodes.val.length)
    (knownFlags : SourceFlagsAt decoded input.nodes.deref input.constructor_empty.val)
    (knownFacts : FullReadout (KeyCertified decoded identify valid) input.nodes.deref input.mandatory.val)
    (normal : Normal (NativeGroundKey.keyFields incoming.key))
    (ground : Grounds valid (NativeGroundKey.keyFields incoming.key))
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b)
    (pruned : PrunedBy input (address incoming resolved) incoming.key) :
    input.prepare_activation incoming resolved = .ok (.Ok (.Install .Empty)) ∧
      EmptyDemand decoded M ⟨(address incoming resolved).val,
        decodeBindings identify (NativeGroundKey.keyFields incoming.key)⟩ :=
  ⟨prepared_empty present pruned,
    empty_of_pruning decoded M identify valid present knownFlags knownFacts normal ground canonical pruned⟩

theorem constructor_bit {input : plan.Plan} {pc : Usize} {flag : Bool}
    (length : input.constructor_empty.val.length = input.nodes.val.length)
    (marked : input.constructor_empty.val[pc.val]? = some flag) :
    constructors.refutes input.constructor_empty.deref input.nodes.deref.len pc = .ok flag := by
  have count : input.constructor_empty.deref.len = input.nodes.deref.len := UScalar.eq_of_val_eq
    (by simpa [alloc.vec.Vec.deref] using length)
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Bool)
      input.constructor_empty.deref pc = .ok (some flag) := by
    change Result.ok input.constructor_empty.deref.val[pc.val]? = _
    simpa [alloc.vec.Vec.deref] using congrArg Result.ok marked
  simp [constructors.refutes, count, read]

theorem PrunedBy.of_flag {input : plan.Plan} {pc : Usize} {key : demand.GroundKey}
    (length : input.constructor_empty.val.length = input.nodes.val.length)
    (marked : input.constructor_empty.val[pc.val]? = some true) : PrunedBy input pc key :=
  Or.inl (constructor_bit length marked)

/-- Recover the native mandatory veto from the physical summary cell and the
actual ground-key narrowing result. An already certified empty cell vetoes
without running the key operation. -/
theorem PrunedBy.of_mandatory {input : plan.Plan} {pc : Usize} {key : demand.GroundKey}
    {summary : Option demand.GroundKey}
    (passes : constructors.refutes input.constructor_empty.deref input.nodes.deref.len pc = .ok false)
    (length : input.mandatory.val.length = input.nodes.val.length)
    (stored : input.mandatory.val[pc.val]? = some summary)
    (excludes : match summary with | none => True | some facts => demand.narrow key facts = .ok none) :
    PrunedBy input pc key := by
  have count : input.nodes.deref.len = input.mandatory.deref.len := UScalar.eq_of_val_eq
    (by simpa [alloc.vec.Vec.deref] using length.symm)
  have picked : input.mandatory.deref.val[pc.val]? = some summary := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using stored
  obtain ⟨inRange, atCell⟩ := List.getElem?_eq_some_iff.mp picked
  have present : pc < input.mandatory.deref.len := by scalar_tac
  have exactCell : plan.read_mandatory input.nodes.deref.len input.mandatory.deref pc = .ok summary := by
    simp [plan.read_mandatory, count, present, plan.read_summary, Slice.index_usize, inRange, atCell]
  apply Or.inr
  refine ⟨passes, ?_⟩
  unfold plan.activation_from
  rw [exactCell, Std.bind_ok]
  cases summary with
  | none => rfl
  | some facts => simp [plan.permits_activation, excludes, core.option.Option.is_some]

open rwlog_engine

/-- The accepted Empty branch writes only its outstanding activation counter.
This is obtained from the actual activation, with no artificial subscriber or
row-production work. -/
theorem activate_empty_effect {before after : NativeEngine} {target : Usize} {owner : engine.Table}
    {resolved : Option Usize} {effect : engine.StepEffect}
    (present : before.tables.val[target.val]? = some owner)
    (planned : before.plan.prepare_activation owner.demand resolved = .ok (.Ok (.Install .Empty)))
    (ran : engine.Engine.activate nativeStorage before target resolved = .ok (.Ok effect, after)) :
    ∃ remaining, remaining.val + 1 = before.outstanding.activations.val ∧
      effect = .Activated target (Array.make 2#usize [none, none]) ∧
      after = { before with outstanding := { before.outstanding with activations := remaining } } := by
  unfold engine.Engine.activate at ran
  rw [NativeForward.direct_prepare present planned, Std.bind_ok] at ran
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
  obtain ⟨⟨retired, remaining⟩, nativeRetired, rest⟩ := returnedBind ran
  obtain ⟨mapped, mappedAt, finisher⟩ := returnedBind rest
  rw [NativeForward.retire_map] at mappedAt
  cases Result.ok_injective mappedAt
  cases retired with
  | Err reason =>
    cases reason <;>
      simp [NativeForward.mappedRetire, Std.bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at finisher
  | Ok accepted =>
    cases accepted
    change Std.bind (.ok (.Continue () : core.ops.control_flow.ControlFlow _ _)) _ = _ at finisher
    rw [Std.bind_ok] at finisher
    have packed := Result.ok_injective finisher
    have actual : before.outstanding.activations.checked_sub 1#usize = some remaining := by
      unfold rwlog_engine.rwlog_agenda.producer.retire at nativeRetired
      simp only [Std.lift, Std.bind_ok] at nativeRetired
      cases removed : before.outstanding.activations.checked_sub 1#usize with
      | none => simp [removed] at nativeRetired
      | some count =>
        rw [removed] at nativeRetired
        exact congrArg some (congrArg Prod.snd (Result.ok_injective nativeRetired))
    have checked := Usize.checked_sub_bv_spec before.outstanding.activations 1#usize
    rw [actual] at checked
    have spent : remaining.val + 1 = before.outstanding.activations.val := by scalar_tac
    exact ⟨remaining, spent, (core.result.Result.Ok.inj (congrArg Prod.fst packed)).symm,
      (congrArg Prod.snd packed).symm⟩

/-- A successful ordinary or resumed native activation that prunes a certified
active demand has empty scoped source denotation and admits no new work. -/
theorem dispatch_pruned (decoded : DecodedPlan) (M : Interp) (identify : Usize → GTerm)
    (valid : Usize → Prop) {before after : NativeEngine} {target : Usize} {owner : engine.Table}
    {resolved : Option Usize} {effect : engine.StepEffect}
    (ownerAt : before.tables.val[target.val]? = some owner)
    (present : (address owner.demand resolved).val < before.plan.nodes.val.length)
    (knownFlags : SourceFlagsAt decoded before.plan.nodes.deref before.plan.constructor_empty.val)
    (knownFacts : FullReadout (KeyCertified decoded identify valid) before.plan.nodes.deref before.plan.mandatory.val)
    (normal : Normal (NativeGroundKey.keyFields owner.demand.key))
    (ground : Grounds valid (NativeGroundKey.keyFields owner.demand.key))
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b)
    (pruned : PrunedBy before.plan (address owner.demand resolved) owner.demand.key)
    (ran : engine.Engine.dispatch nativeStorage before
      (match resolved with | none => .Activate target | some pc => .ResumeActivation target pc) =
        .ok (.Ok effect, after)) :
    EmptyDemand decoded M ⟨(address owner.demand resolved).val,
      decodeBindings identify (NativeGroundKey.keyFields owner.demand.key)⟩ ∧
    ∃ remaining, remaining.val + 1 = before.outstanding.activations.val ∧
      effect = .Activated target (Array.make 2#usize [none, none]) ∧
      after = { before with outstanding := { before.outstanding with activations := remaining } } := by
  have ⟨prepared, absent⟩ := ready_and_empty decoded M identify valid present knownFlags knownFacts normal ground
    canonical pruned
  refine ⟨absent, activate_empty_effect ownerAt prepared ?_⟩
  cases resolved <;> exact ran

end

end RwLogVerified.NativePruning
