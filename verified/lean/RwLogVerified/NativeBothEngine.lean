import RwLogVerified.NativeBothPlan
import RwLogVerified.NativeForwardPhysical

open Aeneas Aeneas.Std Result rwlog_engine rwlog_engine.rwlog_agenda

namespace RwLogVerified.NativeBoth

noncomputable section

open NativeDirectory (DirectoryAt)
open NativeForward (Registration input direct_prepare read_write intoInput mappedRetire retire_map)
open rwlog_native_graph

/-- Completion input cells use the original writer of each join side. -/
def joinInputs (left right : Registration) : engine.Inputs :=
  .Join (Array.make 2#usize [input left, input right])

/-- A successful native activation installs the two subscriptions in service
    order, then stores their original registration handles on the owner. -/
structure Installed (target : Usize) (before after : NativeEngine)
    (left right : activation.Demand) (effect : engine.StepEffect) : Prop where
  trace : ∃ middle frontier leftRegistration rightRegistration owner remaining,
    engine.Engine.subscribe nativeStorage before left.instruction left.key (.JoinLeft target) =
      .ok (.Ok leftRegistration, middle) ∧
    engine.Engine.subscribe nativeStorage middle right.instruction right.key (.JoinRight target) =
      .ok (.Ok rightRegistration, frontier) ∧
    frontier.tables.val[target.val]? = some owner ∧
    producer.retire frontier.outstanding.activations = .ok (.Ok (), remaining) ∧
    effect = .Activated target (Array.make 2#usize [some leftRegistration, some rightRegistration]) ∧
    after = { frontier with
      tables := frontier.tables.set target { owner with inputs := joinInputs leftRegistration rightRegistration },
      outstanding := { frontier.outstanding with activations := remaining } }

private theorem left_input {before next : NativeEngine} {target : Usize} {child : activation.Demand}
    {result : core.result.Result Registration engine.EngineError}
    (actual : engine.Engine.join_input nativeStorage before target child true = .ok (result, next)) :
    engine.Engine.subscribe nativeStorage before child.instruction child.key (.JoinLeft target) =
      .ok (result, next) := by
  simpa only [engine.Engine.join_input, ite_true, Std.bind_ok] using actual

private theorem right_input {before next : NativeEngine} {target : Usize} {child : activation.Demand}
    {result : core.result.Result Registration engine.EngineError}
    (actual : engine.Engine.join_input nativeStorage before target child false = .ok (result, next)) :
    engine.Engine.subscribe nativeStorage before child.instruction child.key (.JoinRight target) =
      .ok (result, next) := by
  simpa only [engine.Engine.join_input, Bool.false_eq_true, ite_false, Std.bind_ok] using actual

/-- The two child demands read by the actual Engine are exactly the ones
    installed on its successful join branch. -/
theorem activate_join {before after : NativeEngine} {target : Usize}
    {resolved : Option Usize} {owner : engine.Table} {left right : activation.Demand} {effect : engine.StepEffect}
    (present : before.tables.val[target.val]? = some owner)
    (planned : before.plan.prepare_activation owner.demand resolved = .ok (.Ok (.Install (.Join left right))))
    (ran : engine.Engine.activate nativeStorage before target resolved = .ok (.Ok effect, after)) :
    Installed target before after left right effect := by
  unfold engine.Engine.activate at ran
  rw [direct_prepare present planned, Std.bind_ok] at ran
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
  obtain ⟨⟨statusL, middle⟩, leftRan, run⟩ := returnedBind ran
  cases statusL with
  | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok registrationL =>
    change Std.bind (.ok (.Continue registrationL : core.ops.control_flow.ControlFlow _ _)) _ = _ at run
    rw [Std.bind_ok] at run
    obtain ⟨⟨statusR, frontier⟩, rightRan, run⟩ := returnedBind run
    cases statusR with
    | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok registrationR =>
      change Std.bind (.ok (.Continue registrationR : core.ops.control_flow.ControlFlow _ _)) _ = _ at run
      rw [Std.bind_ok] at run
      simp only [intoInput, Std.bind_ok] at run
      obtain ⟨⟨table, back⟩, read, remaining⟩ := returnedBind run
      obtain ⟨⟨retired, activations⟩, retire, done⟩ := returnedBind remaining
      obtain ⟨lookedUp, rfl⟩ := read_write read
      obtain ⟨mapped, actualMap, finished⟩ := returnedBind done
      rw [retire_map] at actualMap
      cases Result.ok_injective actualMap
      cases retired with
      | Err reason =>
        cases reason <;> simp [mappedRetire, Std.bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at finished
      | Ok accepted =>
        cases accepted
        change Std.bind (.ok (.Continue () : core.ops.control_flow.ControlFlow _ _)) _ = _ at finished
        rw [Std.bind_ok] at finished
        have packed := Result.ok_injective finished
        exact ⟨⟨middle, frontier, registrationL, registrationR, table, activations, left_input leftRan,
          right_input rightRan, lookedUp, retire, (core.result.Result.Ok.inj (congrArg Prod.fst packed)).symm,
          (congrArg Prod.snd packed).symm⟩⟩

end

end RwLogVerified.NativeBoth

open Aeneas Aeneas.Std Result RwLog RwLog.Runtime rwlog_engine rwlog_engine.rwlog_agenda
open rwlog_native_graph.activation (Demand)

namespace RwLogVerified.NativeBoth

noncomputable section

open NativeDirectory (DirectoryAt)
open NativeForward (Registration ReaderAt KeepsReaders keeps_set keeps_demand_set engine_subscribe_readers)
open RuntimeDemand (Normal)
open RuntimeMetadata (FullReadout Grounds KeyCertified)
open RuntimeRoutes (PairAt)

/-- Successful activation retains the selected demands and both reader routes
    in the physical tables, including when the two subscriptions share a producer. -/
structure ReadersAt (target : Usize) (before after : NativeEngine) (left right : Demand)
    (leftRegistration rightRegistration : Registration) (effect : engine.StepEffect) : Prop where
  activated : effect = .Activated target (Array.make 2#usize [some leftRegistration, some rightRegistration])
  installed : ∃ owner, after.tables.val[target.val]? = some owner ∧
    owner.inputs = joinInputs leftRegistration rightRegistration
  leftDemand : (after.tables.val.map engine.Table.demand)[leftRegistration.source.val]? = some left
  rightDemand : (after.tables.val.map engine.Table.demand)[rightRegistration.source.val]? = some right
  leftReader : ReaderAt after.tables leftRegistration (.JoinLeft target)
  rightReader : ReaderAt after.tables rightRegistration (.JoinRight target)
  directory : DirectoryAt after.tables after.table_ids
  keepsKeys : before.tables.val.map engine.Table.demand <+: after.tables.val.map engine.Table.demand
  keepsQueue : before.pending <+: after.pending

/-- The native index locates each requested child and the native reader vector
    stores its corresponding join-side consumer. -/
theorem Installed.readers {target : Usize} {before after : NativeEngine} {left right : Demand}
    {effect : engine.StepEffect} (installed : Installed target before after left right effect)
    (directory : DirectoryAt before.tables before.table_ids) :
    ∃ first second, ReadersAt target before after left right first second effect := by
  obtain ⟨⟨middle, frontier, first, second, owner, remaining, firstCall, secondCall, read, _, emitted, physical⟩⟩ := installed
  obtain ⟨firstDir, firstKeys, firstQueue, exactFirst⟩ := NativeDirectory.engine_subscribe_at before
    left.instruction left.key (.JoinLeft target) directory firstCall
  obtain ⟨secondDir, secondKeys, secondQueue, exactSecond⟩ := NativeDirectory.engine_subscribe_at middle
    right.instruction right.key (.JoinRight target) firstDir secondCall
  have firstRead : (middle.tables.val.map engine.Table.demand)[first.source.val]? = some left := by
    cases left
    exact (exactFirst first rfl).2
  have secondRead : (frontier.tables.val.map engine.Table.demand)[second.source.val]? = some right := by
    cases right
    exact (exactSecond second rfl).2
  have firstAt := List.prefix_iff_getElem?.mp secondKeys _ (List.getElem?_eq_some_iff.mp firstRead).1
  rw [(List.getElem?_eq_some_iff.mp firstRead).2] at firstAt
  have readerL := engine_subscribe_readers _ _ _ _ firstCall
  have readerR := engine_subscribe_readers _ _ _ _ secondCall
  let inputs := joinInputs first second
  have keeps : KeepsReaders frontier.tables after.tables := by
    rw [physical]
    exact keeps_set read List.prefix_rfl
  have mapped : after.tables.val.map engine.Table.demand = frontier.tables.val.map engine.Table.demand := by
    rw [physical]
    exact keeps_demand_set (new := { owner with inputs := inputs }) read rfl
  have recorded : after.tables.val[target.val]? = some { owner with inputs := inputs } := by
    rw [physical]
    change (frontier.tables.set target { owner with inputs := inputs }).val[target.val]? = _
    rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1]
  refine ⟨first, second, emitted, ⟨_, recorded, rfl⟩, ?_, ?_,
    (readerL.2 _ rfl).kept (readerR.1.trans keeps), (readerR.2 _ rfl).kept keeps, ?_, ?_, ?_⟩
  · rw [mapped]; exact firstAt
  · rw [mapped]; exact secondRead
  · unfold DirectoryAt
    rw [mapped]
    have sameIds : after.table_ids = frontier.table_ids := by rw [physical]
    rw [sameIds]
    exact secondDir
  · rw [mapped]
    exact firstKeys.trans secondKeys
  · rw [physical]
    exact firstQueue.trans secondQueue

/-- The successful native engine join records the children described by the
    scoped conjunction and by the two certified opposite-side summaries. -/
theorem activate_scoped_join {before after : NativeEngine} {target : Usize} {resolved : Option Usize}
    {owner : engine.Table} {left right : Demand} {effect : engine.StepEffect}
    {decoded : DecodedPlan} {M : Interp} {term : Usize → Pat} {identify : Usize → GTerm} {valid : Usize → Prop}
    (directory : DirectoryAt before.tables before.table_ids)
    (present : before.tables.val[target.val]? = some owner)
    (planned : before.plan.prepare_activation owner.demand resolved = .ok (.Ok (.Install (.Join left right))))
    (ran : engine.Engine.activate nativeStorage before target resolved = .ok (.Ok effect, after))
    (tape : GraphLowering.DecodesTape decoded term before.plan.nodes.val)
    (summaries : FullReadout (KeyCertified decoded identify valid) before.plan.nodes.deref before.plan.mandatory.val)
    (normal : Normal (NativeGroundKey.keyFields owner.demand.key))
    (ground : Grounds valid (NativeGroundKey.keyFields owner.demand.key))
    (canonical : ∀ a b, valid a → valid b → identify a = identify b → a = b) :
    (∃ first second, ReadersAt target before after left right first second effect) ∧
    PairAt decoded M identify valid (pcOf owner.demand resolved).val left.instruction.val right.instruction.val
      owner.demand.key (some (left.key, right.key)) :=
  ⟨(activate_join present planned ran).readers directory,
    (prepared_join planned).routes tape summaries normal ground canonical⟩

end

end RwLogVerified.NativeBoth
