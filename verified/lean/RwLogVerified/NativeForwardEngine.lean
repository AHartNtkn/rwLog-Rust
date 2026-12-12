import RwLogVerified.NativeDirectory
import RwLogVerified.NativeForwardPlan

open Aeneas Aeneas.Std Result rwlog_engine rwlog_engine.rwlog_agenda

namespace RwLogVerified.NativeForward

noncomputable section

open NativeDirectory (DirectoryAt)
open rwlog_native_graph

abbrev Edge := activation.Subscription
abbrev Registration := registry.Registration
abbrev Consumer := delivery.Consumer
abbrev Effect := core.result.Result engine.StepEffect engine.EngineError
abbrev ReceiptArray := Array (Option Registration) 2#usize

/-- This is the consumer constructed by the actual subscribe_route wrapper. -/
def consumer (target : Usize) : activation.Route → Consumer
  | .Forward => .Forward target
  | .Transport left right => .Transport target left right
  | .Hide count => .Hide target count

def input (registration : Registration) : completion.Input :=
  ⟨registration.source, registration.reader⟩

def forwardInputs (first : Registration) (second : Option Registration) : engine.Inputs :=
  .Forward (Array.make 2#usize [some (input first), second.map input])

private theorem exact_route {state next : NativeEngine} {target : Usize} {edge : Edge}
    {result : core.result.Result Registration engine.EngineError}
    (ran : engine.Engine.subscribe_route nativeStorage state target edge = .ok (result, next)) :
    engine.Engine.subscribe nativeStorage state edge.demand.instruction edge.demand.key
      (consumer target edge.route) = .ok (result, next) := by
  cases edge with
  | mk demand route =>
    cases route <;>
      simpa only [engine.Engine.subscribe_route, consumer, Std.bind_ok] using ran

/-- A successful ordered call to the live registry identifies exactly one producer
slot under the routed key and preserves earlier producer identities and queue. -/
structure Attached (target : Usize) (edge : Edge) (before after : NativeEngine)
    (registration : Registration) : Prop where
  operation : engine.Engine.subscribe nativeStorage before edge.demand.instruction edge.demand.key
    (consumer target edge.route) = .ok (.Ok registration, after)
  directory : DirectoryAt after.tables after.table_ids
  keepsKeys : before.tables.val.map engine.Table.demand <+: after.tables.val.map engine.Table.demand
  keepsQueue : before.pending <+: after.pending
  found : NativeDirectory.lookup edge.demand after.table_ids = some registration.source
  selected : (after.tables.val.map engine.Table.demand)[registration.source.val]? = some edge.demand

private theorem Attached.of_native {target : Usize} {edge : Edge} {before after : NativeEngine}
    {registration : Registration} (known : DirectoryAt before.tables before.table_ids)
    (operation : engine.Engine.subscribe_route nativeStorage before target edge = .ok (.Ok registration, after)) :
    Attached target edge before after registration := by
  have ran := exact_route operation
  obtain ⟨directory, keys, queue, exactSource⟩ := NativeDirectory.engine_subscribe_at before
    edge.demand.instruction edge.demand.key (consumer target edge.route) known ran
  obtain ⟨found, selected⟩ := exactSource registration rfl
  cases edge; cases ‹activation.Demand›
  exact ⟨ran, directory, keys, queue, found, selected⟩

/-- The first subscription may create a producer before a second subscription
resolves a shared producer; distinct inputs can therefore share one source slot. -/
inductive Attachments (target : Usize) (before : NativeEngine) (first : Edge) :
    Option Edge → NativeEngine → Registration → Option Registration → Prop where
  | single {after registration} : Attached target first before after registration →
      Attachments target before first none after registration none
  | pair {middle after firstRegistration secondRegistration second} :
      Attached target first before middle firstRegistration →
      Attached target second middle after secondRegistration →
      Attachments target before first (some second) after firstRegistration (some secondRegistration)

theorem Attachments.directory {target before first second after registration suffix}
    (ran : Attachments target before first second after registration suffix) :
    DirectoryAt after.tables after.table_ids := by
  cases ran with
  | single one => exact one.directory
  | pair one two => exact two.directory

theorem Attachments.keepsKeys {target before first second after registration suffix}
    (ran : Attachments target before first second after registration suffix) :
    before.tables.val.map engine.Table.demand <+: after.tables.val.map engine.Table.demand := by
  cases ran with
  | single one => exact one.keepsKeys
  | pair one two => exact one.keepsKeys.trans two.keepsKeys

theorem Attachments.keepsQueue {target before first second after registration suffix}
    (ran : Attachments target before first second after registration suffix) : before.pending <+: after.pending := by
  cases ran with
  | single one => exact one.keepsQueue
  | pair one two => exact one.keepsQueue.trans two.keepsQueue

theorem direct_prepare {before : NativeEngine} {target : Usize} {owner : engine.Table}
    {resolved : Option Usize} {prepared : activation.Prepared}
    (read : before.tables.val[target.val]? = some owner)
    (planned : before.plan.prepare_activation owner.demand resolved = .ok (.Ok prepared)) :
    engine.Engine.prepare_activation nativeStorage before target resolved = .ok (.Ok (owner.demand, prepared)) := by
  have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice engine.Table)
      (alloc.vec.Vec.deref before.tables) target = .ok (some owner) := by
    change Result.ok (alloc.vec.Vec.deref before.tables).val[target.val]? = .ok (some owner)
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using congrArg Result.ok read
  simp [engine.Engine.prepare_activation, found, planned, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err]

/-- The native activation writes exactly the completion input vector at the
owner's slot after the one or two successful registrations. -/
structure ForwardInstalled (target : Usize) (before after : NativeEngine)
    (first : Edge) (second : Option Edge) (effect : engine.StepEffect) : Prop where
  trace : ∃ frontier registration suffix owner remaining,
    Attachments target before first second frontier registration suffix ∧
    frontier.tables.val[target.val]? = some owner ∧
    rwlog_engine.rwlog_agenda.producer.retire frontier.outstanding.activations = .ok (.Ok (), remaining) ∧
    effect = .Activated target (Array.make 2#usize [some registration, suffix]) ∧
    after = { frontier with
      tables := frontier.tables.set target { owner with inputs := forwardInputs registration suffix },
      outstanding := { frontier.outstanding with activations := remaining } }

theorem keeps_demand_set {before : NativeDirectory.Tables} {source : Usize} {old new : engine.Table}
    (read : before.val[source.val]? = some old) (same : new.demand = old.demand) :
    (before.set source new).val.map engine.Table.demand = before.val.map engine.Table.demand := by
  have eq := (List.getElem?_eq_some_iff.mp read).2
  have bound := (List.getElem?_eq_some_iff.mp read).1
  rw [alloc.vec.Vec.set_val_eq, List.map_set]
  change (before.val.map engine.Table.demand).set source.val new.demand = _
  have selected : (before.val.map engine.Table.demand)[source.val]'(by simpa only [List.length_map] using bound) =
      old.demand := by simp [eq]
  rw [same, ← selected, List.set_getElem_self]

theorem ForwardInstalled.directory {target before after first second effect}
    (installed : ForwardInstalled target before after first second effect) :
    DirectoryAt after.tables after.table_ids := by
  obtain ⟨⟨frontier, registration, suffix, owner, remaining, calls, read, _, _, rfl⟩⟩ := installed
  have sameKeys := keeps_demand_set (new := { owner with inputs := forwardInputs registration suffix }) read rfl
  unfold DirectoryAt
  rw [sameKeys]
  exact calls.directory

theorem read_write {tables : NativeDirectory.Tables} {target : Usize} {updated : engine.Table}
    {back : engine.Table → NativeDirectory.Tables}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice engine.Table)
      tables target = .ok (updated, back)) :
    tables.val[target.val]? = some updated ∧ back = tables.set target := by
  have extract : alloc.vec.Vec.index_usize tables target = .ok updated := by
    unfold alloc.vec.Vec.index_mut at read
    change Std.bind (Slice.index_mut_usize tables.slice target) _ = _ at read
    obtain ⟨⟨table, setter⟩, observed, final⟩ := returnedBind read
    unfold Slice.index_mut_usize at observed
    change Std.bind (alloc.vec.Vec.index_usize tables target) _ = _ at observed
    obtain ⟨selected, readTable, packed⟩ := returnedBind observed
    cases Result.ok_injective packed
    cases Result.ok_injective final
    exact readTable
  have exactRead : target.val < tables.val.length := by
    by_contra improper
    simp [alloc.vec.Vec.index_usize, improper] at extract
  have found : tables.val[target.val]? = some updated := by
    simp [alloc.vec.Vec.index_usize, exactRead] at extract
    simpa [List.getElem?_eq_getElem exactRead] using congrArg some extract
  have indexSlice : Slice.index_mut_usize tables.slice target =
      .ok (updated, tables.slice.set target) := by
    unfold Slice.index_mut_usize
    change Std.bind (alloc.vec.Vec.index_usize tables target) _ = _
    rw [extract, Std.bind_ok]
  unfold alloc.vec.Vec.index_mut at read
  change Std.bind (Slice.index_mut_usize tables.slice target) _ = _ at read
  rw [indexSlice, Std.bind_ok] at read
  exact ⟨found, (congrArg Prod.snd (Result.ok_injective read)).symm⟩

theorem intoInput (registration : Registration) :
    core.convert.IntoFrom.into completion.Input.Insts.CoreConvertFromRegistration registration =
      .ok (input registration) := rfl

private theorem secondInput (registration : Option Registration) :
    core.option.Option.map P.Insts.CoreOpsFunctionFnOnceTupleRegistrationInput registration
      completion.Input.Insts.CoreConvertFromRegistration.from = .ok (registration.map input) := by
  cases registration with
  | none => rfl
  | some registration =>
    change Std.bind (.ok (input registration)) (fun value => .ok (some value)) = _
    rw [Std.bind_ok]
    rfl

def mappedRetire : core.result.Result Unit producer.ProducerError → core.result.Result Unit engine.EngineError
  | .Ok valid => .Ok valid
  | .Err .Invalid => .Err .InvalidTask
  | .Err .Capacity => .Err .Capacity

theorem retire_map (status : core.result.Result Unit producer.ProducerError) :
    core.result.Result.map_err P.Insts.CoreOpsFunctionFnOnceTupleProducerErrorEngineError status
      engine.producer_error = .ok (mappedRetire status) := by
  cases status with
  | Ok accepted => rfl
  | Err reason =>
    cases reason <;>
      change Std.bind (.ok _) (fun error : engine.EngineError =>
        .ok (.Err error : core.result.Result Unit engine.EngineError)) = _ <;> rw [Std.bind_ok] <;> rfl

/-- On success the actual native activation follows the selected forwarding
routes in order and records the exact native input handles in the owner table. -/
theorem activate_subscriptions {before after : NativeEngine} {target : Usize}
    {resolved : Option Usize} {owner : engine.Table} {first : Edge} {second : Option Edge}
    {effect : engine.StepEffect}
    (directory : DirectoryAt before.tables before.table_ids)
    (present : before.tables.val[target.val]? = some owner)
    (planned : before.plan.prepare_activation owner.demand resolved = .ok (.Ok (.Install (.Subscribe first second))))
    (ran : engine.Engine.activate nativeStorage before target resolved = .ok (.Ok effect, after)) :
    ForwardInstalled target before after first second effect := by
  unfold engine.Engine.activate at ran
  rw [direct_prepare present planned, Std.bind_ok] at ran
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
  obtain ⟨⟨firstStatus, middle⟩, firstRun, next⟩ := returnedBind ran
  cases firstStatus with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at next
  | Ok registration =>
    have firstAttached := Attached.of_native directory firstRun
    change Std.bind (.ok (.Continue registration : core.ops.control_flow.ControlFlow _ _)) _ = _ at next
    rw [Std.bind_ok] at next
    cases second with
    | none =>
      simp only [intoInput, secondInput, Std.bind_ok] at next
      obtain ⟨⟨table, back⟩, read, rest⟩ := returnedBind next
      obtain ⟨⟨retired, remaining⟩, retire, done⟩ := returnedBind rest
      obtain ⟨registeredTable, rfl⟩ := read_write read
      obtain ⟨mapped, actualMap, finished⟩ := returnedBind done
      rw [retire_map] at actualMap
      cases Result.ok_injective actualMap
      cases retired with
      | Err reason =>
        cases reason <;>
          simp [mappedRetire, Std.bind_ok,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at finished
      | Ok accepted =>
        cases accepted
        change Std.bind (.ok (.Continue () : core.ops.control_flow.ControlFlow _ _)) _ = _ at finished
        rw [Std.bind_ok] at finished
        have packed := Result.ok_injective finished
        exact ⟨⟨middle, registration, none, table, remaining, .single firstAttached, registeredTable, retire,
          (core.result.Result.Ok.inj (congrArg Prod.fst packed)).symm, (congrArg Prod.snd packed).symm⟩⟩
    | some edge =>
      obtain ⟨⟨secondStatus, frontier⟩, secondRun, next⟩ := returnedBind next
      cases secondStatus with
      | Err reason =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at next
      | Ok another =>
        have secondAttached := Attached.of_native firstAttached.directory secondRun
        change Std.bind (.ok (.Continue another : core.ops.control_flow.ControlFlow _ _)) _ = _ at next
        rw [Std.bind_ok] at next
        simp only [intoInput, secondInput, Std.bind_ok] at next
        obtain ⟨⟨table, back⟩, read, rest⟩ := returnedBind next
        obtain ⟨⟨retired, remaining⟩, retire, done⟩ := returnedBind rest
        obtain ⟨registeredTable, rfl⟩ := read_write read
        obtain ⟨mapped, actualMap, finished⟩ := returnedBind done
        rw [retire_map] at actualMap
        cases Result.ok_injective actualMap
        cases retired with
        | Err reason =>
          cases reason <;>
            simp [mappedRetire, Std.bind_ok,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at finished
        | Ok accepted =>
          cases accepted
          change Std.bind (.ok (.Continue () : core.ops.control_flow.ControlFlow _ _)) _ = _ at finished
          rw [Std.bind_ok] at finished
          have packed := Result.ok_injective finished
          exact ⟨⟨frontier, registration, some another, table, remaining, .pair firstAttached secondAttached,
            registeredTable, retire, (core.result.Result.Ok.inj (congrArg Prod.fst packed)).symm,
            (congrArg Prod.snd packed).symm⟩⟩

open RwLog RwLog.Runtime

/-- Tie the installed native input to a decoded instruction at the very address
selected by the public scheduler, including an explicitly resolved address. -/
theorem activate_decoded_subscriptions {before after : NativeEngine} {target : Usize}
    {resolved : Option Usize} {owner : engine.Table} {first : Edge} {second : Option Edge}
    {effect : engine.StepEffect} {decoded : DecodedPlan} {term : Usize → Pat}
    (directory : DirectoryAt before.tables before.table_ids)
    (present : before.tables.val[target.val]? = some owner)
    (tape : GraphLowering.DecodesTape decoded term before.plan.nodes.val)
    (planned : before.plan.prepare_activation owner.demand resolved = .ok (.Ok (.Install (.Subscribe first second))))
    (ran : engine.Engine.activate nativeStorage before target resolved = .ok (.Ok effect, after)) :
    ForwardInstalled target before after first second effect ∧
      ∃ instruction, decoded.nodes[(address owner.demand resolved).val]? = some instruction ∧
        DecodedRoutesAt (address owner.demand resolved) owner.demand.key instruction first second :=
  ⟨activate_subscriptions directory present planned ran, prepared_decoded_routes tape planned⟩

/-- Both concrete dispatch tags select the same native forward installer, with
resumption reading the actual resolved tape address. -/
theorem dispatch_decoded_subscriptions {before after : NativeEngine} {target : Usize}
    {resolved : Option Usize} {owner : engine.Table} {first : Edge} {second : Option Edge}
    {effect : engine.StepEffect} {decoded : DecodedPlan} {term : Usize → Pat}
    (directory : DirectoryAt before.tables before.table_ids)
    (present : before.tables.val[target.val]? = some owner)
    (tape : GraphLowering.DecodesTape decoded term before.plan.nodes.val)
    (planned : before.plan.prepare_activation owner.demand resolved = .ok (.Ok (.Install (.Subscribe first second))))
    (ran : engine.Engine.dispatch nativeStorage before
      (match resolved with
      | none => .Activate target
      | some instruction => .ResumeActivation target instruction) = .ok (.Ok effect, after)) :
    ForwardInstalled target before after first second effect ∧
      ∃ instruction, decoded.nodes[(address owner.demand resolved).val]? = some instruction ∧
        DecodedRoutesAt (address owner.demand resolved) owner.demand.key instruction first second := by
  apply activate_decoded_subscriptions directory present tape planned
  cases resolved <;> exact ran

end

end RwLogVerified.NativeForward
