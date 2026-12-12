import RwLogVerified.RuntimeRootDispatch

/-! Connect table and Activate ticket births to the native root
controller's watch callback before its phase epilogue. -/

namespace RwLogVerified.RuntimeRootDispatch

open Aeneas Aeneas.Std Result rwlog_agenda
open completion (RootPhase)
open RuntimeConsume (Work StorageAt StableFields)
open RuntimeSubscription (BirthDelta)

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : RuntimeProducer.ServiceView S (Work Job Row Reduce Key) Effect Error}
variable {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))}
variable {storage : StorageAt service pending} {first allocated : S → U64} {rows : S → List Row}

abbrev Readout.Births (readout : Readout storage first allocated rows) (before after : S) : Prop :=
  BirthDelta (readout.subscription.keys before) (readout.subscription.keys after) (pending before) (pending after)

/-- Physical demand slots for callbacks which only touch other fields.
The phase frames are tied to the exact returned controller state. -/
structure RegistryFrames (readout : Readout storage first allocated rows) : Prop where
  extend : ∀ before, readout.host.extend_layer before ⦃ out =>
    readout.subscription.keys out.2 = readout.subscription.keys before ⦄
  build : ∀ before, readout.host.schedule_build before ⦃ out =>
    readout.subscription.keys out.2 = readout.subscription.keys before ⦄
  copy : ∀ before root, readout.host.schedule_copy before root ⦃ out =>
    readout.subscription.keys out.2 = readout.subscription.keys before ⦄
  sealRoot : ∀ before root, readout.host.«seal» before root ⦃ out =>
    readout.subscription.keys out.2 = readout.subscription.keys before ⦄
  publish : ∀ before root row, readout.publishRow before root row ⦃ out =>
    readout.subscription.keys out.2 = readout.subscription.keys before ⦄
  buildPhase : ∀ before after root current next stepped event,
    service.dispatched before .BuildCompletion (.Ok event) after →
    readout.phase before = some current → readout.root before = some root →
    completion.build_root readout.host before root current readout.invalid = .ok (.Ok next, stepped) →
    readout.subscription.keys after = readout.subscription.keys stepped
  copyPhase : ∀ before after root current next stepped event,
    service.dispatched before (.CopyCompletion root) (.Ok event) after →
    readout.phase before = some current → readout.root before = some root →
    completion.copy_root readout.host before root current readout.invalid = .ok (.Ok next, stepped) →
    readout.subscription.keys after = readout.subscription.keys stepped
  observePhase : ∀ before after root current next stepped owns,
    service.closure.observeRoot before root (.Ok owns) after →
    readout.phase before = some current → readout.root before = some root →
    completion.observe_root readout.host before root current = .ok (.Ok next, stepped) →
    readout.subscription.keys after = readout.subscription.keys stepped

private theorem append_nonactivation (readout : Readout storage first allocated rows) {before after : S}
    {ticket : U64} {task : Work Job Row Reduce Key}
    (keys : readout.subscription.keys after = readout.subscription.keys before)
    (appended : pending after = pending before ++ [⟨ticket, task⟩])
    (other : ∀ slot, task ≠ .Activate slot) :
    readout.Births before after := by
  apply BirthDelta.of_no_births keys appended
  intro id slot member
  have same := List.mem_singleton.mp member
  exact other slot (congrArg queue.Ticketed.work same).symm

private theorem admit_nonactivation (readout : Readout storage first allocated rows) {before after : S}
    {owner nextOwner : Option producer.Producer} {task : Work Job Row Reduce Key}
    {result : core.result.Result Unit producer.ProducerError}
    (keys : readout.subscription.keys after = readout.subscription.keys before)
    (called : producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
      task owner = .ok (result, storage.storage after, storage.probe after, allocated after, nextOwner))
    (other : ∀ slot, task ≠ .Activate slot) :
    readout.Births before after :=
  BirthDelta.of_quiet keys (storage.admit_quiet called other)

private theorem Readout.seal_births (readout : Readout storage first allocated rows) (fields : RegistryFrames readout)
    (before : S) (target : Usize) :
    readout.host.«seal» before target ⦃ out => readout.Births before out.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (readout.sealRoot before target) (fields.sealRoot before target))
  rintro ⟨_, after⟩ ⟨⟨_, _, _, _, table, sealed, native, _, _, called⟩, keys⟩
  let build := producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork Job (publication.RowPublication Row) Reduce Key
  let readers := (readout.subscription.readersOf table).len
  let owed := (readout.subscription.cellOf table).outstanding
  let closed := readout.subscription.closedOf table
  have receipt := RuntimeRelay.seal_active_spec build storage.fifo storage.entries storage.fifoLaw
    producer.Work.CloseReaders readers target owed closed (storage.storage before) (allocated before)
    ((WP.spec_ok _).mpr rfl)
  dsimp only [build, readers, owed, closed] at receipt
  rw [called, WP.spec_ok] at receipt
  change RuntimeRelay.SealAt producer.Work.CloseReaders target readers owed closed
    (storage.entries (storage.storage before)) (storage.entries (storage.storage after))
    (allocated before) (allocated after) native (readout.subscription.closedOf sealed) at receipt
  rw [storage.aligned before, storage.aligned after] at receipt
  cases native with
  | Err error => exact BirthDelta.stable keys receipt.failed_unchanged.1
  | Ok done =>
    cases done
    have idle := receipt.idle
    simp only [RuntimeRelay.SealAt, idle, ne_self_iff_false, ite_false] at receipt
    split at receipt
    · exact BirthDelta.stable keys receipt.2.2.1
    · exact append_nonactivation readout keys receipt.2.1 (by nofun)

/-- The native watch's registry write precedes its close notification.
The table and ticket remain paired on each returned result. -/
theorem Readout.watch_births (readout : Readout storage first allocated rows) (before : S) (root instruction : Usize) :
    readout.host.watch before root instruction ⦃ out => readout.Births before out.2 ⦄ := by
  apply WP.spec_mono (readout.watch before root instruction)
  rintro ⟨_, after⟩ ⟨_, received⟩
  rcases received with ⟨_, rfl⟩ | ⟨_, _, _, directory, _, _, called, _⟩
  · exact BirthDelta.stable rfl rfl
  · exact (readout.subscription.probe_births directory called).delta

private theorem Readout.schedule_copy_births (readout : Readout storage first allocated rows)
    (fields : RegistryFrames readout) (before : S) (root : Usize) :
    readout.host.schedule_copy before root ⦃ out => readout.Births before out.2 ⦄ := by
  apply WP.spec_mono (WP.spec_and (readout.scheduleCopy before root) (fields.copy before root))
  rintro ⟨_, after⟩ ⟨⟨_, missing | queued⟩, keys⟩
  · exact BirthDelta.stable keys (congrArg pending missing.2)
  · obtain ⟨_, _, _, called⟩ := queued
    exact admit_nonactivation readout keys called (by nofun)

private theorem Readout.publish_births (readout : Readout storage first allocated rows)
    (fields : RegistryFrames readout) (before : S) (root source index : Usize) :
    readout.host.publish_from before root source index ⦃ out => readout.Births before out.2 ⦄ := by
  rw [readout.publishFrom before root source index]
  apply WP.spec_bind (RuntimeRegistry.retained_row_spec readout.rowPorts readout.subscription.rowsOf readout.rowPort
    (readout.subscription.tables before).deref source index)
  intro selected _
  cases selected with
  | none => exact (WP.spec_ok _).mpr (BirthDelta.stable rfl rfl)
  | some row =>
    apply WP.spec_mono (WP.spec_and (readout.publish before root row) (fields.publish before root row))
    rintro out ⟨⟨_, _, native, called⟩, keys⟩
    have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
      root row (storage.cell before root) (storage.debt before) (storage.storage before)
      (storage.probe before) (allocated before)
    rw [called, WP.spec_ok] at receipt
    cases native with
    | Err _ => exact BirthDelta.stable keys (by simpa only [storage.aligned] using receipt.2.2.1)
    | Ok done =>
      cases done
      exact append_nonactivation readout keys (by simpa only [storage.aligned] using receipt.2.2.1.2.1) (by nofun)

private theorem Readout.birth_frames (readout : Readout storage first allocated rows) (fields : RegistryFrames readout) :
    RuntimeRootCompletion.ControllerFrames readout.host readout.Births where
  extend before := by
    apply WP.spec_mono (WP.spec_and (readout.extend before) (fields.extend before))
    rintro out ⟨⟨stable, _⟩, keys⟩
    exact BirthDelta.stable keys stable.pending
  watch := readout.watch_births
  build before := by
    apply WP.spec_mono (WP.spec_and (readout.scheduleBuild before) (fields.build before))
    rintro out ⟨⟨_, _, _, _, _, called⟩, keys⟩
    exact admit_nonactivation readout keys called (by nofun)
  copy := readout.schedule_copy_births fields
  sealRoot := readout.seal_births fields

private theorem Readout.returned_births (readout : Readout storage first allocated rows)
    {Value : Type} {ret : RootPhase → Result Value} {native : Result (core.result.Result RootPhase Error × S)}
    {result : core.result.Result Value Error} {before after : S} {unchanged : S → S → Prop}
    (framed : native ⦃ out => readout.Births before out.2 ⦄)
    (returned : ReturnedAt readout.phase readout.invalid ret unchanged native result after)
    (queue : ∀ stepped, unchanged stepped after → pending after = pending stepped)
    (keys : ∀ next stepped value, native = .ok (.Ok next, stepped) → result = .Ok value →
      readout.subscription.keys after = readout.subscription.keys stepped) :
    readout.Births before after := by
  obtain ⟨outcome, stepped, called, installed⟩ := returned
  rw [called, WP.spec_ok] at framed
  cases outcome with
  | Err error => exact installed.2.symm ▸ framed
  | Ok next =>
    cases current : readout.phase stepped with
    | none =>
      rw [current] at installed
      exact installed.2.symm ▸ framed
    | some old =>
      rw [current] at installed
      obtain ⟨value, _, done, _, unchanged⟩ := installed
      exact BirthDelta.trans framed (BirthDelta.stable (keys next stepped value called done) (queue stepped unchanged))

/-- BuildCompletion carries the slot and Activate ID selected by its
native watch through its phase write and any error. -/
theorem Readout.build_births (readout : Readout storage first allocated rows) (fields : RegistryFrames readout)
    {before after : S} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before .BuildCompletion result after) :
    readout.Births before after := by
  have ran := readout.build _ _ _ dispatched
  cases current : readout.phase before with
  | none =>
    cases root : readout.root before <;> rw [current, root] at ran <;> exact ran.2.symm ▸ BirthDelta.stable rfl rfl
  | some phase =>
    cases root : readout.root before with
    | none =>
      rw [current, root] at ran
      exact ran.2.symm ▸ BirthDelta.stable rfl rfl
    | some target =>
      rw [current, root] at ran
      have native := RuntimeRootCompletion.build_root_controller_spec readout.host readout.view readout.laws
        (readout.birth_frames fields).forBuild (fun _ => BirthDelta.stable rfl rfl)
        (fun early late => BirthDelta.trans early late) before target phase readout.invalid
      exact readout.returned_births (WP.spec_mono native fun _ out => out.2) ran (fun _ stable => stable.1.pending)
        (fun next stepped value call done => fields.buildPhase before after target phase next stepped value
          (done ▸ dispatched) current root call)

/-- A CopyCompletion credit preserves table keys and only appends the
selected row's Publish or the native copy continuation. -/
theorem Readout.copy_births (readout : Readout storage first allocated rows) (fields : RegistryFrames readout)
    {before after : S} {root : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.CopyCompletion root) result after) :
    readout.Births before after := by
  rcases readout.copy _ _ _ _ dispatched with ⟨_, rfl⟩ | ⟨phase, rooted, selectedPhase, _, ran⟩
  · exact BirthDelta.stable rfl rfl
  · have native := RuntimeRootCompletion.copy_root_callbacks_spec readout.host readout.view readout.laws
      ⟨readout.publish_births fields, readout.schedule_copy_births fields⟩
      (fun _ => BirthDelta.stable rfl rfl) (fun early late => BirthDelta.trans early late)
      before root phase readout.invalid
    exact readout.returned_births (WP.spec_mono native fun _ out => out.2) ran (fun _ stable => stable.1.pending)
      (fun next stepped value call done => fields.copyPhase before after root phase next stepped value
        (done ▸ dispatched) selectedPhase rooted call)

/-- The root observer retains the exact table and Activate admission
made by its watch through the final phase setter. -/
theorem Readout.observe_births (readout : Readout storage first allocated rows) (fields : RegistryFrames readout)
    {before after : S} {target : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before target result after) :
    readout.Births before after := by
  have ran := readout.observe _ _ _ _ observed
  by_cases root : readout.root before = some target
  · rw [ite_eq_left root] at ran
    cases current : readout.phase before with
    | none =>
      rw [current] at ran
      exact ran.2.symm ▸ BirthDelta.stable rfl rfl
    | some phase =>
      rw [current] at ran
      have native := RuntimeRootCompletion.observe_root_controller_spec readout.host readout.view readout.laws
        (readout.birth_frames fields) (fun _ => BirthDelta.stable rfl rfl) before target phase
      exact readout.returned_births (WP.spec_mono native fun _ out => out.2) ran (fun _ stable => stable.1.pending)
        (fun next stepped owns call done => fields.observePhase before after target phase next stepped owns
          (done ▸ observed) current root call)
  · rw [ite_eq_right root] at ran
    exact ran.2.symm ▸ BirthDelta.stable rfl rfl

end RwLogVerified.RuntimeRootDispatch
