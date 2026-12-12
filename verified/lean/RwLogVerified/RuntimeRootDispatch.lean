import RwLogVerified.RuntimeSubscription
import RwLogVerified.RuntimeRootCompletion
import RwlogGraph.Types

/-! Dispatch of the native completion controller through the same queue,
producer cells, retained rows, and closure operations as ordinary work. -/

namespace RwLogVerified.RuntimeRootDispatch

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeConsume (Work StorageAt StableFields Frame OwnedFields)
open RuntimeRootCompletion (Effects Realizes Frames)
open completion (RootCompletion RootPhase)

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : RuntimeProducer.ServiceView S (Work Job Row Reduce Key) Effect Error}
variable {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))}
variable {storage : StorageAt service pending} {first allocated : S → U64} {rows : S → List Row}

private abbrev deliveryWork (Job Row Reduce Key : Type) :=
  producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork Job (publication.RowPublication Row) Reduce Key

/-- The Engine writes the returned phase only after a successful native
controller result. Its phase setter can reject an absent controller. -/
def ReturnedAt {Value : Type} (phase : S → Option RootPhase) (invalid : Error)
    (ret : RootPhase → Result Value) (unchanged : S → S → Prop)
    (native : Result (core.result.Result RootPhase Error × S))
    (result : core.result.Result Value Error) (after : S) : Prop :=
  ∃ outcome stepped, native = .ok (outcome, stepped) ∧
    match outcome with
    | .Err error => result = .Err error ∧ after = stepped
    | .Ok next => match phase stepped with
      | none => result = .Err invalid ∧ after = stepped
      | some _ =>
        ∃ value, ret next = .ok value ∧ result = .Ok value ∧ phase after = some next ∧ unchanged stepped after

/-- Physical readouts of the controller and its Engine callbacks. Graph
extension and phase assignment preserve the agenda. A retained-row read
uses the same table slots that back the query's ordinary row delivery. -/
structure Readout (storage : StorageAt service pending) (first allocated : S → U64) (rows : S → List Row) where
  host : RootCompletion S Error
  view : Effects S
  laws : Realizes host view
  invalid : Error
  checked : Effect
  root : S → Option Usize
  phase : S → Option RootPhase
  build : ∀ before result after, service.dispatched before .BuildCompletion result after →
    match phase before, root before with
    | some current, some root => ReturnedAt phase invalid (fun _ => .ok checked)
        (StableFields service pending first allocated rows)
        (completion.build_root host before root current invalid) result after
    | _, _ => result = .Err invalid ∧ after = before
  copy : ∀ before root result after, service.dispatched before (.CopyCompletion root) result after →
    match phase before with
    | some current => ReturnedAt phase invalid (fun _ => .ok checked)
        (StableFields service pending first allocated rows)
        (completion.copy_root host before root current invalid) result after
    | none => result = .Err invalid ∧ after = before
  observe : ∀ before table result after, service.closure.observeRoot before table result after →
    if root before = some table then
      match phase before with
      | some current => ReturnedAt phase invalid RootPhase.owns_publication
          (StableFields service pending first allocated rows)
          (completion.observe_root host before table current) result after
      | none => result = .Ok false ∧ after = before
    else result = .Ok false ∧ after = before
  extend : ∀ before, host.extend_layer before ⦃ out =>
    StableFields service pending first allocated rows before out.2 ⦄
  subscription : RuntimeSubscription.Readout service pending first allocated rows storage rwlog_graph.activation.Demand
  invalidPlan : Error
  watchError : delivery.DeliveryError → Error
  watch : ∀ before root instruction, host.watch before root instruction ⦃ out =>
    (out.1 = .Err invalidPlan ∧ out.2 = before) ∨
    ∃ entry native, (subscription.tables before).val[root.val]? = some entry ∧
      RuntimeRegistry.At (subscription.mapping (subscription.ids before))
        ((subscription.tables before).val.map subscription.demandOf) ∧
      first out.2 = first before ∧ rows out.2 = rows before ∧
      subscription.ProbeAt before out.2 ⟨instruction, (subscription.demandOf entry).key⟩ root native ∧
      out.1 = (match native with | .Ok reader => .Ok reader.source | .Err error => .Err (watchError error)) ⦄
  scheduleBuild : ∀ before, host.schedule_build before ⦃ out =>
    first out.2 = first before ∧ rows out.2 = rows before ∧
    (∀ table, RuntimeConsume.rowWork service out.2 table = RuntimeConsume.rowWork service before table) ∧
    ∃ native, producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
        .BuildCompletion none =
      .ok (native, storage.storage out.2, storage.probe out.2, allocated out.2, none) ⦄
  scheduleCopy : ∀ before root, host.schedule_copy before root ⦃ out =>
    storage.ResumeAt first allocated rows before out.2 root (.CopyCompletion root) ⦄
  rowPorts : registry.TableRows subscription.Table Row
  rowPort : ∀ table, rowPorts.rows table ⦃ out => out.val = subscription.rowsOf table ⦄
  publishRow : S → Usize → Row → Result (core.result.Result Unit Error × S)
  publishFrom : ∀ before root source index, host.publish_from before root source index = do
    let selected ← registry.retained_row rowPorts (subscription.tables before).deref source index
    match selected with
    | none => .ok (.Err invalid, before)
    | some row => publishRow before root row
  publish : ∀ before root row, publishRow before root row ⦃ out =>
    OwnedFields service first rows before out.2 root ∧
    ∃ native, producer.start_publication storage.fifo root row (storage.cell before root)
        (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (native, storage.cell out.2 root, storage.debt out.2, storage.storage out.2, storage.probe out.2, allocated out.2) ⦄
  sealRoot : ∀ before root, host.«seal» before root ⦃ out =>
    first out.2 = first before ∧ rows out.2 = rows before ∧
    (∀ table, RuntimeConsume.rowWork service out.2 table = RuntimeConsume.rowWork service before table) ∧
    ∃ table sealed native,
      (subscription.tables before).val[root.val]? = some table ∧
      (subscription.tables out.2).val[root.val]? = some sealed ∧
      delivery.seal_active (deliveryWork Job Row Reduce Key) storage.fifo
        (subscription.closedOf table) (subscription.cellOf table).outstanding (subscription.readersOf table).len
        root (storage.storage before) (allocated before) =
      .ok (native, subscription.closedOf sealed, storage.storage out.2, allocated out.2) ⦄

private theorem frame_refl (state : S) : Frame service pending first allocated rows state state := ⟨.refl, rfl⟩

private theorem frame_trans {before mid after : S}
    (early : Frame service pending first allocated rows before mid)
    (late : Frame service pending first allocated rows mid after) :
    Frame service pending first allocated rows before after :=
  ⟨early.1.trans late.1, late.2.trans early.2⟩

private theorem Readout.publish_frame (readout : Readout storage first allocated rows)
    (before : S) (root source index : Usize) : readout.host.publish_from before root source index ⦃ out =>
      Frame service pending first allocated rows before out.2 ⦄ := by
  rw [readout.publishFrom]
  apply WP.spec_bind (RuntimeRegistry.retained_row_spec readout.rowPorts readout.subscription.rowsOf readout.rowPort
    (readout.subscription.tables before).deref source index)
  intro selected _
  cases selected with
  | none => exact (WP.spec_ok _).mpr (frame_refl before)
  | some row =>
    apply WP.spec_mono (readout.publish before root row)
    rintro out ⟨fields, _, called⟩
    exact storage.started_publication fields called

private theorem Readout.seal_frame (readout : Readout storage first allocated rows)
    (before : S) (root : Usize) :
    readout.host.«seal» before root ⦃ out => Frame service pending first allocated rows before out.2 ⦄ := by
  apply WP.spec_mono (readout.sealRoot before root)
  rintro ⟨outcome, after⟩ ⟨head, kept, charges, table, sealed, native, _, _, called⟩
  let readers := (readout.subscription.readersOf table).len
  let owed := (readout.subscription.cellOf table).outstanding
  let closed := readout.subscription.closedOf table
  have receipt := RuntimeRelay.seal_active_spec (deliveryWork Job Row Reduce Key) storage.fifo
    storage.entries storage.fifoLaw producer.Work.CloseReaders readers root owed closed
    (storage.storage before) (allocated before) ((WP.spec_ok _).mpr rfl)
  dsimp only [readers, owed, closed] at receipt
  rw [called, WP.spec_ok] at receipt
  change RuntimeRelay.SealAt producer.Work.CloseReaders root readers owed closed
    (storage.entries (storage.storage before)) (storage.entries (storage.storage after))
    (allocated before) (allocated after) native (readout.subscription.closedOf sealed) at receipt
  rw [storage.aligned, storage.aligned] at receipt
  refine ⟨Relation.ReflTransGen.single ?_, kept⟩
  cases native with
  | Err error =>
    obtain ⟨queue, allocated⟩ := receipt.failed_unchanged
    exact .stable head allocated queue charges
  | Ok done =>
    cases done
    exact .sealTable receipt head charges

private theorem Readout.watch_frame (readout : Readout storage first allocated rows)
    (before : S) (root instruction : Usize) :
    readout.host.watch before root instruction ⦃ out => Frame service pending first allocated rows before out.2 ⦄ := by
  apply WP.spec_mono (readout.watch before root instruction)
  rintro ⟨_, after⟩ (⟨_, beforeCall⟩ | ⟨_, _, _, directory, head, kept, called, _⟩)
  · exact beforeCall.symm ▸ frame_refl before
  · exact (readout.subscription.probe_steps directory head kept called).1

private theorem Readout.frames (readout : Readout storage first allocated rows) :
    Frames readout.host (Frame service pending first allocated rows) where
  extend before := WP.spec_mono (readout.extend before) fun _ fields => fields.frame
  watch := readout.watch_frame
  build before := by
    apply WP.spec_mono (readout.scheduleBuild before)
    rintro out ⟨head, kept, charges, _, called⟩
    exact storage.unowned rfl head kept charges called
  copy before root := WP.spec_mono (readout.scheduleCopy before root) fun _ resumed => storage.resumed rfl resumed
  publish := readout.publish_frame
  sealRoot := readout.seal_frame

private theorem returned_frame {Value : Type} {phase : S → Option RootPhase} {invalid : Error}
    {ret : RootPhase → Result Value} {native : Result (core.result.Result RootPhase Error × S)}
    {result : core.result.Result Value Error} {before after : S}
    (framed : native ⦃ out => Frame service pending first allocated rows before out.2 ⦄)
    (returned : ReturnedAt phase invalid ret (StableFields service pending first allocated rows) native result after) :
    Frame service pending first allocated rows before after := by
  obtain ⟨outcome, stepped, called, installed⟩ := returned
  rw [called, WP.spec_ok] at framed
  cases outcome with
  | Err error => exact installed.2.symm ▸ framed
  | Ok next =>
    cases h : phase stepped with
    | none =>
      rw [h] at installed
      exact installed.2.symm ▸ framed
    | some old =>
      rw [h] at installed
      obtain ⟨_, _, _, _, fields⟩ := installed
      exact frame_trans framed fields.frame

/-- Building a layer only changes graph state, schedules the next build,
or installs the keyed root watch. All agenda effects are preserved on error. -/
theorem Readout.build_steps (readout : Readout storage first allocated rows)
    {before after : S} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before .BuildCompletion result after) :
    Frame service pending first allocated rows before after := by
  have ran := readout.build _ _ _ dispatched
  cases current : readout.phase before with
  | none =>
    cases root : readout.root before <;> rw [current, root] at ran <;> exact ran.2.symm ▸ frame_refl before
  | some phase =>
    cases root : readout.root before with
    | none =>
      rw [current, root] at ran
      exact ran.2.symm ▸ frame_refl before
    | some target =>
      rw [current, root] at ran
      have spec := RuntimeRootCompletion.build_root_framed_spec readout.host readout.view readout.laws
        readout.frames frame_refl frame_trans before target phase readout.invalid
      exact returned_frame (WP.spec_mono spec fun _ out => out.2) ran

/-- Copy dispatch publishes the selected retained row and may enqueue the
next copy. A failed resume keeps the publication ticket already admitted. -/
theorem Readout.copy_steps (readout : Readout storage first allocated rows)
    {before after : S} {root : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.CopyCompletion root) result after) :
    Frame service pending first allocated rows before after := by
  have ran := readout.copy _ _ _ _ dispatched
  cases current : readout.phase before with
  | none =>
    rw [current] at ran
    exact ran.2.symm ▸ frame_refl before
  | some phase =>
    rw [current] at ran
    have spec := RuntimeRootCompletion.copy_root_framed_spec readout.host readout.view readout.laws
      readout.frames frame_refl frame_trans before root phase readout.invalid
    exact returned_frame (WP.spec_mono spec fun _ out => out.2) ran

/-- The root check returns the native observer's agenda effects, including
any work admitted during watched-frontier transitions. -/
theorem Readout.observe_steps (readout : Readout storage first allocated rows)
    {before after : S} {table : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before table result after) :
    Frame service pending first allocated rows before after := by
  have ran := readout.observe _ _ _ _ observed
  by_cases root : readout.root before = some table
  · rw [ite_eq_left root] at ran
    cases current : readout.phase before with
    | none =>
      rw [current] at ran
      exact ran.2.symm ▸ frame_refl before
    | some phase =>
      rw [current] at ran
      have spec := RuntimeRootCompletion.observe_root_framed_spec readout.host readout.view readout.laws
        readout.frames frame_refl before table phase
      exact returned_frame (WP.spec_mono spec fun _ out => out.2) ran
  · rw [ite_eq_right root] at ran
    exact ran.2.symm ▸ frame_refl before

end RwLogVerified.RuntimeRootDispatch
