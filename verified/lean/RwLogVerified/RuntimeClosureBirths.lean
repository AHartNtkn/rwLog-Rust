import RwLogVerified.RuntimeComponentPrefix

/-! Read the closure observer's producer births through the Rust dispatch.
All other writes preserve the ordered demand vector and do not append Activate. -/

namespace RwLogVerified.RuntimeClosureBirths

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (PumpReadout)
open RuntimeConsume (StorageAt)
open RuntimeProducer (ServiceView)
open RuntimeSubscription (BirthDelta)
open RuntimeSnapshot (TableRead registryTables)

local notation "Ticket" => queue.Ticketed

open RuntimeConsume (QuietQueue)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
local notation "Work" => RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key

variable {pump : queue.Pump S (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key))} {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}

variable (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)

local notation "Root" => readout.rootDispatch
local notation "Tables" => registryTables Root
local notation "Component" => readout.component

/-- The actual native registry's ordered demand vector. -/
def keys (state : S) : List rwlog_graph.activation.Demand :=
  ((Root).subscription.tables state).val.map (Root).subscription.demandOf

local notation "Keys" => keys readout

private theorem keys_of_tables {before after : S} (same : Tables after = Tables before) : Keys after = Keys before := by
  simpa only [keys, registryTables, List.map_map, Function.comp_def] using
    congrArg (List.map TableRead.demand) same

/-- A physical continuation preserves all native demand addresses and
introduces no Activate task. It may append other typed work. -/
structure Quiet (before after : S) : Prop where
  registry : Keys after = Keys before
  agenda : QuietQueue (pending before) (pending after)

private theorem Quiet.same (state : S) : Quiet readout state state := ⟨rfl, .same rfl⟩

private theorem Quiet.trans {before between after : S}
    (early : Quiet readout before between) (late : Quiet readout between after) : Quiet readout before after :=
  ⟨late.registry.trans early.registry, early.agenda.trans late.agenda⟩

/-- The precise `check_table` observer invocation is the only place in
this trace where a native producer registration may occur. -/
inductive ThroughObserver (before after : S) : Prop where
  | quiet : Quiet readout before after → ThroughObserver before after
  | observe {input output : S} {table : Usize} {reply : core.result.Result Bool Error} :
      Quiet readout before input → service.closure.observeRoot input table reply output →
      Quiet readout output after → ThroughObserver before after

private theorem ThroughObserver.prepend {before between after : S}
    (earlier : Quiet readout before between) (trace : ThroughObserver readout between after) :
    ThroughObserver readout before after := by
  cases trace with
  | quiet quiet => exact .quiet (earlier.trans readout quiet)
  | observe prior actual late => exact .observe (earlier.trans readout prior) actual late

private theorem ThroughObserver.append {before between after : S}
    (trace : ThroughObserver readout before between) (later : Quiet readout between after) :
    ThroughObserver readout before after := by
  cases trace with
  | quiet quiet => exact .quiet (quiet.trans readout later)
  | observe prior actual late => exact .observe prior actual (late.trans readout later)

/-- Translate the exact callback trace into the shared slot/ticket bijection.
The observer proof concerns its own native input and output snapshots. -/
theorem ThroughObserver.delta {before after : S}
    (trace : ThroughObserver readout before after)
    (observer : ∀ input table reply output, service.closure.observeRoot input table reply output →
      BirthDelta (Keys input) (Keys output) (pending input) (pending output)) :
    BirthDelta (Keys before) (Keys after) (pending before) (pending after) := by
  have quietDelta {old new : S} (quiet : Quiet readout old new) :
      BirthDelta (Keys old) (Keys new) (pending old) (pending new) :=
    .of_quiet quiet.registry quiet.agenda
  cases trace with
  | quiet quiet => exact quietDelta quiet
  | observe prior actual tail => exact ((quietDelta prior).trans (observer _ _ _ _ actual)).trans (quietDelta tail)

/-- Key-vector projections of the native local callbacks. Queue effects are
derived separately from their actual resume, component, and seal kernels. -/
structure CheckWrites : Prop where
  resume : ∀ before table instruction reply after, service.closure.resume before table instruction reply after →
    Keys after = Keys before
  request : ∀ before table reply after, service.closure.component before table reply after → Keys after = Keys before
  sealTable : ∀ before table reply after, service.closure.sealTable before table reply after → Keys after = Keys before

include readout in
private theorem seal_queue {before after : S} {table : Usize} {result : core.result.Result Unit Error}
    (sealed : service.closure.sealTable before table result after) : QuietQueue (pending before) (pending after) := by
  let storage := readout.consume.storage
  have nativeSeal := (Root).sealRoot before table
  rw [readout.closureSeal _ _ _ _ sealed, WP.spec_ok] at nativeSeal
  obtain ⟨_, _, _, _, item, final, native, _, _, called⟩ := nativeSeal
  let build := producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork Job (publication.RowPublication Row)
    (reduction.ReductionJob ReductionState) Key
  let readers := ((Root).subscription.readersOf item).len
  let owed := ((Root).subscription.cellOf item).outstanding
  let closed := (Root).subscription.closedOf item
  have receipt := RuntimeRelay.seal_active_spec build storage.fifo storage.entries storage.fifoLaw
    producer.Work.CloseReaders readers table owed closed (storage.storage before) (allocated before)
    ((WP.spec_ok _).mpr rfl)
  dsimp only [build, readers, owed, closed] at receipt
  rw [called, WP.spec_ok] at receipt
  change RuntimeRelay.SealAt producer.Work.CloseReaders table readers owed closed
    (storage.entries (storage.storage before)) (storage.entries (storage.storage after))
    (allocated before) (allocated after) native ((Root).subscription.closedOf final) at receipt
  rw [storage.aligned before, storage.aligned after] at receipt
  cases native with
  | Err error => exact .same receipt.failed_unchanged.1
  | Ok done =>
    cases done
    have idle := receipt.idle
    simp only [RuntimeRelay.SealAt, idle, ne_self_iff_false, ite_false] at receipt
    split at receipt
    · exact .same receipt.2.2.1
    · exact .one receipt.2.1 (by intro _ impossible; cases impossible)

private theorem CheckWrites.closed_quiet (writes : CheckWrites readout)
    {before after : S} {table : Usize} {result : core.result.Result Unit Error}
    (sealed : service.closure.sealTable before table result after) : Quiet readout before after :=
  ⟨writes.sealTable _ _ _ _ sealed, seal_queue readout sealed⟩

/-- The local check may resume an existing producer, request a visit, or
seal it, but only the actual observer can allocate a new demand. -/
theorem checked (writes : CheckWrites readout)
    {before after : S} {table : Usize} {reply : core.result.Result Unit Error}
    (tested : service.checked before table reply after) : ThroughObserver readout before after := by
  cases tested with
  | sealedFailed _ | alreadySealed _ => exact .quiet (.same readout before)
  | rootFailed _ observed | rootOwns _ observed => exact .observe (.same readout before) observed (.same readout after)
  | localCheck _ observed decision =>
    refine .observe (.same readout before) observed ?_
    cases decision with
    | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ => exact .same readout _
    | resume _ _ _ resumed =>
      refine ⟨writes.resume _ _ _ _ _ resumed, ?_⟩
      have issued := (readout.resume.resume_with_ticket resumed).2
      cases reply with
      | Err _ => exact .same issued.1
      | Ok _ => exact .one issued.1 (by intro _ impossible; cases impossible)
    | component _ _ _ _ requested =>
      refine ⟨writes.request _ _ _ _ requested, ?_⟩
      rcases (readout.componentRequest.component_with_tickets requested).2 with quiet | issued
      · exact .same quiet
      · exact .one issued (by intro _ impossible; cases impossible)
    | sealedReady _ _ _ sealed => exact writes.closed_quiet readout sealed

/-- The projected registry keys stay unchanged through the cursor and row
submission callbacks. The only potential registration is the nested check. -/
structure ReaderWrites : Prop where
  reader : ∀ before source cursors, Keys (readout.consume.read.install before source cursors) = Keys before
  debt : ∀ before remaining, Keys (readout.consume.read.recordDebt before remaining) = Keys before
  forward : ∀ before target row, readout.consume.hooks.forward before target row ⦃ out => Keys out.2 = Keys before ⦄
  transport : ∀ before target left right row, readout.consume.hooks.transport before target left right row ⦃ out =>
    Keys out.2 = Keys before ⦄
  hide : ∀ before target count row, readout.consume.hooks.hide before target count row ⦃ out => Keys out.2 = Keys before ⦄
  join : ∀ before target source index left row, readout.consume.hooks.join before target source index left row ⦃ out =>
    Keys out.2 = Keys before ⦄
  resume : ∀ before source reader, readout.consume.hooks.resume_reader before source reader ⦃ out => Keys out.2 = Keys before ⦄
  resumeNotice : ∀ before source next limit, wellFormed before →
    readout.closeReaders.native.resume_close_readers before source next limit ⦃ out => Keys out.2 = Keys before ⦄

private theorem join_queue (before : S) (target source index : Usize) (left : Bool) (row : Row) :
    readout.consume.hooks.join before target source index left row ⦃ out => QuietQueue (pending before) (pending out.2) ⦄ := by
  let frame := fun before after => QuietQueue (pending before) (pending after)
  refine readout.consume.join_with_frame_spec frame (fun _ => .same rfl) (fun _ _ _ early late => early.trans late)
    ⟨?_, ?_, ?_⟩ before target source index left row
  · intro state arrival key
    apply WP.spec_mono (readout.consume.joinAgenda.index state arrival key)
    rintro ⟨_, _⟩ ⟨⟨_, _, queue, _⟩, _⟩
    exact .same queue
  · intro state owner update due
    apply WP.spec_mono (readout.consume.joinAgenda.record state owner update due)
    rintro _ ⟨⟨_, _, queue, _⟩, _⟩
    exact .same queue
  · intro state work
    apply WP.spec_mono (readout.consume.joinAgenda.enqueue state work)
    rintro ⟨_, after⟩ ⟨effect, _⟩
    rcases effect with ⟨_, rfl⟩ | ⟨_, _, _, _, result, _, admitted, _⟩
    · exact .same rfl
    cases result with
    | Err error => cases error <;> exact .same admitted.1
    | Ok done => cases done; exact .one admitted.2.1 (by intro _ impossible; cases impossible)

set_option maxHeartbeats 700000 in
/-- The Rust consume's cursor updates, payload routes and continuations
preserve the producer registry. The late check uses its actual observer. -/
theorem consume (check : CheckWrites readout) (writes : ReaderWrites readout)
    {before after : S} {source reader : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Consume source reader) result after) : ThroughObserver readout before after := by
  obtain ⟨_, called⟩ := readout.consume.dispatched before source reader result after dispatched
  have traced := RuntimeRelay.consume_relay_with_payload_check_frame_spec readout.consume.native readout.consume.hooks
    readout.consume.read readout.consume.view readout.consume.readerLaws readout.consume.routeLaws
    (Quiet readout) (ThroughObserver readout) (Quiet.same readout) (fun _ _ quiet => .quiet quiet)
    (fun _ _ _ early late => ThroughObserver.prepend readout early late)
    ⟨fun state source _ _ cursors _ => ⟨writes.reader state source cursors, .same (readout.consume.install _ _ _).pending⟩,
     fun state remaining => ⟨writes.debt state remaining, .same (readout.consume.record _ _).pending⟩⟩
    before source reader (fun _ _ _ _ => by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro target _
        apply WP.spec_mono (WP.spec_and (writes.forward _ target _) (readout.consume.forward _ target _))
        rintro ⟨_, _⟩ ⟨stable, _, _, admitted⟩
        exact ⟨stable, StorageAt.publication_quiet readout.consume.storage admitted⟩
      · intro target left right _
        apply WP.spec_mono (WP.spec_and (writes.transport _ target left right _) (readout.consume.transport _ target left right _))
        rintro ⟨_, _⟩ ⟨stable, _, _, admitted⟩
        exact ⟨stable, StorageAt.kernel_quiet readout.consume.storage admitted⟩
      · intro target count _
        apply WP.spec_mono (WP.spec_and (writes.hide _ target count _) (readout.consume.hide _ target count _))
        rintro ⟨_, _⟩ ⟨stable, _, _, admitted⟩
        exact ⟨stable, StorageAt.kernel_quiet readout.consume.storage admitted⟩
      · intro target source index left
        apply WP.spec_mono (WP.spec_and (writes.join _ target source index left _) (join_queue readout _ target source index left _))
        exact fun _ ⟨stable, admitted⟩ => ⟨stable, admitted⟩
      · intro start source reader
        apply WP.spec_mono (WP.spec_and (writes.resume start source reader) (readout.consume.resume start source reader))
        rintro ⟨_, _⟩ ⟨stable, _, _, _, _, admitted⟩
        exact ⟨stable, StorageAt.admit_quiet readout.consume.storage admitted (by intro _ impossible; cases impossible)⟩
      · intro start target
        apply WP.spec_mono (readout.consume.check start target)
        rintro ⟨_, _⟩ actual
        exact checked readout check actual)
  rw [called, WP.spec_ok] at traced
  exact traced.1

/-- The emitted close-reader notice can only schedule another notice.
A producer birth must be from the actual check of the selected reader. -/
theorem close_readers (check : CheckWrites readout) (writes : ReaderWrites readout)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (ready : wellFormed before) (dispatched : service.dispatched before (.CloseReaders source next limit) result after) :
    ThroughObserver readout before after := by
  obtain ⟨_, called⟩ := readout.closeReaders.dispatched before source next limit result after dispatched
  have traced := readout.closeReaders.service_check_frame_spec readout.handler.check
    (Quiet readout) (ThroughObserver readout) (Quiet.same readout) (fun _ _ quiet => .quiet quiet)
    (fun _ _ _ early late => ThroughObserver.append readout early late) (fun _ _ _ _ => checked readout check)
    (fun state source next limit valid => by
      apply WP.spec_mono (WP.spec_and (writes.resumeNotice state source next limit valid) (readout.closeReaders.resume state source next limit valid))
      rintro ⟨_, _⟩ ⟨stable, _, _, _, _, admitted⟩
      exact ⟨stable, StorageAt.admit_quiet readout.consume.storage admitted (by intro _ impossible; cases impossible)⟩) before source next limit ready
  rw [called, WP.spec_ok] at traced
  exact traced

set_option maxHeartbeats 700000 in
/-- A component ticket preserves demand addresses through stamps, waiting
list changes and direct sealing. Only an actual Retry invokes a check. -/
theorem component (check : CheckWrites readout) (writes : RuntimeComponentPrefix.RegistryWrites readout)
    {before after : S} {result : core.result.Result Effect Error}
    (ready : wellFormed before) (dispatched : service.dispatched before .Closure result after) :
    ThroughObserver readout before after := by
  obtain ⟨_, called⟩ := readout.component.dispatched before result after dispatched
  let fields := fun state => (Tables state, pending state)
  have frames : RuntimeComponentDispatch.ExactSplitFrames readout.component (Quiet readout) (ThroughObserver readout) :=
    { Snapshot := List TableRead × List (Ticket Work)
      snapshot := fields
      stamp := fun state node token => WP.spec_mono (WP.spec_and (writes.stamp state node token)
        (readout.component.stampFrame state node token)) (fun _ ⟨table, known⟩ =>
          Prod.ext table (congrArg Prod.fst (congrArg Prod.snd (congrArg Prod.snd known))))
      stamped := fun _ _ _ same => ⟨keys_of_tables readout (congrArg Prod.fst same), .same (congrArg Prod.snd same)⟩
      retain := fun _ _ _ kept => ⟨keys_of_tables readout (writes.retain _ _ _ kept), .same (readout.component.retain _ _ _ kept).pending⟩
      release := fun _ _ _ freed => ⟨keys_of_tables readout (writes.release _ _ _ freed), .same (readout.component.release _ _ _ freed).pending⟩
      takeActive := fun state valid => WP.spec_mono (WP.spec_and (writes.takeActive state valid)
        (readout.component.takeActive state valid)) (fun _ ⟨table, _, stable⟩ => ⟨keys_of_tables readout table, .same stable.pending⟩)
      takeWaiting := fun state valid => WP.spec_mono (WP.spec_and (writes.takeWaiting state valid)
        (readout.component.takeWaiting state valid)) (fun _ ⟨table, _, stable⟩ => ⟨keys_of_tables readout table, .same stable.pending⟩)
      clear := fun state valid => WP.spec_mono (WP.spec_and (writes.clear state valid)
        (readout.component.clear state valid)) (fun _ ⟨table, stable⟩ => ⟨keys_of_tables readout table, .same stable.pending⟩)
      schedule := fun state valid => WP.spec_mono (WP.spec_and (writes.schedule state valid)
        (readout.component.schedule state valid)) (fun _ ⟨table, _, _, _, _, admitted⟩ =>
          ⟨keys_of_tables readout table, StorageAt.admit_quiet readout.consume.storage admitted (by intro _ impossible; cases impossible)⟩)
      retry := fun _ _ _ _ _ _ _ _ _ _ tested => checked readout check tested
      sealComponent := fun _ _ _ _ _ _ _ _ _ _ sealed => .quiet (check.closed_quiet readout sealed) }
  have traced := (Component).service_exact_split_frame_spec readout.handler.check
    (frame := Quiet readout) (callback := ThroughObserver readout)
    (fun _ _ _ early late => Quiet.trans readout early late)
    (fun _ _ _ early late => ThroughObserver.prepend readout early late)
    (fun _ _ _ early late => ThroughObserver.append readout early late) frames before ready
  rw [called, WP.spec_ok] at traced
  exact traced.elim ThroughObserver.quiet id

/-- Retirement writes only accounting. The check which follows it may
register through its own observer. -/
theorem retired_check (check : CheckWrites readout)
    {before retired after : S} {owner remaining : Usize} {result : core.result.Result Unit Error}
    (installed : service.installed before owner remaining retired)
    (registry : Keys retired = Keys before) (tested : service.checked retired owner result after) :
    ThroughObserver readout before after :=
  (checked readout check tested).prepend readout ⟨registry, .same (readout.retireFrame _ _ _ _ installed).1⟩

/-- Explicit CloseCheck work invokes the same observer path as retirement. -/
theorem check_close (check : CheckWrites readout)
    {before after : S} {table : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.CheckClose table) result after) : ThroughObserver readout before after := by
  obtain ⟨_, called, _⟩ := (readout.handler.notice _ _ _ _).mp dispatched
  exact checked readout check called

end RwLogVerified.RuntimeClosureBirths
