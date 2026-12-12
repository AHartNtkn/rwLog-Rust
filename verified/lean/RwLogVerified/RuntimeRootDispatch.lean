import RwLogVerified.RuntimeSubscription
import RwLogVerified.RuntimeRootCompletion
import RwLogVerified.GraphCompletionLayers

/-! Dispatch of the native completion controller through the same queue,
producer cells, retained rows, and closure operations as ordinary work. -/

namespace RwLogVerified.RuntimeRootDispatch

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeConsume (Work StorageAt StableFields Frame OwnedFields PublishDelta)
open RuntimeRootCompletion (Effects Realizes ControllerFrames)
open RuntimeConsume (NoKernel NoReduction IsKernelTicket IsReductionTicket)
open RuntimeSubscription (NoKernelOrReduction)
open completion (RootCompletion RootPhase)
open Aeneas.Std.alloc.vec (Vec)

private abbrev Tape := Vec rwlog_graph.plan.Instruction

structure LayerInput where
  cursor : rwlog_graph.open_calls.CompletionLayers
  ports : Slice (Option rwlog_graph.cut_scope.Ports)
  instruction : Usize

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : RuntimeProducer.ServiceView S (Work Job Row Reduce Key) Effect Error}
variable {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))}
variable {storage : StorageAt service pending} {first allocated : S → U64} {rows : S → List Row}

theorem append_no_kernels {before after : List (queue.Ticketed (Work Job Row Reduce Key))}
    {ticket : U64} {task : Work Job Row Reduce Key}
    (appended : after = before ++ [⟨ticket, task⟩])
    (other : ∀ target jobId job enforce, task ≠ .Kernel target jobId job enforce) :
    NoKernel before after := by
  apply RuntimeQueue.NewTickets.append appended
  rintro ⟨target, jobId, job, enforce, equal⟩
  exact other target jobId job enforce equal

theorem admit_no_kernels (storage : StorageAt service pending)
    {before after : S} {task : Work Job Row Reduce Key} {owner nextOwner : Option producer.Producer}
    {result : core.result.Result Unit producer.ProducerError}
    (called : producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
      task owner = .ok (result, storage.storage after, storage.probe after, allocated after, nextOwner))
    (other : ∀ target jobId job enforce, task ≠ .Kernel target jobId job enforce) :
    NoKernel (pending before) (pending after) := by
  refine (storage.admit_tickets called).mono ?_
  rintro _ rfl ⟨target, jobId, job, enforce, equal⟩
  exact other target jobId job enforce equal

private theorem excludes_jobs {ticket : queue.Ticketed (Work Job Row Reduce Key)}
    (notKernel : ∀ target id job enforce, ticket.work ≠ .Kernel target id job enforce)
    (notReduction : ∀ target job, ticket.work ≠ .Reduce target job) :
    ¬ (IsKernelTicket ticket ∨ IsReductionTicket ticket) := by
  rintro (⟨target, id, job, enforce, kernel⟩ | ⟨target, job, reduction⟩)
  · exact notKernel target id job enforce kernel
  · exact notReduction target job reduction

theorem append_no_kernel_or_reduction {before after : List (queue.Ticketed (Work Job Row Reduce Key))}
    {ticket : U64} {task : Work Job Row Reduce Key}
    (appended : after = before ++ [⟨ticket, task⟩])
    (notKernel : ∀ target id job enforce, task ≠ .Kernel target id job enforce)
    (notReduction : ∀ target job, task ≠ .Reduce target job) :
    NoKernelOrReduction before after :=
  .append appended (excludes_jobs notKernel notReduction)

theorem admit_no_kernel_or_reduction (storage : StorageAt service pending)
    {before after : S} {task : Work Job Row Reduce Key} {owner nextOwner : Option producer.Producer}
    {result : core.result.Result Unit producer.ProducerError}
    (called : producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
      task owner = .ok (result, storage.storage after, storage.probe after, allocated after, nextOwner))
    (notKernel : ∀ target id job enforce, task ≠ .Kernel target id job enforce)
    (notReduction : ∀ target job, task ≠ .Reduce target job) :
    NoKernelOrReduction (pending before) (pending after) := by
  refine (storage.admit_tickets called).mono ?_
  rintro _ rfl
  exact excludes_jobs notKernel notReduction

private theorem resumed_no_kernel_or_reduction {before after : S} {target : Usize} {task : Work Job Row Reduce Key}
    (resumed : storage.ResumeAt first allocated rows before after target task)
    (notKernel : ∀ target id job enforce, task ≠ .Kernel target id job enforce)
    (notReduction : ∀ target job, task ≠ .Reduce target job) :
    NoKernelOrReduction (pending before) (pending after) :=
  resumed.newTickets (excludes_jobs notKernel notReduction)

private theorem started_publication_no_kernel_or_reduction (storage : StorageAt service pending)
    {before after : S} {target : Usize} {row : Row}
    {result : core.result.Result Unit producer.ProducerError}
    (called : producer.start_publication storage.fifo target row (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    NoKernelOrReduction (pending before) (pending after) := by
  have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
    target row (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [called, WP.spec_ok] at receipt
  cases result with
  | Err _ => exact .stable (by simpa only [storage.aligned] using receipt.2.2.1)
  | Ok done =>
    cases done
    exact append_no_kernel_or_reduction (by simpa only [storage.aligned] using receipt.2.2.1.2.1) (by nofun) (by nofun)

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

theorem ReturnedAt.weaken {Value : Type} {phase : S → Option RootPhase} {invalid : Error}
    {ret : RootPhase → Result Value} {strong weak : S → S → Prop}
    {native : Result (core.result.Result RootPhase Error × S)} {result : core.result.Result Value Error} {after : S}
    (returned : ReturnedAt phase invalid ret strong native result after)
    (keeps : ∀ stepped final, strong stepped final → weak stepped final) :
    ReturnedAt phase invalid ret weak native result after := by
  obtain ⟨outcome, stepped, called, written⟩ := returned
  refine ⟨outcome, stepped, called, ?_⟩
  cases outcome with
  | Err _ => exact written
  | Ok _ =>
    cases old : phase stepped with
    | none => simpa only [old] using written
    | some _ =>
      rw [old] at written
      obtain ⟨value, read, resultAt, installed, framed⟩ := written
      exact ⟨value, read, resultAt, installed, keeps stepped after framed⟩

/-- A checked copy uses the query root's key and the retained
instruction stored by the native completion cursor. -/
def RetainedCopyAt {Table : Type} (layers : Option LayerInput) (tables : List Table)
    (demandOf : Table → rwlog_graph.activation.Demand) (root source : Usize) : Prop :=
  ∃ layer rootEntry sourceEntry, layers = some layer ∧
    tables[root.val]? = some rootEntry ∧ tables[source.val]? = some sourceEntry ∧
    rwlog_graph.open_calls.CompletionLayers.accepts_copy layer.cursor (demandOf rootEntry) (demandOf sourceEntry) =
      .ok true

/-- Physical readouts of the controller and its Engine callbacks. Graph
extension and phase assignment preserve the agenda. A retained-row read
uses the same table slots that back the query's ordinary row delivery. -/
structure Readout (storage : StorageAt service pending) (first allocated : S → U64) (rows : S → List Row) where
  host : RootCompletion S Error
  view : Effects S
  laws : Realizes host view
  invalid : Error
  capacity : Error
  checked : Effect
  root : S → Option Usize
  phase : S → Option RootPhase
  tape : S → Tape
  layerInput : S → Option LayerInput
  subscription : RuntimeSubscription.Readout service pending first allocated rows storage rwlog_graph.activation.Demand
  build : ∀ before result after, service.dispatched before .BuildCompletion result after →
    match phase before, root before with
    | some current, some root => ReturnedAt phase invalid (fun _ => .ok checked)
        (fun stepped after => StableFields service pending first allocated rows stepped after ∧ tape after = tape stepped ∧ layerInput after = layerInput stepped)
        (completion.build_root host before root current invalid) result after
    | _, _ => result = .Err invalid ∧ after = before
  copy : ∀ before target result after, service.dispatched before (.CopyCompletion target) result after →
    (result = .Err invalid ∧ after = before) ∨
    ∃ current, root before = some target ∧ phase before = some current ∧
      (match current with
      | .Copy source _ _ => RetainedCopyAt (layerInput before) (subscription.tables before).val
          subscription.demandOf target source
      | _ => True) ∧
      ReturnedAt phase invalid (fun _ => .ok checked)
        (fun stepped after => StableFields service pending first allocated rows stepped after ∧ tape after = tape stepped)
        (completion.copy_root host before target current invalid) result after
  observe : ∀ before table result after, service.closure.observeRoot before table result after →
    if root before = some table then
      match phase before with
      | some current => ReturnedAt phase invalid RootPhase.owns_publication
          (fun stepped after => StableFields service pending first allocated rows stepped after ∧ tape after = tape stepped)
          (completion.observe_root host before table current) result after
      | none => result = .Ok false ∧ after = before
    else result = .Ok false ∧ after = before
  extend : ∀ before, host.extend_layer before ⦃ out =>
    StableFields service pending first allocated rows before out.2 ∧
    match layerInput before with
    | none => out.1 = .Err invalid ∧ tape out.2 = tape before ∧ layerInput out.2 = none
    | some selected => ∃ result next,
      rwlog_native_graph.open_calls.CompletionLayers.step selected.cursor (tape before) selected.ports selected.instruction =
        .ok (result, next, tape out.2) ∧
      layerInput out.2 = some { selected with cursor := next } ∧
      out.1 = match result with
        | none => .Err capacity
        | some step => match step.progress with
          | .Working => .Ok none
          | .Ready probe => .Ok (some (probe.with_call, probe.without_calls)) ⦄
  invalidPlan : Error
  watchError : delivery.DeliveryError → Error
  watch : ∀ before root instruction, host.watch before root instruction ⦃ out =>
    tape out.2 = tape before ∧
    ((out.1 = .Err invalidPlan ∧ out.2 = before) ∨
    ∃ entry native, (subscription.tables before).val[root.val]? = some entry ∧
      RuntimeRegistry.At (subscription.mapping (subscription.ids before))
        ((subscription.tables before).val.map subscription.demandOf) ∧
      first out.2 = first before ∧ rows out.2 = rows before ∧
      subscription.ProbeAt before out.2 ⟨instruction, (subscription.demandOf entry).key⟩ root native ∧
      out.1 = (match native with | .Ok reader => .Ok reader.source | .Err error => .Err (watchError error))) ⦄
  scheduleBuild : ∀ before, host.schedule_build before ⦃ out =>
    tape out.2 = tape before ∧ first out.2 = first before ∧ rows out.2 = rows before ∧
    (∀ table, RuntimeConsume.rowWork service out.2 table = RuntimeConsume.rowWork service before table) ∧
    ∃ native, producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
        .BuildCompletion none =
      .ok (native, storage.storage out.2, storage.probe out.2, allocated out.2, none) ⦄
  scheduleCopy : ∀ before root, host.schedule_copy before root ⦃ out =>
    tape out.2 = tape before ∧ storage.ResumeAt first allocated rows before out.2 root (.CopyCompletion root) ⦄
  rowPorts : registry.TableRows subscription.Table Row
  rowPort : ∀ table, rowPorts.rows table ⦃ out => out.val = subscription.rowsOf table ⦄
  publishRow : S → Usize → Row → Result (core.result.Result Unit Error × S)
  publishFrom : ∀ before root source index, host.publish_from before root source index = do
    let selected ← registry.retained_row rowPorts (subscription.tables before).deref source index
    match selected with
    | none => .ok (.Err invalid, before)
    | some row => publishRow before root row
  publish : ∀ before root row, publishRow before root row ⦃ out =>
    tape out.2 = tape before ∧ OwnedFields service first rows before out.2 root ∧
    ∃ native, producer.start_publication storage.fifo root row (storage.cell before root)
        (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (native, storage.cell out.2 root, storage.debt out.2, storage.storage out.2, storage.probe out.2, allocated out.2) ⦄
  sealRoot : ∀ before root, host.«seal» before root ⦃ out =>
    tape out.2 = tape before ∧ first out.2 = first before ∧ rows out.2 = rows before ∧
    (∀ table, RuntimeConsume.rowWork service out.2 table = RuntimeConsume.rowWork service before table) ∧
    ∃ table sealed native,
      (subscription.tables before).val[root.val]? = some table ∧
      (subscription.tables out.2).val[root.val]? = some sealed ∧
      delivery.seal_active (deliveryWork Job Row Reduce Key) storage.fifo
        (subscription.closedOf table) (subscription.cellOf table).outstanding (subscription.readersOf table).len
        root (storage.storage before) (allocated before) =
      .ok (native, subscription.closedOf sealed, storage.storage out.2, allocated out.2) ⦄

private abbrev AgendaAndTape (tape : S → Tape) (before after : S) : Prop :=
  Frame service pending first allocated rows before after ∧ (tape before).val <+: (tape after).val

private theorem tape_of_eq {tape : S → Tape} {before after : S}
    (same : tape after = tape before) : (tape before).val <+: (tape after).val := by
  rw [same]

private theorem frame_refl (tape : S → Tape) (state : S) : AgendaAndTape (service := service)
    (pending := pending) (first := first) (allocated := allocated) (rows := rows) tape state state :=
  ⟨⟨.refl, rfl⟩, List.prefix_rfl⟩

private theorem frame_trans {tape : S → Tape} {before mid after : S}
    (early : AgendaAndTape (service := service) (pending := pending) (first := first) (allocated := allocated) (rows := rows) tape before mid)
    (late : AgendaAndTape (service := service) (pending := pending) (first := first) (allocated := allocated) (rows := rows) tape mid after) :
    AgendaAndTape (service := service) (pending := pending) (first := first) (allocated := allocated) (rows := rows) tape before after :=
  ⟨⟨early.1.1.trans late.1.1, late.1.2.trans early.1.2⟩, early.2.trans late.2⟩

private abbrev Readout.TapeFrame (readout : Readout storage first allocated rows) : S → S → Prop :=
  AgendaAndTape (service := service) (pending := pending) (first := first) (allocated := allocated) (rows := rows) readout.tape

private abbrev Readout.PublicationFrame (readout : Readout storage first allocated rows)
    (permits : Usize → Row → Prop) (before after : S) : Prop :=
  readout.TapeFrame before after ∧ PublishDelta (pending before) (pending after) permits ∧
    NoKernelOrReduction (pending before) (pending after)

private theorem Readout.publication_refl (readout : Readout storage first allocated rows)
    {permits : Usize → Row → Prop} (state : S) : readout.PublicationFrame permits state state :=
  ⟨frame_refl readout.tape state, .stable rfl, .stable rfl⟩

private theorem Readout.publication_trans (readout : Readout storage first allocated rows)
    {permits : Usize → Row → Prop} {before mid after : S}
    (early : readout.PublicationFrame permits before mid)
    (late : readout.PublicationFrame permits mid after) :
    readout.PublicationFrame permits before after :=
  ⟨frame_trans early.1 late.1, early.2.1.trans late.2.1, early.2.2.trans late.2.2⟩

private def Readout.retainedRow (readout : Readout storage first allocated rows) (state : S)
    (source index : Usize) : Option Row :=
  ((readout.subscription.tables state).val[source.val]?).bind fun table =>
    (readout.subscription.rowsOf table)[index.val]?

private theorem Readout.publish_frame (readout : Readout storage first allocated rows)
    (before : S) (root source index : Usize) : readout.host.publish_from before root source index ⦃ out =>
      readout.PublicationFrame
        (fun target row => target = root ∧ readout.retainedRow before source index = some row) before out.2 ⦄ := by
  rw [readout.publishFrom]
  apply WP.spec_bind (RuntimeRegistry.retained_row_spec readout.rowPorts readout.subscription.rowsOf readout.rowPort
    (readout.subscription.tables before).deref source index)
  intro selected actual
  cases selected with
  | none => exact (WP.spec_ok _).mpr (readout.publication_refl before)
  | some row =>
    apply WP.spec_mono (readout.publish before root row)
    rintro out ⟨same, fields, _, called⟩
    exact ⟨⟨storage.started_publication fields called, tape_of_eq same⟩,
      storage.publication_delta called ⟨rfl, by
        simpa only [Readout.retainedRow, Vec.deref, Slice.from_val] using actual.symm⟩,
      started_publication_no_kernel_or_reduction storage called⟩

private theorem Readout.schedule_copy_frame (readout : Readout storage first allocated rows)
    {permits : Usize → Row → Prop} (before : S) (root : Usize) :
    readout.host.schedule_copy before root ⦃ out =>
      readout.PublicationFrame permits before out.2 ⦄ := by
  apply WP.spec_mono (readout.scheduleCopy before root)
  rintro out ⟨same, resumed⟩
  exact ⟨⟨storage.resumed rfl resumed, tape_of_eq same⟩,
    storage.resumed_publish_delta resumed (by nofun), resumed_no_kernel_or_reduction resumed (by nofun) (by nofun)⟩

private theorem Readout.seal_publication_frame (readout : Readout storage first allocated rows)
    (before : S) (root : Usize) :
    readout.host.«seal» before root ⦃ out => readout.PublicationFrame (fun _ _ => False) before out.2 ⦄ := by
  apply WP.spec_mono (readout.sealRoot before root)
  rintro ⟨outcome, after⟩ ⟨same, head, kept, charges, table, sealed, native, _, _, called⟩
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
  refine ⟨⟨⟨Relation.ReflTransGen.single ?_, kept⟩, tape_of_eq same⟩, ?_⟩
  · cases native with
    | Err error =>
      obtain ⟨queue, allocated⟩ := receipt.failed_unchanged
      exact .stable head allocated queue charges
    | Ok done =>
      cases done
      exact .sealTable receipt head charges
  · cases native with
    | Err error => exact ⟨.stable receipt.failed_unchanged.1, .stable receipt.failed_unchanged.1⟩
    | Ok done =>
      cases done
      have idle := receipt.idle
      simp only [RuntimeRelay.SealAt, idle, ne_self_iff_false, ite_false] at receipt
      split at receipt
      · exact ⟨.stable receipt.2.2.1, .stable receipt.2.2.1⟩
      · exact ⟨.append receipt.2.1 (by nofun), append_no_kernel_or_reduction receipt.2.1 (by nofun) (by nofun)⟩

theorem Readout.seal_frame (readout : Readout storage first allocated rows)
    (before : S) (root : Usize) : readout.host.«seal» before root ⦃ out => Frame service pending first allocated rows before out.2 ⦄ :=
  WP.spec_mono (readout.seal_publication_frame before root) (fun _ framed => framed.1.1)

theorem Readout.seal_tape_prefix (readout : Readout storage first allocated rows)
    (before : S) (root : Usize) :
    readout.host.«seal» before root ⦃ out => (readout.tape before).val <+: (readout.tape out.2).val ⦄ :=
  WP.spec_mono (readout.seal_publication_frame before root) (fun _ framed => framed.1.2)

/-- Native root sealing can append a reader notice. Every pending
publication was already queued before the seal. -/
theorem Readout.seal_no_publications (readout : Readout storage first allocated rows)
    (before : S) (root : Usize) :
    readout.host.«seal» before root ⦃ out => PublishDelta (pending before) (pending out.2) (fun _ _ => False) ⦄ :=
  WP.spec_mono (readout.seal_publication_frame before root) (fun _ framed => framed.2.1)

theorem Readout.seal_no_kernel_or_reduction (readout : Readout storage first allocated rows)
    (before : S) (root : Usize) :
    readout.host.«seal» before root ⦃ out => NoKernelOrReduction (pending before) (pending out.2) ⦄ :=
  WP.spec_mono (readout.seal_publication_frame before root) (fun _ framed => framed.2.2)

theorem Readout.seal_no_kernels (readout : Readout storage first allocated rows)
    (before : S) (root : Usize) :
    readout.host.«seal» before root ⦃ out => NoKernel (pending before) (pending out.2) ⦄ :=
  WP.spec_mono (readout.seal_no_kernel_or_reduction before root) (fun _ progress => progress.noKernel)

theorem Readout.seal_no_reductions (readout : Readout storage first allocated rows)
    (before : S) (root : Usize) :
    readout.host.«seal» before root ⦃ out => NoReduction (pending before) (pending out.2) ⦄ :=
  WP.spec_mono (readout.seal_no_kernel_or_reduction before root) (fun _ progress => progress.noReduction)

private theorem Readout.watch_frame (readout : Readout storage first allocated rows)
    (before : S) (root instruction : Usize) :
    readout.host.watch before root instruction ⦃ out => readout.PublicationFrame (fun _ _ => False) before out.2 ⦄ := by
  apply WP.spec_mono (readout.watch before root instruction)
  rintro ⟨_, after⟩ ⟨same, received⟩
  rcases received with ⟨_, beforeCall⟩ | ⟨_, _, _, directory, head, kept, called, _⟩
  · exact beforeCall.symm ▸ readout.publication_refl before
  · have effect := readout.subscription.probe_with_publications directory head kept called
    exact ⟨⟨effect.1.1, tape_of_eq same⟩, effect.2,
      readout.subscription.probe_no_kernel_or_reduction directory head kept called⟩

private theorem Readout.controller_frames (readout : Readout storage first allocated rows) :
    ControllerFrames readout.host (readout.PublicationFrame (fun _ _ => False)) where
  extend before := by
    apply WP.spec_mono (readout.extend before)
    rintro out ⟨stable, actual⟩
    refine ⟨⟨stable.frame, ?_⟩, .stable stable.pending, .stable stable.pending⟩
    cases known : readout.layerInput before with
    | none => exact tape_of_eq ((known ▸ actual).2.1)
    | some selected =>
      obtain ⟨result, next, ran, _, _⟩ := known ▸ actual
      exact GraphCompletionLayers.step_tape_prefix ran
  watch := readout.watch_frame
  build before := by
    apply WP.spec_mono (readout.scheduleBuild before)
    rintro out ⟨same, head, kept, charges, _, called⟩
    exact ⟨⟨storage.unowned rfl head kept charges called, tape_of_eq same⟩,
      storage.admit_publish_delta called (by nofun), admit_no_kernel_or_reduction storage called (by nofun) (by nofun)⟩
  copy := readout.schedule_copy_frame
  sealRoot := readout.seal_publication_frame

private theorem Readout.returned_publication_frame (readout : Readout storage first allocated rows)
    {Value : Type} {ret : RootPhase → Result Value} {native : Result (core.result.Result RootPhase Error × S)}
    {result : core.result.Result Value Error} {before after : S} {permits : Usize → Row → Prop}
    (framed : native ⦃ out => readout.PublicationFrame permits before out.2 ⦄)
    (returned : ReturnedAt readout.phase readout.invalid ret
      (fun stepped after => StableFields service pending first allocated rows stepped after ∧
        readout.tape after = readout.tape stepped) native result after) :
    readout.PublicationFrame permits before after := by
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
      obtain ⟨_, _, _, _, fields, same⟩ := installed
      exact readout.publication_trans framed ⟨⟨fields.frame, tape_of_eq same⟩, .stable fields.pending, .stable fields.pending⟩

private theorem Readout.build_framed_steps (readout : Readout storage first allocated rows)
    {before after : S} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before .BuildCompletion result after) :
    readout.PublicationFrame (fun _ _ => False) before after := by
  have ran := readout.build _ _ _ dispatched
  cases current : readout.phase before with
  | none =>
    cases root : readout.root before <;> rw [current, root] at ran <;>
      exact ran.2.symm ▸ readout.publication_refl before
  | some phase =>
    cases root : readout.root before with
    | none =>
      rw [current, root] at ran
      exact ran.2.symm ▸ readout.publication_refl before
    | some target =>
      rw [current, root] at ran
      have spec := RuntimeRootCompletion.build_root_controller_spec readout.host readout.view readout.laws
        readout.controller_frames.forBuild readout.publication_refl readout.publication_trans before target phase readout.invalid
      exact readout.returned_publication_frame (WP.spec_mono spec fun _ out => out.2)
        (ran.weaken fun _ _ framed => ⟨framed.1, framed.2.1⟩)

/-- Building a layer only changes graph state, schedules the next build,
or installs the keyed root watch. All agenda effects are preserved on error. -/
theorem Readout.build_steps (readout : Readout storage first allocated rows)
    {before after : S} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before .BuildCompletion result after) :
    Frame service pending first allocated rows before after :=
  (readout.build_framed_steps dispatched).1.1

/-- Completion can append a new cut before a watch or reschedule refuses.
The installed tape preserves every earlier instruction on either outcome. -/
theorem Readout.build_tape_prefix (readout : Readout storage first allocated rows)
    {before after : S} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before .BuildCompletion result after) :
    (readout.tape before).val <+: (readout.tape after).val :=
  (readout.build_framed_steps dispatched).1.2

/-- Extending the layer, scheduling the next build, and installing the
root watch do not append publication work. -/
theorem Readout.build_no_publications (readout : Readout storage first allocated rows)
    {before after : S} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before .BuildCompletion result after) :
    PublishDelta (pending before) (pending after) (fun _ _ => False) :=
  (readout.build_framed_steps dispatched).2.1

/-- Layer extension, builds and watches preserve the origin of every kernel ticket. -/
theorem Readout.build_no_kernel_or_reduction (readout : Readout storage first allocated rows)
    {before after : S} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before .BuildCompletion result after) :
    NoKernelOrReduction (pending before) (pending after) :=
  (readout.build_framed_steps dispatched).2.2

theorem Readout.build_no_kernels (readout : Readout storage first allocated rows)
    {before after : S} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before .BuildCompletion result after) :
    NoKernel (pending before) (pending after) :=
  (readout.build_no_kernel_or_reduction dispatched).noKernel

theorem Readout.build_no_reductions (readout : Readout storage first allocated rows)
    {before after : S} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before .BuildCompletion result after) :
    NoReduction (pending before) (pending after) :=
  (readout.build_no_kernel_or_reduction dispatched).noReduction

private def Readout.copyPermit (readout : Readout storage first allocated rows)
    (before : S) (root : Usize) (phase : Option RootPhase) (target : Usize) (row : Row) : Prop :=
  match phase with
  | some (.Copy source index limit) =>
    target = root ∧ index.val < limit.val ∧ readout.retainedRow before source index = some row
  | _ => False

private theorem Readout.copy_frame_spec (readout : Readout storage first allocated rows)
    (before : S) (root : Usize) (phase : RootPhase) :
    completion.copy_root readout.host before root phase readout.invalid ⦃ out =>
      readout.PublicationFrame (readout.copyPermit before root (some phase)) before out.2 ⦄ := by
  cases phase <;> try exact (WP.spec_ok _).mpr (readout.publication_refl before)
  rename_i source index limit
  unfold completion.copy_root
  apply WP.spec_bind (RuntimeAgenda.consume_cursor_spec index limit)
  intro cursor exactCursor
  cases cursor with
  | none => exact (WP.spec_ok _).mpr (readout.publication_refl before)
  | some cursor =>
    obtain ⟨inside, sameRow, _, _⟩ := exactCursor
    simp only [sameRow]
    refine WP.spec_bind (readout.publish_frame before root source index) ?_
    rintro ⟨result, published⟩ ⟨framed, publications, kernels⟩
    have kept : readout.PublicationFrame
        (readout.copyPermit before root (some (.Copy source index limit))) before published :=
      ⟨framed, publications.mono (fun _ _ ⟨target, exactRow⟩ => ⟨target, inside, exactRow⟩), kernels⟩
    cases result
    case Err =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using kept
    change Std.bind _ _ ⦃ _ => _ ⦄
    rw [show core.result.Result.Insts.CoreOpsTry.branch (.Ok (E := Error) _) = ok (.Continue _) from rfl,
      Std.bind_ok]
    by_cases more : cursor.more = true
    · change (if _ then _ else _) ⦃ _ => _ ⦄
      rw [ite_eq_left more]
      refine WP.spec_bind (readout.schedule_copy_frame
        (permits := readout.copyPermit before root (some (.Copy source index limit))) published root) ?_
      rintro ⟨result, next⟩ continued
      have all := readout.publication_trans kept continued
      cases result
      case Err =>
        simpa [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using all
      change Std.bind _ _ ⦃ _ => _ ⦄
      rw [show core.result.Result.Insts.CoreOpsTry.branch (.Ok (E := Error) _) = ok (.Continue _) from rfl,
        Std.bind_ok]
      exact (WP.spec_ok _).mpr all
    · change (if _ then _ else _) ⦃ _ => _ ⦄
      rw [ite_eq_right more]
      exact (WP.spec_ok _).mpr kept

private theorem Readout.copy_framed_steps (readout : Readout storage first allocated rows)
    {before after : S} {root : Usize} {result : core.result.Result Effect Error}
    {permits : Usize → Row → Prop}
    (dispatched : service.dispatched before (.CopyCompletion root) result after)
    (retained : ∀ source index limit table row,
      readout.phase before = some (.Copy source index limit) → index.val < limit.val →
      (readout.subscription.tables before).val[source.val]? = some table →
      (readout.subscription.rowsOf table)[index.val]? = some row →
      readout.root before = some root →
      RetainedCopyAt (readout.layerInput before) (readout.subscription.tables before).val
        readout.subscription.demandOf root source → permits root row) :
    readout.PublicationFrame permits before after := by
  rcases readout.copy _ _ _ _ dispatched with ⟨_, rfl⟩ | ⟨phase, rooted, selectedPhase, admitted, ran⟩
  · exact readout.publication_refl _
  · have checked := readout.returned_publication_frame (readout.copy_frame_spec before root phase) ran
    refine ⟨checked.1, checked.2.1.mono ?_, checked.2.2⟩
    intro target row allowed
    cases phase <;> simp only [Readout.copyPermit] at allowed
    case Copy source index limit =>
      obtain ⟨rfl, inside, exactRow⟩ := allowed
      obtain ⟨table, stored, selected⟩ := Option.bind_eq_some_iff.mp exactRow
      exact retained source index limit table row selectedPhase inside stored selected rooted admitted

/-- Copy dispatch publishes the selected retained row and may enqueue the
next copy. A failed resume keeps the publication ticket already admitted. -/
theorem Readout.copy_steps (readout : Readout storage first allocated rows)
    {before after : S} {root : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.CopyCompletion root) result after) :
    Frame service pending first allocated rows before after :=
  (readout.copy_framed_steps (permits := fun _ _ => True) dispatched (by intros; trivial)).1.1

theorem Readout.copy_tape_prefix (readout : Readout storage first allocated rows)
    {before after : S} {root : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.CopyCompletion root) result after) :
    (readout.tape before).val <+: (readout.tape after).val :=
  (readout.copy_framed_steps (permits := fun _ _ => True) dispatched (by intros; trivial)).1.2

/-- Every Publish appended by this dispatch comes from the checked root
and retained source, even if scheduling the continuation fails. -/
theorem Readout.copy_publications (readout : Readout storage first allocated rows)
    {before after : S} {root : Usize} {result : core.result.Result Effect Error}
    {permits : Usize → Row → Prop}
    (dispatched : service.dispatched before (.CopyCompletion root) result after)
    (retained : ∀ source index limit table row,
      readout.phase before = some (.Copy source index limit) → index.val < limit.val →
      (readout.subscription.tables before).val[source.val]? = some table →
      (readout.subscription.rowsOf table)[index.val]? = some row →
      readout.root before = some root →
      RetainedCopyAt (readout.layerInput before) (readout.subscription.tables before).val
        readout.subscription.demandOf root source → permits root row) :
    PublishDelta (pending before) (pending after) permits :=
  (readout.copy_framed_steps dispatched retained).2.1

/-- A copy publishes a retained row and may schedule another copy. -/
theorem Readout.copy_no_kernel_or_reduction (readout : Readout storage first allocated rows)
    {before after : S} {root : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.CopyCompletion root) result after) :
    NoKernelOrReduction (pending before) (pending after) :=
  (readout.copy_framed_steps (permits := fun _ _ => True) dispatched (by intros; trivial)).2.2

theorem Readout.copy_no_kernels (readout : Readout storage first allocated rows)
    {before after : S} {root : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.CopyCompletion root) result after) :
    NoKernel (pending before) (pending after) :=
  (readout.copy_no_kernel_or_reduction dispatched).noKernel

theorem Readout.copy_no_reductions (readout : Readout storage first allocated rows)
    {before after : S} {root : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.CopyCompletion root) result after) :
    NoReduction (pending before) (pending after) :=
  (readout.copy_no_kernel_or_reduction dispatched).noReduction

private theorem Readout.observe_framed_steps (readout : Readout storage first allocated rows)
    {before after : S} {table : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before table result after) :
    readout.PublicationFrame (fun _ _ => False) before after := by
  have ran := readout.observe _ _ _ _ observed
  by_cases root : readout.root before = some table
  · rw [ite_eq_left root] at ran
    cases current : readout.phase before with
    | none =>
      rw [current] at ran
      exact ran.2.symm ▸ readout.publication_refl before
    | some phase =>
      rw [current] at ran
      have spec := RuntimeRootCompletion.observe_root_controller_spec readout.host readout.view readout.laws
        readout.controller_frames readout.publication_refl before table phase
      exact readout.returned_publication_frame (WP.spec_mono spec fun _ out => out.2) ran
  · rw [ite_eq_right root] at ran
    exact ran.2.symm ▸ readout.publication_refl before

/-- The root check returns the native observer's agenda effects, including
any work admitted during watched-frontier transitions. -/
theorem Readout.observe_steps (readout : Readout storage first allocated rows)
    {before after : S} {table : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before table result after) :
    Frame service pending first allocated rows before after :=
  (readout.observe_framed_steps observed).1.1

theorem Readout.observe_tape_prefix (readout : Readout storage first allocated rows)
    {before after : S} {table : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before table result after) :
    (readout.tape before).val <+: (readout.tape after).val :=
  (readout.observe_framed_steps observed).1.2

/-- Observing a watched source can install another watch, schedule
controller work, or seal the root without appending publication work. -/
theorem Readout.observe_no_publications (readout : Readout storage first allocated rows)
    {before after : S} {table : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before table result after) :
    PublishDelta (pending before) (pending after) (fun _ _ => False) :=
  (readout.observe_framed_steps observed).2.1

/-- The native observer can schedule controller tasks and watches but
preserves the origin of every kernel ticket, even on refusal. -/
theorem Readout.observe_no_kernel_or_reduction (readout : Readout storage first allocated rows)
    {before after : S} {table : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before table result after) :
    NoKernelOrReduction (pending before) (pending after) :=
  (readout.observe_framed_steps observed).2.2

theorem Readout.observe_no_kernels (readout : Readout storage first allocated rows)
    {before after : S} {table : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before table result after) :
    NoKernel (pending before) (pending after) :=
  (readout.observe_no_kernel_or_reduction observed).noKernel

theorem Readout.observe_no_reductions (readout : Readout storage first allocated rows)
    {before after : S} {table : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before table result after) :
    NoReduction (pending before) (pending after) :=
  (readout.observe_no_kernel_or_reduction observed).noReduction

end RwLogVerified.RuntimeRootDispatch
