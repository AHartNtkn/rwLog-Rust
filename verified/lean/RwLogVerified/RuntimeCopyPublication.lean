import RwLogVerified.RuntimeControllerFrame
import RwLogVerified.RuntimeRootCompletion

namespace RwLogVerified.RuntimeCopyPublication

open Aeneas Aeneas.Std rwlog_agenda alloc.vec
open RuntimeSnapshot (RetainedRun TableRead)
open RuntimeProducer (ServiceView)
open RuntimeRootCompletion (Effects CopiedAt)
open RwLogAnswers.JoinAssembly (NativeAnswer)
open completion (RootPhase)
open queue (Ticketed)

variable {S Work Effect Error Queue : Type} {service : ServiceView S Work Effect Error}
  {construct : delivery.DeliveryWork Work} {fifo : queue.Fifo Queue (Ticketed Work)}
  {state running : Nat → S} {pending : S → List (Ticketed Work)}
  {view : Effects S} {tables : S → List TableRead}

/-- A retained source row is still at the same physical index after the
native offer. The row read needs only the queue offer's slot frame. -/
theorem retained_source_row
    (run : RetainedRun service construct fifo state tables view.closed)
    {first tick : Nat} {source index : Usize} {retained : TableRead} {row : NativeAnswer}
    (since : first ≤ tick)
    (sealed : view.closed (state first) source = true)
    (selected : (tables (state first))[source.val]? = some retained)
    (stored : retained.rows[index.val]? = some row)
    (offer : tables (running tick) = tables (state tick)) :
    ∃ table, (tables (running tick))[source.val]? = some table ∧ table.rows[index.val]? = some row := by
  have atBoundary := (run.retained_through since sealed selected).2
  exact ⟨retained, offer.symm ▸ atBoundary, stored⟩

/-- Give the physical reader a row lookup by identifying each registry
slot with its observed immutable demand and payloads. -/
theorem physical_source_row {Table : Type} {snapshot : Table → TableRead}
    {physical : Slice Table} {occurred : List TableRead}
    {source index : Usize} {row : NativeAnswer}
    (aligned : physical.val.map snapshot = occurred)
    (stored : ∃ table, occurred[source.val]? = some table ∧ table.rows[index.val]? = some row) :
    ∃ native, physical.val[source.val]? = some native ∧ (snapshot native).rows[index.val]? = some row := by
  obtain ⟨table, selected, read⟩ := stored
  rw [← aligned, List.getElem?_map] at selected
  cases physicalAt : physical.val[source.val]? with
  | none => simp [physicalAt] at selected
  | some native =>
    have same : snapshot native = table := by simpa only [physicalAt, Option.map_some, Option.some.injEq] using selected
    exact ⟨native, rfl, same.symm ▸ read⟩

/-- A successful copy step either enqueues its next copy ticket, or it
returns its publication state unchanged for the final row. -/
def CopyContinuationAt (view : Effects S) (root source index limit : Usize)
    (published : S) (phase : RootPhase) (afterCopy : S) : Prop :=
  if index.val + 1 < limit.val then
    ∃ resume, resume.val = index.val + 1 ∧ phase = .Copy source resume limit ∧
      view.scheduleCopy published root afterCopy
  else phase = .Drain ∧ afterCopy = published

theorem copied_at_row {before afterCopy : S} {root source index limit : Usize} {phase : RootPhase}
    (inRange : index.val < limit.val) (copied : CopiedAt view before root source index limit phase afterCopy) :
    ∃ published, view.publish before root source index published ∧
      CopyContinuationAt view root source index limit published phase afterCopy := by
  simpa only [CopiedAt, inRange, ↓reduceIte, CopyContinuationAt] using copied

/-- The queue footprint of copy admission followed by the handler's
phase write, producer retirement and ordinary closure callback. -/
structure CopyQueueFrames (view : Effects S) (service : ServiceView S Work Effect Error)
    (pending : S → List (Ticketed Work)) (writePhase : S → RootPhase → S → Prop) : Prop where
  resumed : ∀ before root after, view.scheduleCopy before root after → pending before <+: pending after
  phase : ∀ before phase after, writePhase before phase after → pending after = pending before
  retired : ∀ before root remaining after, service.installed before root remaining after →
    pending after = pending before
  checked : RuntimeRelay.ClosureQueueAt service.closure pending

/-- After a successful native copy publication, all remaining callbacks
of that copy ticket preserve the append containing its new publication. -/
theorem copy_tail_queue_prefix {writePhase : S → RootPhase → S → Prop}
    (frames : CopyQueueFrames view service pending writePhase)
    {root source index limit remaining : Usize} {phase : RootPhase}
    {published afterCopy dispatched retired next : S}
    (continued : CopyContinuationAt view root source index limit published phase afterCopy)
    (wrotePhase : writePhase afterCopy phase dispatched)
    (installed : service.installed dispatched root remaining retired)
    (checked : service.checked retired root (.Ok ()) next) :
    pending published <+: pending next := by
  have sameQueue : pending retired = pending afterCopy :=
    (frames.retired _ _ _ _ installed).trans (frames.phase _ _ _ wrotePhase)
  have afterRetirement : pending afterCopy <+: pending next := by
    rw [← sameQueue]
    exact RuntimeRelay.closure_queue_prefix frames.checked checked
  apply List.IsPrefix.trans _ afterRetirement
  unfold CopyContinuationAt at continued
  split at continued
  · obtain ⟨_, _, _, resumed⟩ := continued
    exact frames.resumed _ _ _ resumed
  · rw [continued.2]

/-- A work item admitted by the copy action is already in the shared
agenda at the next service boundary. It keeps its allocated ticket. -/
theorem copy_admission_at_boundary {writePhase : S → RootPhase → S → Prop}
    (frames : CopyQueueFrames view service pending writePhase)
    {root source index limit remaining : Usize} {phase : RootPhase}
    {before published afterCopy dispatched retired next : S} {issued : U64} {work : Work}
    (appended : pending published = pending before ++ [⟨issued, work⟩])
    (continued : CopyContinuationAt view root source index limit published phase afterCopy)
    (wrotePhase : writePhase afterCopy phase dispatched)
    (installed : service.installed dispatched root remaining retired)
    (checked : service.checked retired root (.Ok ()) next) :
    (⟨issued, work⟩ : Ticketed Work) ∈ pending next ∧ work ∈ (pending next).map (·.work) := by
  have queued : (⟨issued, work⟩ : Ticketed Work) ∈ pending published := by simp [appended]
  have retained := (copy_tail_queue_prefix frames continued wrotePhase installed checked).subset queued
  exact ⟨retained, List.mem_map.mpr ⟨_, retained, rfl⟩⟩

/-- The native CopyCompletion handler forwards the exact copy_root
receipt and installs its returned phase before service retires the owner. -/
structure CopyHandlerAt {Job Publish Reduce Key : Type} (view : Effects S)
    (service : ServiceView S (producer.Work Job Publish Reduce Key) Effect Error)
    (phase : S → RootPhase) (writePhase : S → RootPhase → S → Prop) : Prop where
  copied : ∀ before root event dispatched, service.dispatched before (.CopyCompletion root) (.Ok event) dispatched →
    ∃ source index limit afterCopy nextPhase, phase before = .Copy source index limit ∧
      CopiedAt view before root source index limit nextPhase afterCopy ∧ writePhase afterCopy nextPhase dispatched

/-- Invert the actual service receipt to keep the copy's chosen publication,
phase write, retirement and check on the same dispatch. -/
theorem native_copy_retires {Job Publish Reduce Key : Type}
    {service : ServiceView S (producer.Work Job Publish Reduce Key) Effect Error}
    {phase : S → RootPhase} {writePhase : S → RootPhase → S → Prop}
    (handler : CopyHandlerAt view service phase writePhase)
    {before next : S} {root source index limit : Usize} {invalid : Error}
    {result : core.result.Result Effect Error}
    (owns : service.owner (.CopyCompletion root) = some root)
    (ran : RuntimeProducer.ServiceStep service before (.CopyCompletion root) invalid result next)
    (ok : ∃ event, result = .Ok event)
    (atCopy : phase before = .Copy source index limit)
    (inRange : index.val < limit.val) :
    ∃ published afterCopy dispatched retired nextPhase remaining,
      view.publish before root source index published ∧
      CopyContinuationAt view root source index limit published nextPhase afterCopy ∧
      writePhase afterCopy nextPhase dispatched ∧ service.installed dispatched root remaining retired ∧
      service.checked retired root (.Ok ()) next := by
  cases ran with
  | dispatchFailed | missingOwner | underflow => simp at ok
  | unowned notOwned _ => rw [owns] at notOwned; cases notOwned
  | @retired event dispatched owner _ remaining retired checked next owned sent _ _ installed _ closed =>
    have rootOwner := Option.some.inj (owned.symm.trans owns)
    subst owner
    cases checked with
    | Err => simp [RuntimeProducer.afterCheck] at ok
    | Ok finished =>
      cases finished
      obtain ⟨actualSource, actualIndex, actualLimit, afterCopy, nextPhase, known, copied, written⟩ :=
        handler.copied _ _ _ _ sent
      rw [atCopy, RootPhase.Copy.injEq] at known
      obtain ⟨rfl, rfl, rfl⟩ := known
      obtain ⟨published, sentRow, continued⟩ := copied_at_row inRange copied
      exact ⟨published, afterCopy, dispatched, retired, nextPhase, remaining, sentRow, continued, written, installed, closed⟩

abbrev PublishWork (Job Reduce Key : Type) :=
  producer.Work Job (publication.RowPublication NativeAnswer) Reduce Key

/-- The publication's original ticket and row remain fixed while the
normal publication handler advances its path and phase. -/
def publication_work {Job Reduce Key : Type} (root : Usize) (issued : U64) (row : NativeAnswer)
    (path : Usize) (phase : publication.PublishPhase) : PublishWork Job Reduce Key :=
  .Publish root ⟨issued, row, path, phase⟩

/-- Physical callback readouts of Engine::publish_from. Its immutable
payload clone has the same Lean value as the retained registry entry. -/
structure CopyReadout {S Job Reduce Key Queue : Type} (view : Effects S)
    (tables : S → List TableRead) (pending : S → List (Ticketed (PublishWork Job Reduce Key))) where
  Table : Type
  physical : S → Slice Table
  snapshot : Table → TableRead
  rows : registry.TableRows Table NativeAnswer
  rowsLaw : ∀ table, rows.rows table ⦃ read => read.val = (snapshot table).rows ⦄
  alignedTables : ∀ s, (physical s).val.map snapshot = tables s
  fifo : queue.Fifo Queue (Ticketed (PublishWork Job Reduce Key))
  storage : S → Queue
  queueView : Queue → List (Ticketed (PublishWork Job Reduce Key))
  fifoLaw : RuntimeQueue.FifoAt fifo queueView
  alignedQueue : ∀ s, queueView (storage s) = pending s
  producerAt : S → Usize → Option producer.Producer
  debt : S → Outstanding
  probe : S → Option completion.ComponentProbe
  issued : S → U64
  published : ∀ before root source index after, view.publish before root source index after →
    ∃ row, registry.retained_row rows (physical before) source index = .ok (some row) ∧
      producer.start_publication fifo root row (producerAt before root) (debt before) (storage before)
        (probe before) (issued before) =
        .ok (.Ok (), producerAt after root, debt after, storage after, probe after, issued after)

theorem CopyReadout.submitted {Job Reduce Key : Type}
    {pending : S → List (Ticketed (PublishWork Job Reduce Key))}
    (readout : CopyReadout (Queue := Queue) view tables pending)
    {before after : S} {root source index : Usize} {row : NativeAnswer}
    (stored : ∃ table, (tables before)[source.val]? = some table ∧ table.rows[index.val]? = some row)
    (sent : view.publish before root source index after) :
    producer.start_publication readout.fifo root row (readout.producerAt before root) (readout.debt before)
      (readout.storage before) (readout.probe before) (readout.issued before) =
      .ok (.Ok (), readout.producerAt after root, readout.debt after, readout.storage after,
        readout.probe after, readout.issued after) := by
  obtain ⟨table, atSlot, atRow⟩ := physical_source_row (readout.alignedTables before) stored
  obtain ⟨read, looked, started⟩ := readout.published _ _ _ _ _ sent
  have receipt := RuntimeRegistry.retained_row_spec readout.rows (fun table => (readout.snapshot table).rows)
    readout.rowsLaw (readout.physical before) source index
  rw [looked] at receipt
  have exactRow : read = row := by
    simpa only [atSlot, Option.bind_some, atRow, Option.some.injEq] using (WP.spec_ok _).mp receipt
  exact exactRow ▸ started

/-- The exact registry payload is admitted at width and path zero,
with the same allocated number in the job and its queue ticket. -/
theorem CopyReadout.admitted {Job Reduce Key : Type}
    {pending : S → List (Ticketed (PublishWork Job Reduce Key))}
    (readout : CopyReadout (Queue := Queue) view tables pending)
    {before after : S} {root source index : Usize} {row : NativeAnswer}
    (stored : ∃ table, (tables before)[source.val]? = some table ∧ table.rows[index.val]? = some row)
    (sent : view.publish before root source index after) :
    (readout.debt after).publications.val = (readout.debt before).publications.val + 1 ∧
      (readout.issued after).val = (readout.issued before).val + 1 ∧
      pending after = pending before ++ [⟨readout.issued before, publication_work root (readout.issued before)
        row 0#usize .Width⟩] := by
  have receipt := RuntimeProducer.start_publication_spec readout.fifo readout.queueView readout.fifoLaw
    root row (readout.producerAt before root) (readout.debt before) (readout.storage before)
    (readout.probe before) (readout.issued before)
  rw [readout.submitted stored sent] at receipt
  obtain ⟨_, debt, admitted, _⟩ := (WP.spec_ok _).mp receipt
  refine ⟨debt, admitted.1, ?_⟩
  rw [← readout.alignedQueue before, ← readout.alignedQueue after]
  exact admitted.2.1

/-- A row captured at a sealed producer enters ordinary publication
through the live copy handler. The exact initial work is still queued
after optional rescheduling, the phase write, retirement and checking. -/
theorem CopyReadout.queued_from_sealed {Job Reduce Key : Type}
    {service : ServiceView S (PublishWork Job Reduce Key) Effect Error}
    {construct : delivery.DeliveryWork (PublishWork Job Reduce Key)}
    {fifo : queue.Fifo Queue (Ticketed (PublishWork Job Reduce Key))}
    {pending : S → List (Ticketed (PublishWork Job Reduce Key))}
    {writePhase : S → RootPhase → S → Prop}
    (readout : CopyReadout (Queue := Queue) view tables pending)
    (run : RetainedRun service construct fifo state tables view.closed)
    (frames : CopyQueueFrames view service pending writePhase)
    {first tick : Nat} {root source index limit remaining : Usize}
    {retained : TableRead} {row : NativeAnswer} {phase : RootPhase}
    {published afterCopy dispatched retired : S}
    (since : first ≤ tick)
    (sealed : view.closed (state first) source = true)
    (selected : (tables (state first))[source.val]? = some retained)
    (stored : retained.rows[index.val]? = some row)
    (offered : tables (running tick) = tables (state tick))
    (sent : view.publish (running tick) root source index published)
    (continued : CopyContinuationAt view root source index limit published phase afterCopy)
    (wrotePhase : writePhase afterCopy phase dispatched)
    (installed : service.installed dispatched root remaining retired)
    (checked : service.checked retired root (.Ok ()) (state (tick + 1))) :
    let issued := readout.issued (running tick)
    let work := publication_work (Job := Job) (Reduce := Reduce) (Key := Key) root issued row
    (⟨issued, work 0#usize .Width⟩ : Ticketed (PublishWork Job Reduce Key)) ∈ pending (state (tick + 1)) ∧
      work 0#usize .Width ∈ (pending (state (tick + 1))).map (·.work) ∧
      ∀ path stage, RuntimeProducer.workOwner (work path stage) = some root := by
  have retainedRead := retained_source_row run since sealed selected stored offered
  have queued := (readout.admitted retainedRead sent).2.2
  obtain ⟨exactTicket, work⟩ := copy_admission_at_boundary frames queued continued wrotePhase installed checked
  exact ⟨exactTicket, work, fun _ _ => rfl⟩

/-- A successful service of the offered CopyCompletion ticket uses
the row at its current index and leaves the first publication queued. -/
theorem CopyReadout.queued_when_serviced {Job Reduce Key : Type}
    {service : ServiceView S (PublishWork Job Reduce Key) Effect Error}
    {construct : delivery.DeliveryWork (PublishWork Job Reduce Key)}
    {fifo : queue.Fifo Queue (Ticketed (PublishWork Job Reduce Key))}
    {pending : S → List (Ticketed (PublishWork Job Reduce Key))}
    {phase : S → RootPhase} {writePhase : S → RootPhase → S → Prop}
    (readout : CopyReadout (Queue := Queue) view tables pending)
    (run : RetainedRun service construct fifo state tables view.closed)
    (frames : CopyQueueFrames view service pending writePhase)
    (handler : CopyHandlerAt view service phase writePhase)
    {first tick : Nat} {root source index limit : Usize} {retained : TableRead} {row : NativeAnswer}
    {invalid : Error} {effect : Effect}
    (since : first ≤ tick)
    (sealed : view.closed (state first) source = true)
    (selected : (tables (state first))[source.val]? = some retained)
    (stored : retained.rows[index.val]? = some row)
    (offered : tables (running tick) = tables (state tick))
    (owns : service.owner (.CopyCompletion root) = some root)
    (serviced : RuntimeProducer.ServiceStep service (running tick) (.CopyCompletion root) invalid (.Ok effect)
      (state (tick + 1)))
    (atCopy : phase (running tick) = .Copy source index limit)
    (inRange : index.val < limit.val) :
    let issued := readout.issued (running tick)
    let work := publication_work (Job := Job) (Reduce := Reduce) (Key := Key) root issued row
    ∃ published, view.publish (running tick) root source index published ∧
      (⟨issued, work 0#usize .Width⟩ : Ticketed (PublishWork Job Reduce Key)) ∈ pending (state (tick + 1)) ∧
      work 0#usize .Width ∈ (pending (state (tick + 1))).map (·.work) ∧
      ∀ path stage, RuntimeProducer.workOwner (work path stage) = some root := by
  obtain ⟨published, _, _, _, _, _, sent, continued, written, installed, checked⟩ :=
    native_copy_retires handler owns serviced ⟨effect, rfl⟩ atCopy inRange
  exact ⟨published, sent,
    readout.queued_from_sealed run frames since sealed selected stored offered sent continued written installed checked⟩

end RwLogVerified.RuntimeCopyPublication
