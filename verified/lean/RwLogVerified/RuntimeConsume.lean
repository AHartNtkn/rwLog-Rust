import RwLogVerified.RuntimeJoinIndex

namespace RwLogVerified.RuntimeConsume

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeRelay (AgendaStep ClosureAgendaAt Effects ReadView ReadAt Realizes)
open RuntimeProducer (AdmissionAt ServiceView workOwner)
open queue (Ticketed)

abbrev Work (Job Row Reduce Key : Type) :=
  producer.Work Job (publication.RowPublication Row) Reduce Key

abbrev rowWork {S Work Effect Error : Type} (service : ServiceView S Work Effect Error)
    (state : S) (table : Usize) : Nat :=
  ((service.outstanding state table).map UScalar.val).getD 0

section Consume

variable {S Job Row Reduce Key Effect Error : Type}

variable {service : ServiceView S (Work Job Row Reduce Key) Effect Error} {pending : S → List (Ticketed (Work Job Row Reduce Key))}
  {first allocated : S → U64} {rows : S → List Row}

/-- Agenda storage borrowed by the delivery callbacks. Counts come from
the same producer cells used by the native dispatcher. -/
structure StorageAt (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) where
  Queue : Type
  fifo : queue.Fifo Queue (Ticketed (Work Job Row Reduce Key))
  entries : Queue → List (Ticketed (Work Job Row Reduce Key))
  storage : S → Queue
  fifoLaw : RuntimeQueue.FifoAt fifo entries
  aligned : ∀ state, entries (storage state) = pending state
  cell : S → Usize → Option producer.Producer
  counts : ∀ state table, (cell state table).map producer.Producer.outstanding = service.outstanding state table
  debt : S → Outstanding
  probe : S → Option completion.ComponentProbe

/-- The selected producer's cell may be written by admission. The
callback frames every other cell and the already retained rows. -/
def OwnedFields (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (first : S → U64) (rows : S → List Row) (before after : S) (target : Usize) : Prop :=
  first after = first before ∧ rows after = rows before ∧
    ∀ table, table ≠ target → rowWork service after table = rowWork service before table

abbrev Step (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64) :=
  AgendaStep pending first allocated (rowWork service)

abbrev Frame (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64)
    (rows : S → List Row) (before after : S) : Prop :=
  Relation.ReflTransGen (Step service pending first allocated) before after ∧ rows after = rows before

/-- Frame for callbacks that update solver state, a reader cursor, or
global work debt without changing the agenda or published rows. -/
structure StableFields (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64)
    (rows : S → List Row) (before after : S) : Prop where
  first : first after = first before
  allocated : allocated after = allocated before
  pending : pending after = pending before
  charges : ∀ target, rowWork service after target = rowWork service before target
  rows : rows after = rows before

theorem StableFields.frame {rows : S → List Row} {before after : S}
    (fields : StableFields service pending first allocated rows before after) :
    Frame service pending first allocated rows before after :=
  ⟨.single (.stable fields.first fields.allocated fields.pending fields.charges), fields.rows⟩

theorem StorageAt.owned (storage : StorageAt service pending)
    {before after : S} {target : Usize} {task : (Work Job Row Reduce Key)}
    (owner : workOwner task = some target)
    (fields : OwnedFields service first rows before after target)
    {result : core.result.Result Unit producer.ProducerError}
    (call : match result with
      | .Ok () => (storage.cell before target).isSome ∧
        AdmissionAt (storage.entries (storage.storage before)) (allocated before) task (storage.cell before target)
          (storage.probe before) (.Ok ()) (storage.entries (storage.storage after)) (storage.probe after)
          (allocated after) (storage.cell after target)
      | .Err _ => storage.cell after target = storage.cell before target ∧
        storage.entries (storage.storage after) = storage.entries (storage.storage before) ∧
        allocated after = allocated before) :
    Frame service pending first allocated rows before after := by
  have physical (state : S) (table : Usize) :
      rowWork service state table = ((storage.cell state table).map (fun cell => cell.outstanding.val)).getD 0 := by
    change ((service.outstanding state table).map UScalar.val).getD 0 = _
    rw [← storage.counts state table, Option.map_map]
    rfl
  refine ⟨Relation.ReflTransGen.single ?_, fields.2.1⟩
  cases result with
  | Err error =>
    obtain ⟨sameCell, sameQueue, sameTicket⟩ := call
    refine .stable fields.1 sameTicket (by simpa only [storage.aligned] using sameQueue) ?_
    intro table
    by_cases here : table = target
    · subst table
      rw [physical, physical, sameCell]
    · exact fields.2.2 table here
  | Ok done =>
    cases done
    obtain ⟨present, admitted⟩ := call
    rw [storage.aligned, storage.aligned] at admitted
    refine AgendaStep.of_admission admitted fields.1 ?_ ?_
    · rw [owner]
      have prior := physical before target
      cases cell : storage.cell before target with
      | none => simp [cell] at present
      | some found => simpa only [cell, Option.map_some, Option.getD_some, Option.some.injEq] using prior.symm
    · intro table
      rw [owner]
      by_cases here : table = target
      · subst table
        simp only [ite_true]
        rw [physical]
        cases cell : storage.cell after target with
        | none =>
          obtain ⟨old, read⟩ := Option.isSome_iff_exists.mp present
          have updated := admitted.2.2
          unfold RuntimeProducer.UpdatedAt at updated
          rw [read] at updated
          obtain ⟨_, ⟨owed, installed, _⟩, _⟩ := updated
          rw [installed] at cell
          contradiction
        | some found => rfl
      · simpa only [Option.some.injEq, Ne.symm here, ite_false] using fields.2.2 table here

private theorem StorageAt.unowned (storage : StorageAt service pending)
    {before after : S} {task : (Work Job Row Reduce Key)} (owner : workOwner task = none)
    (sameFirst : first after = first before) (sameRows : rows after = rows before)
    (sameCounts : ∀ table, rowWork service after table = rowWork service before table)
    {result : core.result.Result Unit producer.ProducerError}
    (call : producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before) task none =
      .ok (result, storage.storage after, storage.probe after, allocated after, none)) :
    Frame service pending first allocated rows before after := by
  have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
    (storage.storage before) (storage.probe before) (allocated before) task none
  rw [call, WP.spec_ok] at receipt
  change AdmissionAt (storage.entries (storage.storage before)) (allocated before) task none (storage.probe before)
    result (storage.entries (storage.storage after)) (storage.probe after) (allocated after) none at receipt
  rw [storage.aligned before, storage.aligned after] at receipt
  refine ⟨Relation.ReflTransGen.single ?_, sameRows⟩
  cases result with
  | Ok done =>
    cases done
    exact AgendaStep.of_admission receipt sameFirst (by simp only [owner, Option.map_none])
      (by simp only [owner, reduceCtorEq, ite_false, sameCounts, implies_true])
  | Err error =>
    cases error <;> exact .stable sameFirst receipt.2.2.1 receipt.1 sameCounts

theorem StorageAt.started_publication (storage : StorageAt service pending)
    {before after : S} {target : Usize} {row : Row} (fields : OwnedFields service first rows before after target)
    {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_publication storage.fifo target row (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    Frame service pending first allocated rows before after := by
  have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
    target row (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  refine storage.owned (task := .Publish target ⟨allocated before, row, 0#usize, .Width⟩) rfl fields (result := result) ?_
  cases result with
  | Err error => exact ⟨receipt.1, receipt.2.2.1, receipt.2.2.2.2⟩
  | Ok done => cases done; exact ⟨receipt.2.2.2, receipt.2.2.1⟩

theorem StorageAt.started_kernel (storage : StorageAt service pending)
    {before after : S} {target : Usize} {job : Job} {enforce : Bool}
    (fields : OwnedFields service first rows before after target)
    {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_kernel storage.fifo target job enforce (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    Frame service pending first allocated rows before after := by
  have receipt := RuntimeProducer.start_kernel_spec storage.fifo storage.entries storage.fifoLaw
    target job enforce (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  refine storage.owned (task := .Kernel target (allocated before) job enforce) rfl fields (result := result) ?_
  cases result with
  | Err error => exact ⟨receipt.1, receipt.2.2.1, receipt.2.2.2.2⟩
  | Ok done => cases done; exact ⟨receipt.2.2.2, receipt.2.2.1⟩

theorem StorageAt.started_reduction {State : Type}
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    (storage : StorageAt service pending)
    {before after : S} {target : Usize} {state : State}
    (fields : OwnedFields service first rows before after target)
    {result : core.result.Result Unit producer.ProducerError}
    (call : producer.start_reduction storage.fifo target state (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
        .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after)) :
    Frame service pending first allocated rows before after := by
  have receipt := RuntimeProducer.start_reduction_spec storage.fifo storage.entries storage.fifoLaw
    target state (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before)
  rw [call, WP.spec_ok] at receipt
  refine storage.owned (task := .Reduce target ⟨allocated before, state⟩) rfl fields (result := result) ?_
  cases result with
  | Err error => exact ⟨receipt.1, receipt.2.2.1, receipt.2.2.2.2⟩
  | Ok done => cases done; exact ⟨receipt.2.2.2, receipt.2.2.1⟩

/-- Resuming an owned job reads its live producer and admits the exact
successor. A missing producer rejects the resume before any writes. -/
def StorageAt.ResumeAt (storage : StorageAt service pending)
    (first allocated : S → U64) (rows : S → List Row)
    (before after : S) (target : Usize) (task : Work Job Row Reduce Key) : Prop :=
  (storage.cell before target = none ∧ after = before) ∨
    OwnedFields service first rows before after target ∧ (storage.cell before target).isSome ∧
    ∃ result, producer.admit storage.fifo (storage.storage before) (storage.probe before)
      (allocated before) task (storage.cell before target) =
      .ok (result, storage.storage after, storage.probe after, allocated after, storage.cell after target)

theorem StorageAt.resumed (storage : StorageAt service pending)
    {before after : S} {target : Usize} {task : Work Job Row Reduce Key}
    (owner : workOwner task = some target)
    (resume : storage.ResumeAt first allocated rows before after target task) :
    Frame service pending first allocated rows before after := by
  rcases resume with ⟨_, rfl⟩ | ⟨fields, present, result, call⟩
  · exact ⟨.refl, rfl⟩
  · have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
      (storage.storage before) (storage.probe before) (allocated before) task (storage.cell before target)
    rw [call, WP.spec_ok] at receipt
    refine storage.owned owner fields (result := result) ?_
    cases result with
    | Ok done => cases done; exact ⟨present, receipt⟩
    | Err error =>
      cases error <;> exact ⟨receipt.2.2.2.1, receipt.1, receipt.2.2.1⟩

/-- Physical callback readouts used by the production Consume handler.
The native call results below identify the storage and producer cell
installed by the host, including when an admission is rejected. -/
structure Readout (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64) (rows : S → List Row) where
  native : delivery.RegisteredRead S Row Error
  hooks : delivery.RelaySink S Row Error
  read : ReadView S Row
  view : Effects S Row
  readerLaws : ReadAt native read
  routeLaws : Realizes hooks view
  storage : StorageAt service pending
  transportJob : Row → Usize → Usize → Job
  hideJob : Row → Usize → Job
  enforceKey : S → Usize → Bool
  install : ∀ before source readers,
    StableFields service pending first allocated rows before (read.install before source readers)
  record : ∀ before remaining,
    StableFields service pending first allocated rows before (read.recordDebt before remaining)
  forward : ∀ before target row, hooks.forward before target row ⦃ (_, after) =>
    OwnedFields service first rows before after target ∧
    ∃ result, producer.start_publication storage.fifo target row (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after) ⦄
  transport : ∀ before target left right row, hooks.transport before target left right row ⦃ (_, after) =>
    OwnedFields service first rows before after target ∧
    ∃ result, producer.start_kernel storage.fifo target (transportJob row left right) (enforceKey before target)
      (storage.cell before target) (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after) ⦄
  hide : ∀ before target count row, hooks.hide before target count row ⦃ (_, after) =>
    OwnedFields service first rows before after target ∧
    ∃ result, producer.start_kernel storage.fifo target (hideJob row count) false
      (storage.cell before target) (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (result, storage.cell after target, storage.debt after, storage.storage after, storage.probe after, allocated after) ⦄
  joinEq : DecidableEq Key
  copyKey : core.marker.Copy Key
  compareKey : core.cmp.PartialEq Key Key
  nativeJoin : candidates.ArrivalSink S Key Error
  joinView : RuntimeJoinIndex.ArrivalView S Key
  joinLaw : RuntimeJoinIndex.ArrivalHostAt nativeJoin joinView
  invalid : Error
  capacity : Error
  joinError : producer.ProducerError → Error
  joinAgenda : RuntimeJoinIndex.ArrivalAgendaAt nativeJoin pending first allocated (rowWork service) rows invalid joinError
  openKey : Key
  decodeKey : Key → RwLog.Runtime.HeadKey
  decodeOpen : decodeKey openKey = .openSlot
  decodeRigid : ∀ key, key ≠ openKey → decodeKey key ≠ .openSlot
  keyEquality : letI := joinEq
    ∀ key, compareKey.ne key openKey ⦃ result => result = decide (key ≠ openKey) ⦄
  joinInputs : S → Usize → Option (completion.Input × completion.Input)
  joinKey : S → Usize → Row → Option Key
  oppositeKeys : S → Usize → Bool → List RwLog.Runtime.HeadKey
  joinObservations : ∀ before target source left inputs, joinInputs before target = some inputs →
    source = (if left then inputs.1 else inputs.2).source →
    ((if left then (joinView.seen before target).2.val else (joinView.seen before target).1.val) =
      (oppositeKeys before target left).length) ∧
    ∀ key, key ≠ openKey →
      (joinView.buckets before target left key).1.val.map UScalar.val =
        RuntimeJoinIndex.bucketFor (oppositeKeys before target left) (decodeKey key) ∧
      (joinView.buckets before target left key).2.val.map UScalar.val =
        RuntimeJoinIndex.bucketFor (oppositeKeys before target left) .openSlot
  join : ∀ before target source index left row, hooks.join before target source index left row =
    match joinInputs before target with
    | none => ok (.Err invalid, before)
    | some inputs =>
      let own := if left then inputs.1 else inputs.2
      let opposite := if left then inputs.2 else inputs.1
      if source = own.source then
        candidates.admit_delivery copyKey compareKey nativeJoin before
          ⟨target, source, opposite.source, index, left⟩ (joinKey before target row) openKey invalid capacity
      else ok (.Err invalid, before)
  resume : ∀ before source reader, hooks.resume_reader before source reader ⦃ (_, after) =>
    first after = first before ∧ rows after = rows before ∧
    (∀ table, rowWork service after table = rowWork service before table) ∧
    ∃ result, producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
      (.Consume source reader) none = .ok (result, storage.storage after, storage.probe after, allocated after, none) ⦄
  check : ∀ before target, hooks.check_target before target ⦃ (result, after) =>
    RuntimeCompletion.ClosureStep service.closure before target result after ⦄
  dispatched : ∀ before source reader result after,
    service.dispatched before (.Consume source reader) result after →
    ∃ readResult, delivery.consume_active native hooks before source reader = .ok (readResult, after)

private theorem Readout.frames (readout : Readout service pending first allocated rows)
    (checks : ClosureAgendaAt service.closure pending first allocated (rowWork service))
    (closeRows : ∀ before target result after, service.checked before target result after →
      rows after = rows before) :
    RuntimeRelay.RelayFrames readout.hooks (Frame service pending first allocated rows) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro before target row
    apply WP.spec_mono (readout.forward before target row)
    rintro ⟨_, after⟩ ⟨fields, _, called⟩
    exact readout.storage.started_publication fields called
  · intro before target left right row
    apply WP.spec_mono (readout.transport before target left right row)
    rintro ⟨_, after⟩ ⟨fields, _, called⟩
    exact readout.storage.started_kernel fields called
  · intro before target count row
    apply WP.spec_mono (readout.hide before target count row)
    rintro ⟨_, after⟩ ⟨fields, _, called⟩
    exact readout.storage.started_kernel fields called
  · intro before target source index left row
    let _ : DecidableEq Key := readout.joinEq
    exact RuntimeJoinIndex.arrive_agenda_spec readout.copyKey readout.compareKey readout.nativeJoin
      readout.joinView readout.joinLaw before target ⟨source, index⟩ left
      (readout.joinInputs before target) (readout.joinKey before target row) readout.openKey
      readout.invalid readout.capacity readout.joinError readout.joinAgenda _
      (readout.join before target source index left row) readout.keyEquality
      (readout.oppositeKeys before target left) readout.decodeKey readout.decodeOpen readout.decodeRigid
      (readout.joinObservations before target source left)
  · intro before source reader
    apply WP.spec_mono (readout.resume before source reader)
    rintro ⟨_, after⟩ ⟨sameFirst, sameRows, sameCounts, _, called⟩
    exact readout.storage.unowned rfl sameFirst sameRows sameCounts called
  · intro before target
    apply WP.spec_mono (readout.check before target)
    rintro ⟨result, after⟩ receipt
    exact ⟨RuntimeRelay.closure_agenda_steps checks receipt, closeRows before target result after receipt⟩

/-- Every routed consume, including one that fails after submitting its
row, carries its native agenda changes into the service step. -/
theorem Readout.consume_steps (readout : Readout service pending first allocated rows)
    (checks : ClosureAgendaAt service.closure pending first allocated (rowWork service))
    (closeRows : ∀ before target result after, service.checked before target result after →
      rows after = rows before)
    {before after : S} {source reader : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Consume source reader) result after) :
    Frame service pending first allocated rows before after := by
  obtain ⟨_, called⟩ := readout.dispatched before source reader result after dispatched
  have regulated := RuntimeRelay.consume_relay_with_frame_spec readout.native readout.hooks readout.read
    readout.view readout.readerLaws readout.routeLaws (Frame service pending first allocated rows)
    (fun _ => ⟨.refl, rfl⟩) (by
      intro _ _ _ a b
      exact ⟨a.1.trans b.1, b.2.trans a.2⟩)
    ⟨fun before source _ _ readers _ => (readout.install before source readers).frame,
      fun before remaining => (readout.record before remaining).frame⟩
    (readout.frames checks closeRows) before source reader
  rw [called, WP.spec_ok] at regulated
  exact regulated.1

end Consume

end RwLogVerified.RuntimeConsume
