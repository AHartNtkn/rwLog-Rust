import RwLogVerified.RuntimeConsume
import RwLogVerified.RuntimeFairDelivery

/-! The live Wake dispatch updates its selected reader and can append
an unowned Consume followed by an unowned scanner Wake. -/

namespace RwLogVerified.RuntimeWake

open Aeneas Aeneas.Std Result alloc.vec rwlog_agenda
open RuntimeConsume (Work StorageAt StableFields Frame Step PublishDelta rowWork)
open RuntimeDeliveryInvariant (WakeWorkAt service_wake_spec)
open RuntimeProducer (workOwner queuedFor)
open RuntimeConsume (NoKernel IsKernelTicket NoReduction IsReductionTicket)
open RwLog.Runtime.DeliveryInvariant (GlobalJob)

variable {S Job Row Reduce Key Effect Error : Type}
variable {service : RuntimeProducer.ServiceView S (Work Job Row Reduce Key) Effect Error}
variable {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))}
variable {storage : StorageAt service pending}
variable {construct : delivery.DeliveryWork (Work Job Row Reduce Key)}
variable {first allocated : S → U64} {rows : S → List Row}

/-- Physical field projections for the source-table lookup and the native
wake call. The table lookup failure occurs before the queue is borrowed. -/
structure Readout (storage : StorageAt service pending) (construct : delivery.DeliveryWork (Work Job Row Reduce Key))
    (first allocated : S → U64) (rows : S → List Row) where
  Route : Type
  readers : S → Usize → Vec (delivery.Reader Route)
  retained : S → Usize → Usize
  project : Work Job Row Reduce Key → GlobalJob
  constructLaws : WakeWorkAt construct project
  consume : ∀ source reader, construct.consume source reader ⦃ work => work = .Consume source reader ⦄
  wake : ∀ source next limit, construct.wake source next limit ⦃ work => work = .Wake source next limit ⦄
  dispatched : ∀ before source next limit result after,
    service.dispatched before (.Wake source next limit) result after →
    StableFields service pending first allocated rows before after ∨
      first after = first before ∧ rows after = rows before ∧
      (∀ target, rowWork service after target = rowWork service before target) ∧
      ∃ outcome,
        delivery.service_wake construct storage.fifo (readers before source) (retained before source)
          source next limit (storage.storage before) (allocated before) =
          .ok (outcome, readers after source, storage.storage after, allocated after)

private def wakeSuccessor (source next limit : Usize) : Work Job Row Reduce Key → Prop
  | .Consume table reader => table = source ∧ reader = next
  | .Wake table _ endAt => table = source ∧ endAt = limit
  | _ => False

/-- Use exact ticket allocation and the unowned successor constructors to
account for every return of the native wake dispatch. Capacity rejection
is checked before native cursor or agenda writes. -/
private theorem Readout.dispatch_frame (readout : Readout storage construct first allocated rows)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Wake source next limit) result after) :
    Frame service pending first allocated rows before after ∧
      ∃ suffix, pending after = pending before ++ suffix ∧
        ∀ ticket ∈ suffix, wakeSuccessor source next limit ticket.work := by
  obtain miss | ⟨head, kept, charge, outcome, called⟩ := readout.dispatched _ _ _ _ _ _ dispatched
  · exact ⟨miss.frame, [], by simpa using miss.pending, by simp⟩
  have receipt := service_wake_spec construct readout.project readout.constructLaws storage.fifo storage.entries
    storage.fifoLaw (readout.readers before source) (readout.retained before source) source next limit
    (storage.storage before) (allocated before)
  rw [called, WP.spec_ok] at receipt
  have agenda := receipt.2
  change RuntimeDeliveryInvariant.WakeAgendaAt construct source next limit
    (storage.entries (storage.storage before)) (storage.entries (storage.storage after))
    (allocated before) (allocated after) at agenda
  rw [storage.aligned, storage.aligned] at agenda
  have accounted : Step service pending first allocated before after ∧
      ∃ suffix, pending after = pending before ++ suffix ∧
        ∀ ticket ∈ suffix, wakeSuccessor source next limit ticket.work := by
    cases agenda with
    | stable sameQueue sameTicket =>
      exact ⟨.stable head sameTicket sameQueue charge, [], by simpa using sameQueue, by simp⟩
    | consume work built appended issued =>
      have exactWork := readout.consume source next
      rw [built, WP.spec_ok] at exactWork
      subst work
      exact ⟨.enqueue (.Consume source next) head issued appended (fun target => by simp [workOwner, charge]),
        [_], appended, by simp [wakeSuccessor]⟩
    | wake cursor work built appended issued =>
      have exactWork := readout.wake source cursor limit
      rw [built, WP.spec_ok] at exactWork
      subst work
      exact ⟨.enqueue (.Wake source cursor limit) head issued appended (fun target => by simp [workOwner, charge]),
        [_], appended, by simp [wakeSuccessor]⟩
    | both cursor consume wake middle consumeCall wakeCall appended consumeTicket wakeTicket =>
      have exactConsume := readout.consume source next
      have exactWake := readout.wake source cursor limit
      rw [consumeCall, WP.spec_ok] at exactConsume
      rw [wakeCall, WP.spec_ok] at exactWake
      subst consume wake
      let suffix : List (queue.Ticketed (Work Job Row Reduce Key)) :=
        [⟨allocated before, .Consume source next⟩, ⟨middle, .Wake source cursor limit⟩]
      have exactQueue : pending after = pending before ++ suffix := by
        simpa only [suffix, List.append_assoc, List.singleton_append] using appended
      refine ⟨.batch suffix head ?_ exactQueue ?_, suffix, exactQueue, ?_⟩
      · refine .cons rfl (.cons consumeTicket ?_)
        rw [wakeTicket, consumeTicket]
        exact .empty _
      · intro target
        simp [suffix, queuedFor, workOwner, charge]
      · simp [suffix, wakeSuccessor]
  exact ⟨⟨.single accounted.1, kept⟩, accounted.2⟩

private theorem Readout.dispatch_new_tickets (readout : Readout storage construct first allocated rows)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Wake source next limit) result after) :
    RuntimeQueue.NewTickets (pending before) (pending after)
      (fun ticket => wakeSuccessor source next limit ticket.work) := by
  obtain ⟨suffix, written, allowed⟩ := (readout.dispatch_frame dispatched).2
  intro ticket present
  rw [written] at present
  exact (List.mem_append.mp present).imp id (allowed ticket)

theorem Readout.dispatch_agenda (readout : Readout storage construct first allocated rows)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Wake source next limit) result after) :
    Frame service pending first allocated rows before after :=
  (readout.dispatch_frame dispatched).1

theorem Readout.wake_no_publications (readout : Readout storage construct first allocated rows)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Wake source next limit) result after) :
    PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  intro ticket target held queued
  exact readout.dispatch_new_tickets dispatched ⟨ticket, .Publish target held⟩ queued

theorem Readout.wake_no_kernels (readout : Readout storage construct first allocated rows)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Wake source next limit) result after) :
    NoKernel (pending before) (pending after) :=
  (readout.dispatch_new_tickets dispatched).mono (by
    rintro ticket allowed ⟨target, id, job, enforce, names⟩
    rw [names] at allowed
    exact allowed)

theorem Readout.wake_no_reductions (readout : Readout storage construct first allocated rows)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Wake source next limit) result after) :
    NoReduction (pending before) (pending after) :=
  (readout.dispatch_new_tickets dispatched).mono (by
    rintro ticket allowed ⟨target, job, names⟩
    rw [names] at allowed
    exact allowed)

theorem Readout.wake_quiet_queue (readout : Readout storage construct first allocated rows)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Wake source next limit) result after) :
    RuntimeConsume.QuietQueue (pending before) (pending after) := by
  obtain ⟨suffix, written, allowed⟩ := (readout.dispatch_frame dispatched).2
  exact ⟨suffix, written, fun id slot present => allowed ⟨id, .Activate slot⟩ present⟩

end RwLogVerified.RuntimeWake
