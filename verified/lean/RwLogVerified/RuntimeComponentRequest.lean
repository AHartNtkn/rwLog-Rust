import RwLogVerified.RuntimeConsume

/-! The close callback queues only ready roots. One unowned agenda ticket
serves the waiting roots until that agenda entry finishes. -/

namespace RwLogVerified.RuntimeComponentRequest

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeConsume (PublishDelta Frame StorageAt Work rowWork)
open RuntimeProducer (ServiceView workOwner)
open RuntimeRelay (AgendaStep)
open queue (Ticketed)

structure WaitingRootsAt {Waiting : Type} (native : component_request.WaitingRoots Waiting)
    (roots : Waiting → List Usize) (spare : Waiting → Prop) : Prop where
  reserve : ∀ waiting, native.reserve_one waiting ⦃ out =>
    roots out.2 = roots waiting ∧ (out.1 = true → spare out.2) ⦄
  push : ∀ waiting root, spare waiting →
    native.push_root waiting root ⦃ updated => roots updated = roots waiting ++ [root] ⦄

variable {S Job Row Reduce Key Effect Error : Type}

/-- An eligible request either appends its root under a shared visit,
admits the first visit, or leaves the request state unchanged. -/
inductive RequestAt (root : Usize) (quiet requested scheduled : Bool) (waiting : List Usize)
    (pending : List (Ticketed (Work Job Row Reduce Key))) (allocated : U64) :
    core.result.Result Unit producer.ProducerError → Bool → Bool → List Usize →
      List (Ticketed (Work Job Row Reduce Key)) → U64 → Prop where
  | skipped : (requested = true ∨ quiet = false) →
      RequestAt root quiet requested scheduled waiting pending allocated (.Ok ())
        requested scheduled waiting pending allocated
  | capacity : requested = false → quiet = true →
      RequestAt root quiet requested scheduled waiting pending allocated (.Err .Capacity)
        requested scheduled waiting pending allocated
  | retainedVisit : requested = false → quiet = true → scheduled = true →
      RequestAt root quiet requested scheduled waiting pending allocated (.Ok ())
        true true (waiting ++ [root]) pending allocated
  | newVisit {next : U64} : requested = false → quiet = true → scheduled = false →
      next.val = allocated.val + 1 →
      RequestAt root quiet requested scheduled waiting pending allocated (.Ok ())
        true true (waiting ++ [root]) (pending ++ [⟨allocated, .Closure⟩]) next

/-- The native request reserves the waiting slot before it can issue a
visit. A failed reserve or failed ticket allocation retains both queues
and flags, while retrying an existing request performs no work. -/
theorem request_spec {Waiting Queue : Type} (native : component_request.WaitingRoots Waiting)
    (roots : Waiting → List Usize) {spare : Waiting → Prop} (waitLaw : WaitingRootsAt native roots spare)
    (fifo : queue.Fifo Queue (Ticketed (Work Job Row Reduce Key)))
    (entries : Queue → List (Ticketed (Work Job Row Reduce Key))) (fifoLaw : RuntimeQueue.FifoAt fifo entries)
    (root : Usize) (quiet requested scheduled : Bool) (waiting : Waiting) (pending : Queue) (allocated : U64) :
    component_request.request native fifo root quiet requested scheduled waiting pending allocated
      ⦃ (result, recorded, visiting, updatedRoots, updatedQueue, issued) =>
        RequestAt root quiet requested scheduled (roots waiting) (entries pending) allocated
          result recorded visiting (roots updatedRoots) (entries updatedQueue) issued ⦄ := by
  unfold component_request.request
  cases requested with
  | true => exact (WP.spec_ok _).mpr (.skipped (.inl rfl))
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases quiet with
    | false => exact (WP.spec_ok _).mpr (.skipped (.inr rfl))
    | true =>
      simp only [ite_true]
      step with waitLaw.reserve waiting as ⟨reserved, updated, sameRoots, hasSpace⟩
      cases reserved with
      | false =>
        simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
        change RequestAt root true false scheduled (roots waiting) (entries pending) allocated
          (.Err .Capacity) false scheduled (roots updated) (entries pending) allocated
        rw [sameRoots]
        exact .capacity rfl rfl
      | true =>
        simp only [ite_true]
        cases scheduled with
        | true =>
          simp only [ite_true]
          step with waitLaw.push updated root (hasSpace rfl) as ⟨saved, appended⟩
          rw [appended, sameRoots]
          exact .retainedVisit rfl rfl rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          step with RuntimeQueue.schedule_spec fifo entries fifoLaw pending allocated .Closure as
            ⟨next, queued, scheduled⟩
          cases next with
          | none =>
            apply (WP.spec_ok _).mpr
            change RequestAt root true false false (roots waiting) (entries pending) allocated
              (.Err .Capacity) false false (roots updated) (entries queued) allocated
            rw [sameRoots, scheduled.2]
            exact .capacity rfl rfl
          | some issued =>
            step with waitLaw.push updated root (hasSpace rfl) as ⟨saved, appended⟩
            rw [appended, sameRoots, scheduled.2]
            exact .newVisit rfl rfl rfl scheduled.1

private theorem RequestAt.agenda {root : Usize} {quiet requested scheduled recorded visiting : Bool}
    {waiting updated : List Usize} {pending queued : List (Ticketed (Work Job Row Reduce Key))}
    {allocated issued : U64} {result : core.result.Result Unit producer.ProducerError}
    (request : RequestAt root quiet requested scheduled waiting pending allocated result recorded visiting
      updated queued issued) :
    (queued = pending ∧ issued = allocated) ∨
      (queued = pending ++ [⟨allocated, .Closure⟩] ∧ issued.val = allocated.val + 1) := by
  cases request with
  | skipped _ | capacity _ _ | retainedVisit _ _ _ => exact .inl ⟨rfl, rfl⟩
  | newVisit _ _ _ increment => exact .inr ⟨rfl, increment⟩

/-- Read the native request from the live closure callback. A failure
while reading the quiet inputs happens before any mutable field is
borrowed. The extracted request gets the actual input, root, and agenda
fields in every other case. -/
structure Readout (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64)
    (rows : S → List Row) (storage : StorageAt service pending) where
  Waiting : Type
  native : component_request.WaitingRoots Waiting
  waiting : S → Waiting
  roots : Waiting → List Usize
  spare : Waiting → Prop
  waitingLaw : WaitingRootsAt native roots spare
  requested : S → Usize → Bool
  scheduled : S → Bool
  frontiers : completion.ReaderFrontiers S Error
  inputs : S → Usize → Option completion.Input × Option completion.Input
  convert : producer.ProducerError → Error
  called : ∀ before root result after, service.closure.component before root result after →
    let (left, right) := inputs before root
    (∃ error, requested before root = false ∧
      completion.quiet_inputs frontiers before left right = .ok (.Err error) ∧
      result = .Err error ∧ after = before) ∨
    ∃ quiet nativeResult,
      (if requested before root then quiet = false else
        ∃ ready, completion.quiet_inputs frontiers before left right = .ok (.Ok ready) ∧ quiet = ready.isSome) ∧
      result = (match nativeResult with | .Ok () => .Ok () | .Err error => .Err (convert error)) ∧
      first after = first before ∧ rows after = rows before ∧
      (∀ table, rowWork service after table = rowWork service before table) ∧
      component_request.request native storage.fifo root quiet (requested before root) (scheduled before)
        (waiting before) (storage.storage before) (allocated before) =
        .ok (nativeResult, requested after root, scheduled after, waiting after, storage.storage after, allocated after)

/-- A successful request can append one unowned visit. A duplicate,
an already scheduled visit, or any error preserves the agenda. -/
theorem Readout.component_with_tickets {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row Reduce Key))} {first allocated : S → U64}
    {rows : S → List Row} {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {root : Usize} {result : core.result.Result Unit Error}
    (requested : service.closure.component before root result after) :
    Frame service pending first allocated rows before after ∧
    (pending after = pending before ∨ pending after = pending before ++ [⟨allocated before, .Closure⟩]) := by
  rcases readout.called before root result after requested with
    ⟨_, _, _, _, rfl⟩ | ⟨quiet, nativeResult, _, _, sameFirst, sameRows, sameCounts, ran⟩
  · exact ⟨⟨.refl, rfl⟩, .inl rfl⟩
  have checked := request_spec readout.native readout.roots readout.waitingLaw
    storage.fifo storage.entries storage.fifoLaw root quiet (readout.requested before root)
    (readout.scheduled before) (readout.waiting before) (storage.storage before) (allocated before)
  rw [ran, WP.spec_ok] at checked
  change RequestAt root quiet (readout.requested before root) (readout.scheduled before)
    (readout.roots (readout.waiting before)) (storage.entries (storage.storage before)) (allocated before)
    nativeResult (readout.requested after root) (readout.scheduled after)
    (readout.roots (readout.waiting after)) (storage.entries (storage.storage after)) (allocated after) at checked
  rw [storage.aligned before, storage.aligned after] at checked
  rcases checked.agenda with ⟨sameQueue, sameAllocated⟩ | ⟨notice, advanced⟩
  · exact ⟨⟨.single (.stable sameFirst sameAllocated sameQueue sameCounts), sameRows⟩, .inl sameQueue⟩
  · exact ⟨⟨.single (.enqueue .Closure sameFirst advanced notice (by simpa [workOwner] using sameCounts)), sameRows⟩,
      .inr notice⟩

theorem Readout.component_with_publications {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row Reduce Key))} {first allocated : S → U64}
    {rows : S → List Row} {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {root : Usize} {result : core.result.Result Unit Error}
    (requested : service.closure.component before root result after) :
    Frame service pending first allocated rows before after ∧
    PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  obtain ⟨frame, unchanged | appended⟩ := readout.component_with_tickets requested
  · exact ⟨frame, .stable unchanged⟩
  · exact ⟨frame, .append appended (by nofun)⟩

theorem Readout.component_frame {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
    {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))} {first allocated : S → U64}
    {rows : S → List Row} {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {root : Usize} {result : core.result.Result Unit Error}
    (requested : service.closure.component before root result after) :
    Frame service pending first allocated rows before after :=
  (readout.component_with_publications requested).1

end RwLogVerified.RuntimeComponentRequest
