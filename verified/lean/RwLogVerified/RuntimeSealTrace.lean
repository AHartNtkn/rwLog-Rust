import RwLogVerified.RuntimeSealReadout

/-! Infer the origin of the first physical root seal from the actual
work offered and the Rust closure callbacks serviced by that credit. -/

namespace RwLogVerified.RuntimeSealTrace

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (PumpReadout)
open RuntimeProducer (ServiceView)
open RuntimeSealReadout (Physical NativeSealAt DrainAt bit observer_bit seal_bit_spec)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer

variable {pump : queue.Pump S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}

variable (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
local notation "Root" => readout.rootDispatch
local notation "Bit" => bit readout.rootDispatch
local notation "Work" => RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key

structure ClosureWrites : Prop where
  root : Physical readout.rootDispatch
  resume : ∀ before target instruction result after, service.closure.resume before target instruction result after →
    Bit after = Bit before
  component : ∀ before target result after, service.closure.component before target result after →
    Bit after = Bit before

/-- A checked local seal reads the installed readiness gate and calls
the ordinary producer seal in the exact state returned by the observer. -/
structure OrdinaryAt (before opened after : S) (target : Usize) : Prop where
  unsealed : service.closure.sealed before target = .Ok false
  observed : service.closure.observeRoot before target (.Ok false) opened
  noProbe : service.closure.localProbe opened target = .Ok none
  ready : ∃ join left right,
    service.closure.inputs opened target = .Ok (join, left, right) ∧
    RuntimeCompletion.Ready (service.closure.pending opened target).val join left right
  sealed : service.closure.sealTable opened target (.Ok ()) after
  native : NativeSealAt readout.rootDispatch opened target after

inductive CheckSite (S : Type) where
  | drain (before observed : S)
  | ordinary (before opened sealed : S)

inductive CheckedSeal (target : Usize) : CheckSite S → Prop where
  | drain {before observed final reported reply} :
      service.checked before target reported final → DrainAt readout.rootDispatch before target reply observed →
      CheckedSeal target (.drain before observed)
  | ordinary {before opened after} : OrdinaryAt readout before opened after target →
      CheckedSeal target (.ordinary before opened after)

/-- If a callback changes the watched bit, the specific admission that
can close it was visible in the callback trace. -/
def Explains (target : Usize) (cause : Prop) (before after : S) : Prop :=
  Bit after target = Bit before target ∨ cause

theorem Explains.stable {target : Usize} {cause : Prop} {before after : S}
    (same : Bit after target = Bit before target) : Explains readout target cause before after :=
  .inl same

theorem Explains.trans {target : Usize} {cause : Prop} {before between after : S}
    (early : Explains readout target cause before between) (late : Explains readout target cause between after) :
    Explains readout target cause before after := by
  rcases late with same | origin
  · exact early.imp (same.trans ·) id
  · exact .inr origin

theorem Explains.mono {target : Usize} {cause wider : Prop} {before after : S}
    (trace : Explains readout target cause before after) (cast : cause → wider) :
    Explains readout target wider before after :=
  trace.imp id cast

theorem checked (physical : ClosureWrites readout) (watched : Usize)
    {before after : S} {target : Usize} {result : core.result.Result Unit Error}
    (tested : service.checked before target result after) :
    Explains readout watched (∃ site, CheckedSeal readout watched site) before after := by
  cases tested with
  | sealedFailed _ | alreadySealed _ => exact .inl rfl
  | rootFailed old observed =>
    rcases observer_bit readout.rootDispatch physical.root observed watched with unchanged | ⟨rfl, drained⟩
    · exact .inl unchanged
    · exact .inr ⟨_, .drain (.rootFailed old observed) drained⟩
  | rootOwns old observed =>
    rcases observer_bit readout.rootDispatch physical.root observed watched with unchanged | ⟨rfl, drained⟩
    · exact .inl unchanged
    · exact .inr ⟨_, .drain (.rootOwns old observed) drained⟩
  | @localCheck opened reply final old observed localStep =>
    rcases observer_bit readout.rootDispatch physical.root observed watched with unchanged | ⟨rfl, drained⟩
    · cases localStep with
      | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ => exact .inl unchanged
      | resume _ _ _ resumed => exact .inl ((congrFun (physical.resume _ _ _ _ _ resumed) watched).trans unchanged)
      | component _ _ _ _ requested => exact .inl ((congrFun (physical.component _ _ _ _ requested) watched).trans unchanged)
      | sealedReady noProbe inputs ready sealed =>
        have native := seal_bit_spec readout.rootDispatch physical.root opened target watched
        have called := readout.closureSeal _ _ _ _ sealed
        rw [called, WP.spec_ok] at native
        rcases native with same | ⟨rfl, exactSeal⟩
        · exact .inl (same.trans unchanged)
        · have replied := Prod.mk.inj (Result.ok_injective (called.symm.trans exactSeal.call))
          cases replied.1
          exact .inr ⟨_, .ordinary ⟨old, observed, noProbe, ⟨_, _, _, inputs, ready⟩, sealed, exactSeal⟩⟩
    · exact .inr ⟨_, .drain (.localCheck old observed localStep) drained⟩

/-- Fields changed by native delivery outside its target check. -/
structure ConsumerWrites : Prop where
  reader : ∀ state source cursors, Bit (readout.consume.read.install state source cursors) = Bit state
  debt : ∀ state remaining, Bit (readout.consume.read.recordDebt state remaining) = Bit state
  forward : ∀ before target row, readout.consume.hooks.forward before target row ⦃ out => Bit out.2 = Bit before ⦄
  transport : ∀ before target left right row, readout.consume.hooks.transport before target left right row
    ⦃ out => Bit out.2 = Bit before ⦄
  hide : ∀ before target count row, readout.consume.hooks.hide before target count row ⦃ out => Bit out.2 = Bit before ⦄
  join : ∀ before target source index left row, readout.consume.hooks.join before target source index left row
    ⦃ out => Bit out.2 = Bit before ⦄
  resume : ∀ before source reader, readout.consume.hooks.resume_reader before source reader ⦃ out =>
    Bit out.2 = Bit before ⦄

theorem consume_with_bit_frame (writes : ConsumerWrites readout) (frame : S → S → Prop)
    (keeps : ∀ before after, Bit after = Bit before → frame before after)
    (compose : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (check : ∀ before target result after, service.checked before target result after → frame before after)
    {before after : S} {source reader : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Consume source reader) result after) :
    frame before after := by
  obtain ⟨_, called⟩ := readout.consume.dispatched before source reader result after dispatched
  have traced := RuntimeRelay.consume_relay_with_payload_frame_spec readout.consume.native readout.consume.hooks
    readout.consume.read readout.consume.view readout.consume.readerLaws readout.consume.routeLaws frame
    (fun state => keeps state state rfl) compose
    ⟨fun state source _ _ cursors _ => keeps _ _ (writes.reader state source cursors),
      fun state remaining => keeps _ _ (writes.debt state remaining)⟩ before source reader (fun _ _ _ _ => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro target _
        exact WP.spec_mono (writes.forward _ target _) (fun _ same => keeps _ _ same)
      · intro target left right _
        exact WP.spec_mono (writes.transport _ target left right _) (fun _ same => keeps _ _ same)
      · intro target count _
        exact WP.spec_mono (writes.hide _ target count _) (fun _ same => keeps _ _ same)
      · intro target source index left
        exact WP.spec_mono (writes.join _ target source index left _) (fun _ same => keeps _ _ same)
      · intro start owner next
        exact WP.spec_mono (writes.resume start owner next) (fun _ same => keeps _ _ same)
      · intro start target
        apply WP.spec_mono (readout.consume.check start target)
        rintro ⟨_, _⟩ step
        exact check _ _ _ _ step)
  rw [called, WP.spec_ok] at traced
  exact traced.1

theorem consume (physical : ClosureWrites readout) (writes : ConsumerWrites readout) (watched : Usize)
    {before after : S} {source reader : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Consume source reader) result after) :
    Explains readout watched (∃ site, CheckedSeal readout watched site) before after :=
  consume_with_bit_frame readout writes (Explains readout watched (∃ site, CheckedSeal readout watched site))
    (fun _ _ same => .inl (congrFun same watched)) (fun _ _ _ => Explains.trans readout)
    (fun _ _ _ _ tested => checked readout physical watched tested) dispatched

theorem close_readers_with_bit_frame (frame : S → S → Prop)
    (keeps : ∀ before after, Bit after = Bit before → frame before after)
    (compose : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (check : ∀ before target result after, service.checked before target result after → frame before after)
    (resume : ∀ state source next limit, wellFormed state →
      readout.closeReaders.native.resume_close_readers state source next limit ⦃ out => Bit out.2 = Bit state ⦄)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (valid : wellFormed before) (dispatched : service.dispatched before (.CloseReaders source next limit) result after) :
    frame before after := by
  obtain ⟨_, called⟩ := readout.closeReaders.dispatched before source next limit result after dispatched
  have traced := readout.closeReaders.service_frame_spec readout.handler.check
    frame (fun state => keeps state state rfl) compose check
    (fun state source next limit good => WP.spec_mono (resume state source next limit good)
      (fun _ same => keeps _ _ same)) before source next limit valid
  rw [called, WP.spec_ok] at traced
  exact traced

theorem close_readers (physical : ClosureWrites readout) (watched : Usize)
    (resume : ∀ state source next limit, wellFormed state →
      readout.closeReaders.native.resume_close_readers state source next limit ⦃ out => Bit out.2 = Bit state ⦄)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (valid : wellFormed before) (dispatched : service.dispatched before (.CloseReaders source next limit) result after) :
    Explains readout watched (∃ site, CheckedSeal readout watched site) before after :=
  close_readers_with_bit_frame readout (Explains readout watched (∃ site, CheckedSeal readout watched site))
    (fun _ _ same => .inl (congrFun same watched)) (fun _ _ _ => Explains.trans readout)
    (fun _ _ _ _ tested => checked readout physical watched tested) resume valid dispatched

/-- A native work item can invoke a closure callback during its dispatch
or as the post-retirement check. -/
inductive Origin (watched : Usize) (running final : S) (work : Work) : Option (CheckSite S) → Prop where
  | retired {site sent opened owner remaining result effect} :
      service.dispatched running work (.Ok effect) sent →
      service.installed sent owner remaining opened →
      service.checked opened owner result final →
      CheckedSeal readout watched site → Origin watched running final work (some site)
  | direct {site target result sent} :
      work = .CheckClose target →
      service.checked running target result sent →
      CheckedSeal readout watched site → Origin watched running final work (some site)
  | consume {site source reader result sent} :
      work = .Consume source reader →
      service.dispatched running work result sent →
      CheckedSeal readout watched site → Origin watched running final work (some site)
  | closeReaders {site source next limit result sent} :
      work = .CloseReaders source next limit →
      service.dispatched running work result sent →
      CheckedSeal readout watched site → Origin watched running final work (some site)
  | componentVisit {result native sent} :
      work = .Closure →
      service.dispatched running work result sent →
      completion.service_component_ticket readout.component.graph readout.closing readout.component.requests
        readout.component.native readout.component.conversion running invalid = .ok (native, sent) →
      Bit running watched = false → Bit sent watched = true →
      Origin watched running final work none

def uses_closure (work : Work) : Prop :=
  match work with
  | .CheckClose _ | .Consume _ _ | .CloseReaders _ _ _ | .Closure => True
  | _ => False

/-- These are physical projections of mutations other than sealing.
In particular, copying a retained row only admits publication work and
updates the controller's phase. The subsequent retirement can seal. -/
structure PumpWrites : Prop where
  closureWrites : ClosureWrites readout
  consumer : ConsumerWrites readout
  offer : ∀ before updated next, Bit (readout.offer.install before updated next) = Bit before
  dispatch : ∀ before work result after, ¬ uses_closure work →
    service.dispatched before work result after → Bit after = Bit before
  retire : ∀ before owner remaining after, service.installed before owner remaining after →
    Bit after = Bit before
  resumeReaders : ∀ state source next limit, wellFormed state →
    readout.closeReaders.native.resume_close_readers state source next limit ⦃ out => Bit out.2 = Bit state ⦄

/-- A serviced credit that newly seals a physical slot identifies the
actual head, the phase of its closure, and the exact checked seal. -/
theorem of_service (writes : PumpWrites readout) (watched : Usize)
    {before running after : S} {work : Work} {result : core.result.Result Effect Error}
    (healthy : wellFormed running)
    (offered : pump.offer before = .ok (.Ready work, running))
    (serviced : RuntimeProducer.ServiceStep service running work invalid result after)
    (openBefore : Bit before watched = false) (closedAfter : Bit after watched = true) :
    ∃ site, Origin readout watched running after work site := by
  obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
  have stillOpen : Bit running watched = false := by
    rw [installed, writes.offer _ _ _, openBefore]
  have dispatch {reply : core.result.Result Effect Error} {sent : S}
      (actual : service.dispatched running work reply sent) :
      Explains readout watched (∃ site, Origin readout watched running after work site) running sent := by
    cases workAt : work with
    | CheckClose target =>
      obtain ⟨_, check, _⟩ := (readout.handler.notice _ _ _ _).mp (workAt ▸ actual)
      exact (checked readout writes.closureWrites watched check).mono readout (fun ⟨site, sealed⟩ => ⟨some site, .direct rfl check sealed⟩)
    | Consume source reader =>
      exact (consume readout writes.closureWrites writes.consumer watched (workAt ▸ actual)).mono readout
        (fun ⟨site, sealed⟩ => ⟨some site, .consume rfl (workAt ▸ actual) sealed⟩)
    | CloseReaders source next limit =>
      exact (close_readers readout writes.closureWrites watched writes.resumeReaders healthy (workAt ▸ actual)).mono readout
        (fun ⟨site, sealed⟩ => ⟨some site, .closeReaders rfl (workAt ▸ actual) sealed⟩)
    | Closure =>
      cases sentBit : Bit sent watched with
      | false => exact .inl (sentBit.trans stillOpen.symm)
      | true =>
        obtain ⟨_, called⟩ := readout.component.dispatched _ _ _ (workAt ▸ actual)
        exact .inr ⟨none, .componentVisit rfl (workAt ▸ actual) called stillOpen sentBit⟩
    | _ => exact .inl (congrFun (writes.dispatch _ _ _ _ (by simp [workAt, uses_closure]) actual) watched)
  have resulting : Explains readout watched (∃ site, Origin readout watched running after work site) running after := by
    cases serviced with
    | dispatchFailed actual | unowned _ actual | missingOwner _ actual _ | underflow _ actual _ _ =>
      exact dispatch actual
    | @retired produced sent owner prior remaining opened reply _ claim actual counted decrement retired update check =>
      have retiredFrame : Explains readout watched (∃ site, Origin readout watched running after work site) sent opened :=
        .inl (congrFun (writes.retire _ _ _ _ retired) watched)
      exact ((dispatch actual).trans readout retiredFrame).trans readout
        ((checked readout writes.closureWrites watched check).mono readout (fun ⟨site, sealed⟩ => ⟨some site, .retired actual retired check sealed⟩))
  exact resulting.resolve_left (by simp [stillOpen, closedAfter])

end RwLogVerified.RuntimeSealTrace
