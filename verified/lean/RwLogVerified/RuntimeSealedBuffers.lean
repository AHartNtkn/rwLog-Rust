import RwLogVerified.RuntimeComponentSealTrace
import RwLogVerified.RuntimeSnapshot

/-! Native pulses preserve both the closed bit and the retained buffer
of an already sealed producer. Publication uses the producer's actual
closed guard. The result also holds when a pulse latches an error. -/

namespace RwLogVerified.RuntimeSealedBuffers

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (BoundaryAt NativeStep PumpReadout Runs)
open RuntimeProducer (ServiceView)
open RuntimeSealReadout (bit)
open RuntimeSnapshot (PublicationWrites TableRead registryTables)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
variable {pump : queue.Pump S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}

variable (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
local notation "Bit" => bit readout.rootDispatch
local notation "Tables" => registryTables readout.rootDispatch

/-- The leaf guard is read from the same producer cell as the physical
registry bit. A refused lookup has not entered the leaf callback. -/
structure LeafWrites : Prop where
  advanceBit : ∀ before target path phase row result after,
    readout.publication.events.advance before target path phase row result after →
    Bit after target = Bit before target
  commitGuard : ∀ before target path candidate result after,
    readout.publication.events.commit before target path candidate result after →
    after = before ∨ ∃ readers outcome leaves,
      publication.publish_leaf readout.deliveryWork readout.consume.storage.fifo (Bit before target)
        (readout.publication.leaves before target) path (readout.publication.rows before target) readers candidate
        (readout.consume.storage.debt before) target (readout.consume.storage.storage before) (allocated before) =
        .ok (outcome, leaves, readout.publication.rows after target, readout.consume.storage.debt after,
          readout.consume.storage.storage after, allocated after)

def KeepsBit (watched : Usize) (before after : S) : Prop :=
  Bit before watched = true → Bit after watched = true

private theorem KeepsBit.unchanged {watched : Usize} {before after : S}
    (same : Bit after = Bit before) : KeepsBit readout watched before after :=
  fun sealed => (congrFun same watched).trans sealed

private theorem KeepsBit.trans {watched : Usize} {a b c : S}
    (early : KeepsBit readout watched a b) (late : KeepsBit readout watched b c) :
    KeepsBit readout watched a c :=
  fun before => late (early before)

theorem physical_seal_keeps (physical : RuntimeSealReadout.Physical readout.rootDispatch)
    {before after : S} {target watched : Usize} {result : core.result.Result Unit Error}
    (sealed : service.closure.sealTable before target result after) :
    KeepsBit readout watched before after := by
  have receipt := RuntimeSealReadout.seal_bit_spec readout.rootDispatch physical before target watched
  rw [readout.closureSeal _ _ _ _ sealed, WP.spec_ok] at receipt
  intro old
  rcases receipt with unchanged | ⟨_, exactSeal⟩
  · exact unchanged.trans old
  · exact exactSeal.closedAfter

private theorem observer_keeps (physical : RuntimeSealReadout.Physical readout.rootDispatch)
    {before after : S} {target watched : Usize} {result : core.result.Result Bool Error}
    (observed : service.closure.observeRoot before target result after) :
    KeepsBit readout watched before after := by
  intro old
  rcases RuntimeSealReadout.observer_bit readout.rootDispatch physical observed watched with unchanged | ⟨rfl, drain⟩
  · exact unchanged.trans old
  · obtain ⟨output, exactSeal, installed⟩ := drain.sealed
    exact (congrFun installed target).trans exactSeal.closedAfter

theorem checked_keeps (writes : RuntimeSealTrace.ClosureWrites readout)
    {before after : S} {target watched : Usize} {result : core.result.Result Unit Error}
    (checked : service.checked before target result after) :
    KeepsBit readout watched before after := by
  cases checked with
  | sealedFailed _ | alreadySealed _ => exact fun sealed => sealed
  | rootFailed _ observed | rootOwns _ observed => exact observer_keeps readout writes.root observed
  | localCheck _ observed decision =>
    apply (observer_keeps readout writes.root observed).trans readout
    cases decision with
    | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ => exact fun sealed => sealed
    | resume _ _ _ resumed => exact KeepsBit.unchanged readout (writes.resume _ _ _ _ _ resumed)
    | component _ _ _ _ requested => exact KeepsBit.unchanged readout (writes.component _ _ _ _ requested)
    | sealedReady _ _ _ sealed => exact physical_seal_keeps readout writes.root sealed

private theorem dispatch_bit_keeps (writes : RuntimeSealTrace.PumpWrites readout)
    (component : RuntimeComponentSealTrace.Physical readout) {watched : Usize}
    {before after : S} {work : RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key}
    {result : core.result.Result Effect Error}
    (ready : wellFormed before) (dispatched : service.dispatched before work result after) :
    KeepsBit readout watched before after := by
  cases workAt : work with
  | CheckClose target =>
    obtain ⟨_, checked, _⟩ := (readout.handler.notice _ _ _ _).mp (workAt ▸ dispatched)
    exact checked_keeps readout writes.closureWrites checked
  | Consume source reader =>
    exact RuntimeSealTrace.consume_with_bit_frame readout writes.consumer (KeepsBit readout watched)
      (fun _ _ => KeepsBit.unchanged readout) (fun _ _ _ => KeepsBit.trans readout)
      (fun _ _ _ _ tested => checked_keeps readout writes.closureWrites tested) (workAt ▸ dispatched)
  | CloseReaders source next limit =>
    exact RuntimeSealTrace.close_readers_with_bit_frame readout (KeepsBit readout watched)
      (fun _ _ => KeepsBit.unchanged readout) (fun _ _ _ => KeepsBit.trans readout)
      (fun _ _ _ _ tested => checked_keeps readout writes.closureWrites tested)
      writes.resumeReaders ready (workAt ▸ dispatched)
  | Closure =>
    obtain ⟨_, called⟩ := readout.component.dispatched _ _ _ (workAt ▸ dispatched)
    have served := RuntimeComponentSealTrace.service_with_bit_frame readout component (KeepsBit readout watched)
      (fun _ _ => KeepsBit.unchanged readout) (fun _ _ _ => KeepsBit.trans readout)
      (fun _ _ _ _ _ _ _ _ _ _ tested => checked_keeps readout writes.closureWrites tested)
      (fun _ _ _ _ _ _ _ _ _ _ sealed => physical_seal_keeps readout writes.closureWrites.root sealed)
      before ready
    rw [called, WP.spec_ok] at served
    exact served
  | _ => exact KeepsBit.unchanged readout (writes.dispatch _ _ _ _ (by simp [workAt, RuntimeSealTrace.uses_closure]) dispatched)

/-- A ticket may still visit a key cursor for a sealed producer. Its
actual leaf callback rejects the write and preserves the selected rows. -/
theorem publish_keeps_rows (writes : PublicationWrites readout) (leaf : LeafWrites readout)
    {before after : S} {target : Usize} {held : publication.RowPublication Row}
    {result : core.result.Result Effect Error}
    (sealed : Bit before target = true)
    (dispatched : service.dispatched before (.Publish target held) result after) :
    (readout.publication.rows after target).val = (readout.publication.rows before target).val := by
  obtain ⟨_, advance, stepped, read, routed⟩ := readout.publicationAgenda.handled dispatched
  have unchanged := writes.advanceRows _ _ _ _ _ _ _ read
  have locked := (leaf.advanceBit _ _ _ _ _ _ _ read).trans sealed
  cases advance with
  | Err error =>
    obtain ⟨_, rfl⟩ := routed
    exact unchanged
  | Ok next =>
    cases next with
    | some cursor =>
      obtain ⟨_, resumed, _⟩ := routed
      exact (writes.resumeRows _ _ _ _ _ resumed).trans unchanged
    | none =>
      obtain ⟨_, committed, _⟩ := routed
      rcases leaf.commitGuard _ _ _ _ _ _ committed with rfl | ⟨readers, outcome, leaves, called⟩
      · exact unchanged
      · rw [locked, RuntimeDeliveryInvariant.publish_leaf_closed] at called
        have same := congrArg (fun result => result.2.2.1.val) (Result.ok_injective called)
        exact same.symm.trans unchanged

/-- A true physical closed bit entails a registered slot, even if its
already sealed row buffer is empty. -/
theorem registered_of_sealed {state : S} {slot : Usize} (sealed : Bit state slot = true) :
    ∃ entry : TableRead, (Tables state)[slot.val]? = some entry := by
  let sub := readout.rootDispatch.subscription
  cases found : (sub.tables state).val[slot.val]? with
  | none => simp [bit, sub, found] at sealed
  | some raw =>
    refine ⟨⟨sub.demandOf raw, sub.rowsOf raw⟩, ?_⟩
    simp [registryTables, List.getElem?_map, sub, found]

private theorem dispatch_rows_keeps (writes : PublicationWrites readout) (leaf : LeafWrites readout)
    {before after : S} {work : RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key}
    {result : core.result.Result Effect Error} {slot : Usize} {entry : TableRead}
    (sealed : Bit before slot = true) (stored : (Tables before)[slot.val]? = some entry)
    (dispatched : service.dispatched before work result after) :
    (Tables after)[slot.val]? = some entry := by
  cases workAt : work with
  | Publish target held =>
    obtain ⟨demands, others⟩ := writes.publish _ _ _ _ _ (workAt ▸ dispatched)
    have demandAt : ((Tables after)[slot.val]?).map TableRead.demand = some entry.demand := by
      rw [← List.getElem?_map, demands, List.getElem?_map, stored]
      rfl
    obtain ⟨next, now, sameDemand⟩ := Option.map_eq_some_iff.mp demandAt
    have sameRows : next.rows = entry.rows := by
      by_cases selected : slot.val = target.val
      · have sameSlot : slot = target := UScalar.eq_of_val_eq selected
        subst slot
        have keep := publish_keeps_rows readout writes leaf sealed (workAt ▸ dispatched)
        simpa only [writes.readRows after target next now, writes.readRows before target entry stored] using keep
      · have unchanged := others slot.val selected
        rw [now, stored] at unchanged
        exact Option.some.inj unchanged
    have same : next = entry := by cases entry; cases next; simp_all
    exact now.trans (congrArg some same)
  | _ => exact (writes.ordinary _ _ _ _ (by simp [workAt]) dispatched).retains _ _ stored

/-- Retained registry entries at an already sealed slot are invariant
across the actual offer, service, optional retirement and check, and
the failure latch. -/
theorem step (publicationWrites : PublicationWrites readout)
    (sealWrites : RuntimeSealTrace.PumpWrites readout) (componentBits : RuntimeComponentSealTrace.Physical readout)
    (leafWrites : LeafWrites readout)
    (latchBits : ∀ state error effect final, pump.fail state error = .ok (effect, final) → Bit final = Bit state)
    {before after : S}
    (boundary : BoundaryAt service pending first allocated wellFormed failed before)
    (step : NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows before after)
    (slot : Usize) (sealed : Bit before slot = true) :
    Bit after slot = true ∧ (Tables after)[slot.val]? = (Tables before)[slot.val]? := by
  obtain ⟨live, head, running, result, serviced, _, offered, _, executed, returned, _, _⟩ := step
  have offer := readout.offer.offers before boundary.1 (boundary.2.resolve_left (fun fault => live (.inl fault)))
  rw [offered, WP.spec_ok] at offer
  obtain ⟨old, stored⟩ := registered_of_sealed readout sealed
  obtain ⟨updated, next, installed⟩ := readout.offer.installs offered
  have runningBit : Bit running slot = true := by rw [installed, sealWrites.offer _ _ _, sealed]
  have runningRows : (Tables running)[slot.val]? = some old := by
    rw [installed, publicationWrites.offer _ _ _, stored]
  have dispatched {sent : S} {reply : core.result.Result Effect Error}
      (called : service.dispatched running head.work reply sent) :
      Bit sent slot = true ∧ (Tables sent)[slot.val]? = some old :=
    ⟨dispatch_bit_keeps readout sealWrites componentBits offer.1.1 called runningBit,
      dispatch_rows_keeps readout publicationWrites leafWrites runningBit runningRows called⟩
  have servicedFrame : Bit serviced slot = true ∧ (Tables serviced)[slot.val]? = some old := by
    cases executed with
    | dispatchFailed called | unowned _ called | missingOwner _ called _ | underflow _ called _ _ =>
      exact dispatched called
    | retired _ called _ _ retired _ checked =>
      obtain ⟨closedSent, storedSent⟩ := dispatched called
      have stable := sealWrites.retire _ _ _ _ retired
      have closedRetired := (congrFun stable slot).trans closedSent
      have storedRetired := (publicationWrites.retire _ _ _ _ retired).retains _ _ storedSent
      exact ⟨checked_keeps readout sealWrites.closureWrites checked closedRetired,
        (publicationWrites.close _ _ _ _ checked).retains _ _ storedRetired⟩
  rw [stored]
  cases result with
  | Ok _ => exact returned ▸ servicedFrame
  | Err error =>
    obtain ⟨⟨effect, latched⟩, _, _, _⟩ := returned
    rw [latchBits _ _ _ _ latched, publicationWrites.latch _ _ _ _ latched]
    exact servicedFrame

/-- A previously sealed slot has the same retained table after any
finite sequence of native pulses. -/
theorem runs (publicationWrites : PublicationWrites readout)
    (sealWrites : RuntimeSealTrace.PumpWrites readout) (componentBits : RuntimeComponentSealTrace.Physical readout)
    (leafWrites : LeafWrites readout)
    (latchBits : ∀ state error effect final, pump.fail state error = .ok (effect, final) → Bit final = Bit state)
    {before after : S} {count : Nat}
    (path : Runs (fun a b => BoundaryAt service pending first allocated wellFormed failed a ∧
      NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows a b) count before after)
    (slot : Usize) (sealed : Bit before slot = true) :
    Bit after slot = true ∧ (Tables after)[slot.val]? = (Tables before)[slot.val]? := by
  induction path with
  | zero => exact ⟨sealed, rfl⟩
  | snoc _ advanced prior =>
    obtain ⟨closed, kept⟩ := step readout publicationWrites sealWrites componentBits leafWrites latchBits
      advanced.1 advanced.2 slot (prior sealed).1
    exact ⟨closed, kept.trans (prior sealed).2⟩

end RwLogVerified.RuntimeSealedBuffers
