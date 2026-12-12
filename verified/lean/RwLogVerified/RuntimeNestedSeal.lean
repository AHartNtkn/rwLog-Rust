import RwLogVerified.RuntimeSealPrefix

/-! Retain the exact pre-check state in the native consume and reader
notice paths. Only the one actual local check may change a producer bit. -/

namespace RwLogVerified.RuntimeNestedSeal

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (PumpReadout)
open RuntimeProducer (ServiceView)
open RuntimeSealPrefix (Prefix)
open RuntimeSnapshot (RetainedTables registryTables)
open RuntimeSealReadout (bit)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
variable {pump : queue.Pump S (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key))} {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}

variable (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
local notation "Tables" => registryTables readout.rootDispatch
local notation "Bit" => bit readout.rootDispatch
local notation "Steady" => Prefix readout
local notation "Work" => RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key

/-- The dispatch either preserves the old sealed slots throughout or has
exactly one check surrounded by changes that preserve those slots. -/
def ThroughCheck (before after : S) : Prop :=
  Steady before after ∨ ∃ input target reply checked,
    Steady before input ∧ service.checked input target reply checked ∧ Steady checked after

private theorem same (state : S) : Steady state state :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem ThroughCheck.before_steady {before between after : S}
    (earlyFrame : Steady before between) (later : ThroughCheck readout between after) :
    ThroughCheck readout before after := by
  rcases later with steady | ⟨input, target, outcome, checked, early, call, late⟩
  · exact .inl (earlyFrame.trans readout steady)
  · exact .inr ⟨input, target, outcome, checked, earlyFrame.trans readout early, call, late⟩

private theorem ThroughCheck.after_steady {before between after : S}
    (earlier : ThroughCheck readout before between) (suffix : Steady between after) :
    ThroughCheck readout before after := by
  rcases earlier with steady | ⟨input, target, outcome, checked, early, call, late⟩
  · exact .inl (steady.trans readout suffix)
  · exact .inr ⟨input, target, outcome, checked, early, call, late.trans readout suffix⟩

private theorem ThroughCheck.check {input checked : S} {target : Usize} {reply : core.result.Result Unit Error}
    (called : service.checked input target reply checked) : ThroughCheck readout input checked :=
  .inr ⟨input, target, reply, checked, same readout input, called, same readout checked⟩

/-- Raw table projections of the cursor, debt, submission and notice
resumption writes. Existing bit projections cover the same callbacks. -/
structure Writes : Prop where
  reader : ∀ state source cursors,
    RetainedTables (Tables state) (Tables (readout.consume.read.install state source cursors))
  debt : ∀ state remaining, RetainedTables (Tables state) (Tables (readout.consume.read.recordDebt state remaining))
  forward : ∀ before target row, readout.consume.hooks.forward before target row ⦃ out =>
    RetainedTables (Tables before) (Tables out.2) ⦄
  transport : ∀ before target left right row, readout.consume.hooks.transport before target left right row ⦃ out =>
    RetainedTables (Tables before) (Tables out.2) ⦄
  hide : ∀ before target count row, readout.consume.hooks.hide before target count row ⦃ out =>
    RetainedTables (Tables before) (Tables out.2) ⦄
  join : ∀ before target source index left row, readout.consume.hooks.join before target source index left row ⦃ out =>
    RetainedTables (Tables before) (Tables out.2) ⦄
  resume : ∀ before source reader, readout.consume.hooks.resume_reader before source reader ⦃ out =>
    RetainedTables (Tables before) (Tables out.2) ⦄
  resumeNotice : ∀ state source next limit, wellFormed state →
    readout.closeReaders.native.resume_close_readers state source next limit ⦃ out =>
      RetainedTables (Tables state) (Tables out.2) ⦄

/-- The native Consume first records the cursor and submits the row. Its
last relay callback either resumes the reader or checks the actual target. -/
theorem consume (bits : RuntimeSealTrace.ConsumerWrites readout) (writes : Writes readout)
    {before after : S} {source reader : Usize} {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Consume source reader) result after) :
    ThroughCheck readout before after := by
  obtain ⟨_, called⟩ := readout.consume.dispatched before source reader result after dispatched
  have traced := RuntimeRelay.consume_relay_with_payload_check_frame_spec readout.consume.native readout.consume.hooks
    readout.consume.read readout.consume.view readout.consume.readerLaws readout.consume.routeLaws
    Steady (ThroughCheck readout) (same readout) (by intro _ _ steady; exact .inl steady) (by intro _ _ _ a b; exact ThroughCheck.before_steady readout a b)
    ⟨fun state source _ _ cursors _ => .of_retained readout (bits.reader state source cursors) (writes.reader state source cursors),
      fun state remaining => .of_retained readout (bits.debt state remaining) (writes.debt state remaining)⟩
    before source reader (fun _ _ _ _ => by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · intro target _
        apply WP.spec_mono (WP.spec_and (bits.forward _ target _) (writes.forward _ target _))
        exact fun _ ⟨same, tables⟩ => .of_retained readout same tables
      · intro target left right _
        apply WP.spec_mono (WP.spec_and (bits.transport _ target left right _) (writes.transport _ target left right _))
        exact fun _ ⟨same, tables⟩ => .of_retained readout same tables
      · intro target count _
        apply WP.spec_mono (WP.spec_and (bits.hide _ target count _) (writes.hide _ target count _))
        exact fun _ ⟨same, tables⟩ => .of_retained readout same tables
      · intro target source index left
        apply WP.spec_mono (WP.spec_and (bits.join _ target source index left _) (writes.join _ target source index left _))
        exact fun _ ⟨same, tables⟩ => .of_retained readout same tables
      · intro start source reader
        apply WP.spec_mono (WP.spec_and (bits.resume start source reader) (writes.resume start source reader))
        exact fun _ ⟨same, tables⟩ => .of_retained readout same tables
      · intro start target
        apply WP.spec_mono (readout.consume.check start target)
        rintro ⟨_, _⟩ actual
        exact ThroughCheck.check readout actual)
  rw [called, WP.spec_ok] at traced
  exact traced.1

/-- The close notice checks the selected reader, then may enqueue the
next notice without changing the table bits or retained buffers. -/
theorem close_readers (writes : Writes readout)
    (resumeBits : ∀ state source next limit, wellFormed state →
      readout.closeReaders.native.resume_close_readers state source next limit ⦃ out => Bit out.2 = Bit state ⦄)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (valid : wellFormed before) (dispatched : service.dispatched before (.CloseReaders source next limit) result after) :
    ThroughCheck readout before after := by
  obtain ⟨_, called⟩ := readout.closeReaders.dispatched before source next limit result after dispatched
  have traced := readout.closeReaders.service_check_frame_spec readout.handler.check Steady (ThroughCheck readout)
    (same readout) (by intro _ _ steady; exact .inl steady) (by intro _ _ _ a b; exact ThroughCheck.after_steady readout a b) (fun _ _ _ _ => ThroughCheck.check readout)
    (fun state source next limit good =>
      WP.spec_mono (WP.spec_and (resumeBits state source next limit good) (writes.resumeNotice state source next limit good))
        (fun _ ⟨same, tables⟩ => .of_retained readout same tables)) before source next limit valid
  rw [called, WP.spec_ok] at traced
  exact traced

/-- Locate the specific check that changed the watched bit. Steady writes
on either side preserve that bit, including a notice queued afterward. -/
theorem ThroughCheck.changed {before after : S} {watched : Usize}
    (traced : ThroughCheck readout before after)
    (wasOpen : Bit before watched = false) (nowClosed : Bit after watched = true) :
    ∃ input target reply checked, Steady before input ∧ service.checked input target reply checked ∧
      Steady checked after ∧ Bit input watched = false ∧ Bit checked watched = true := by
  rcases traced with steady | ⟨input, target, reply, checked, early, actual, late⟩
  · have fixed := congrFun steady.bits watched
    rw [wasOpen, nowClosed] at fixed
    cases fixed
  · exact ⟨input, target, reply, checked, early, actual, late,
      (congrFun early.bits watched).trans wasOpen, (congrFun late.bits watched).symm.trans nowClosed⟩

/-- Decode that same check, keeping its prefix through the ordinary input
read (or through the controller's Drain input). -/
theorem ThroughCheck.located {before after : S} {watched : Usize}
    (traced : ThroughCheck readout before after) (closure : RuntimeSealTrace.ClosureWrites readout)
    (observer : RuntimeSealPrefix.ObserverTables readout)
    (wasOpen : Bit before watched = false) (nowClosed : Bit after watched = true) :
    ∃ input reply checked site, Steady before input ∧
      RuntimeSealPrefix.LocatedSeal readout watched input reply checked site ∧ Steady checked after ∧
      Steady before (RuntimeSealPrefix.readState site) := by
  obtain ⟨input, requested, reply, checked, early, actual, late, old, new⟩ :=
    traced.changed readout wasOpen nowClosed
  rcases RuntimeSealPrefix.checked_with_prefix readout closure observer watched actual with fixed | ⟨rfl, site, located⟩
  · rw [old, new] at fixed
    cases fixed
  · exact ⟨input, reply, checked, site, early, located, late,
      early.trans readout (located.prefix readout)⟩

/-- Only these unowned work items can invoke the nested check APIs. -/
def Nested (work : Work) : Prop :=
  match work with | .Consume _ _ | .CloseReaders _ _ _ => True | _ => False

/-- The actual work and native dispatch identify the sole checked seal
inside a consume or reader-close notice. -/
theorem dispatch_located (bits : RuntimeSealTrace.PumpWrites readout) (writes : Writes readout)
    (observer : RuntimeSealPrefix.ObserverTables readout)
    {before after : S} {watched : Usize} {work : Work} {result : core.result.Result Effect Error}
    (ready : wellFormed before)
    (nested : Nested work)
    (actual : service.dispatched before work result after)
    (wasOpen : Bit before watched = false) (nowClosed : Bit after watched = true) :
    ∃ input reply checked site, Steady before input ∧
      RuntimeSealPrefix.LocatedSeal readout watched input reply checked site ∧ Steady checked after ∧
      Steady before (RuntimeSealPrefix.readState site) := by
  have traced : ThroughCheck readout before after := by
    cases work with
    | Consume _ _ => exact consume readout bits.consumer writes actual
    | CloseReaders _ _ _ => exact close_readers readout writes bits.resumeReaders ready actual
    | _ => exact nested.elim
  exact traced.located readout bits.closureWrites observer wasOpen nowClosed

/-- The popped credit begins with the same sealed slots as its boundary.
Consume and CloseReaders are unowned, so this dispatch cannot be followed
by an independent post-retirement check. -/
theorem service_located (publication : RuntimeSnapshot.PublicationWrites readout)
    (bits : RuntimeSealTrace.PumpWrites readout) (writes : Writes readout)
    (observer : RuntimeSealPrefix.ObserverTables readout)
    {before running after : S} {watched : Usize} {work : Work} {result : core.result.Result Effect Error}
    (ready : wellFormed running) (nested : Nested work)
    (offered : pump.offer before = .ok (.Ready work, running))
    (serviced : RuntimeProducer.ServiceStep service running work invalid result after)
    (wasOpen : Bit before watched = false) (nowClosed : Bit after watched = true) :
    ∃ input reply checked site, Steady before input ∧
      RuntimeSealPrefix.LocatedSeal readout watched input reply checked site ∧ Steady checked after ∧
      Steady before (RuntimeSealPrefix.readState site) := by
  have owner : service.owner work = none := by
    rw [readout.owns]
    cases work <;> simp_all [Nested, RuntimeProducer.workOwner]
  have actual : service.dispatched running work result after := by
    cases serviced with
    | dispatchFailed called | unowned _ called => exact called
    | missingOwner selected _ _ | underflow selected _ _ _ | retired selected _ _ _ _ _ _ =>
      rw [owner] at selected
      cases selected
  have offeredFrame := RuntimeSealPrefix.offer_prefix readout publication bits offered
  have openRunning := (congrFun offeredFrame.bits watched).trans wasOpen
  obtain ⟨input, reply, checked, site, beforeInput, located, afterChecked, untilRead⟩ :=
    dispatch_located readout bits writes observer ready nested actual openRunning nowClosed
  exact ⟨input, reply, checked, site, offeredFrame.trans readout beforeInput, located, afterChecked,
    offeredFrame.trans readout untilRead⟩

end RwLogVerified.RuntimeNestedSeal
