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

end RwLogVerified.RuntimeSealTrace
