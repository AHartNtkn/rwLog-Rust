import RwLogVerified.RuntimeSealTrace

/-! The native component visit either reaches its own seal or retries
the ordinary closure check. Keep the exact event that selected either branch. -/

namespace RwLogVerified.RuntimeComponentSealTrace

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (PumpReadout)
open RuntimeProducer (ServiceView)
open RuntimeSealReadout (bit)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
variable {pump : queue.Pump S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}

variable (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)

local notation "Bit" => bit readout.rootDispatch
local notation "Component" => readout.component

/-- The state updates of the component tracker preserve the producer bits.
The bit-changing callbacks are checked separately from these writes. -/
structure Physical : Prop where
  stamp : RuntimeComponent.StampFrame (Component).graph Bit
  retain : ∀ before probe after, (Component).requestView.retained before probe after → Bit after = Bit before
  release : ∀ before target after, (Component).requestView.released before target after → Bit after = Bit before
  takeActive : ∀ before, wellFormed before → (Component).native.take_active_component before ⦃ out =>
    Bit out.2 = Bit before ⦄
  takeWaiting : ∀ before, wellFormed before → (Component).native.take_waiting_component before ⦃ out =>
    Bit out.2 = Bit before ⦄
  clear : ∀ before, wellFormed before → (Component).native.clear_component_ticket before ⦃ after =>
    Bit after = Bit before ⦄
  schedule : ∀ before, wellFormed before → (Component).native.schedule_component_visit before ⦃ out =>
    Bit out.2 = Bit before ⦄

theorem service_with_bit_frame (writes : Physical readout) (frame : S → S → Prop)
    (keeps : ∀ before after, Bit after = Bit before → frame before after)
    (compose : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (retry : ∀ before probe stamped next target released result after,
      completion.service_component (Component).graph before probe = .ok (.Ok (.Retry target), stamped, next) →
      (Component).requestView.released stamped target released →
      service.checked released target result after → frame released after)
    (sealComponent : ∀ before probe stamped next target released result after,
      completion.service_component (Component).graph before probe = .ok (.Ok (.Sealed target), stamped, next) →
      (Component).requestView.released stamped target released →
      service.closure.sealTable released target result after → frame released after)
    (before : S) (ready : wellFormed before) :
    completion.service_component_ticket (Component).graph readout.closing (Component).requests
      (Component).native (Component).conversion before invalid ⦃ out =>
        frame before out.2 ⦄ := by
  have frames : RuntimeComponentDispatch.ExactFrames readout.component frame :=
    { Snapshot := Usize → Bool
      snapshot := Bit
      stamp := writes.stamp
      stamped := fun _ _ _ same => keeps _ _ same
      retain := fun _ _ _ kept => keeps _ _ (writes.retain _ _ _ kept)
      release := fun _ _ _ freed => keeps _ _ (writes.release _ _ _ freed)
      takeActive := fun _ good => WP.spec_mono (writes.takeActive _ good) (fun _ kept => keeps _ _ kept)
      takeWaiting := fun _ good => WP.spec_mono (writes.takeWaiting _ good) (fun _ kept => keeps _ _ kept)
      clear := fun _ good => WP.spec_mono (writes.clear _ good) (fun _ kept => keeps _ _ kept)
      schedule := fun _ good => WP.spec_mono (writes.schedule _ good) (fun _ kept => keeps _ _ kept)
      retry := retry
      sealComponent := sealComponent }
  exact (Component).service_exact_frame_spec (frame := frame) readout.handler.check compose frames before ready

end RwLogVerified.RuntimeComponentSealTrace
