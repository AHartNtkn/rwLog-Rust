import RwLogVerified.RuntimeSealTrace

/-! The native component visit either reaches its own seal or retries
the ordinary closure check. Keep the exact event that selected either branch. -/

namespace RwLogVerified.RuntimeComponentSealTrace

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (PumpReadout)
open RuntimeProducer (ServiceView)
open RuntimeSealReadout (NativeSealAt bit seal_bit_spec)
open RuntimeSealTrace (Explains ClosureWrites CheckedSeal)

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

inductive Site (S : Type) where
  | checked (site : RuntimeSealTrace.CheckSite S)
  | direct (before stamped released sealed : S)

inductive Origin (watched : Usize) : Site S → Prop where
  | retry {site before stamped released after probe next target result} :
      completion.service_component (Component).graph before probe = .ok (.Ok (.Retry target), stamped, next) →
      (Component).requestView.released stamped target released →
      service.checked released target result after →
      CheckedSeal readout watched site → Origin watched (.checked site)
  | sealed {before stamped released after probe next result} :
      completion.service_component (Component).graph before probe = .ok (.Ok (.Sealed watched), stamped, next) →
      (Component).requestView.released stamped watched released →
      service.closure.sealTable released watched result after →
      NativeSealAt readout.rootDispatch released watched after → Origin watched (.direct before stamped released after)

set_option maxHeartbeats 1000000 in
/-- The actual component service preserves the chosen event on both
native outcomes, including a later error scheduling its successor. -/
theorem service_spec (writes : Physical readout) (closure : ClosureWrites readout) (watched : Usize)
    (before : S) (ready : wellFormed before) :
    completion.service_component_ticket (Component).graph readout.closing (Component).requests
      (Component).native (Component).conversion before invalid ⦃ out =>
        Explains readout watched (∃ site, Origin readout watched site) before out.2 ⦄ := by
  let frame := Explains readout watched (∃ site, Origin readout watched site)
  have frames : RuntimeComponentDispatch.ExactFrames readout.component frame :=
    { Snapshot := Usize → Bool
      snapshot := Bit
      stamp := writes.stamp
      stamped := fun _ _ _ same => .inl (congrFun same watched)
      retain := fun _ _ _ kept => .inl (congrFun (writes.retain _ _ _ kept) watched)
      release := fun _ _ _ freed => .inl (congrFun (writes.release _ _ _ freed) watched)
      takeActive := fun _ good => WP.spec_mono (writes.takeActive _ good) (fun _ kept => .inl (congrFun kept watched))
      takeWaiting := fun _ good => WP.spec_mono (writes.takeWaiting _ good) (fun _ kept => .inl (congrFun kept watched))
      clear := fun _ good => WP.spec_mono (writes.clear _ good) (fun _ kept => .inl (congrFun kept watched))
      schedule := fun _ good => WP.spec_mono (writes.schedule _ good) (fun _ kept => .inl (congrFun kept watched))
      retry := fun _ _ _ _ _ _ _ _ ran freed checked =>
        (RuntimeSealTrace.checked readout closure watched checked).mono readout (fun ⟨_, located⟩ => ⟨_, .retry ran freed checked located⟩)
      sealComponent := fun _ _ _ _ target released _ _ ran freed sealed => by
        have exactBit := seal_bit_spec readout.rootDispatch closure.root released target watched
        rw [readout.closureSeal _ _ _ _ sealed, WP.spec_ok] at exactBit
        rcases exactBit with unchanged | ⟨rfl, exactSeal⟩
        · exact .inl unchanged
        · exact .inr ⟨_, .sealed ran freed sealed exactSeal⟩ }
  have compose : ∀ ⦃a b c⦄, frame a b → frame b c → frame a c := by
    intro a b c early late
    exact Explains.trans readout early late
  exact (Component).service_exact_frame_spec (frame := frame) readout.handler.check compose frames before ready

theorem of_native (writes : Physical readout) (closure : ClosureWrites readout) (watched : Usize)
    {before after : S} {result : core.result.Result Unit Error}
    (ready : wellFormed before)
    (native : completion.service_component_ticket (Component).graph readout.closing (Component).requests
      (Component).native (Component).conversion before invalid = .ok (result, after))
    (openBefore : Bit before watched = false) (closedAfter : Bit after watched = true) :
    ∃ site, Origin readout watched site := by
  have traced := service_spec readout writes closure watched before ready
  rw [native, WP.spec_ok] at traced
  exact traced.resolve_left (by simp [openBefore, closedAfter])

end RwLogVerified.RuntimeComponentSealTrace
