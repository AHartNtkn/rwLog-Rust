import RwLogVerified.RuntimeAdvance

/-! Closure notices and component probes preserve the origin of queued
kernel and reduction work through the actual callbacks, including refusals. -/

namespace RwLogVerified.RuntimeClosureKernels

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (PumpReadout)
open RuntimeProducer (ServiceView)
open RuntimeRootDispatch (admit_no_kernel_or_reduction append_no_kernel_or_reduction)
open RuntimeConsume (NoKernel NoReduction)
open RuntimeSubscription (NoKernelOrReduction)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer

variable {pump : queue.Pump S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error} {service : ServiceView S (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key))} {first allocated : S → U64}
  {rows : S → List Row} {wellFormed failed closed : S → Prop} {invalid : Error}

theorem sealed_no_kernel_or_reduction
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {table : Usize} {result : core.result.Result Unit Error}
    (sealed : service.closure.sealTable before table result after) :
    NoKernelOrReduction (pending before) (pending after) := by
  have unchanged := readout.rootDispatch.seal_no_kernel_or_reduction before table
  rw [readout.closureSeal _ _ _ _ sealed, WP.spec_ok] at unchanged
  exact unchanged

theorem checked_no_kernel_or_reduction
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (before : S) (table : Usize) (result : core.result.Result Unit Error) (after : S)
    (checked : service.checked before table result after) :
    NoKernelOrReduction (pending before) (pending after) := by
  cases checked with
  | sealedFailed _ | alreadySealed _ => exact .stable rfl
  | rootFailed _ observed | rootOwns _ observed =>
    exact readout.rootDispatch.observe_no_kernel_or_reduction observed
  | localCheck _ observed decision =>
    apply (readout.rootDispatch.observe_no_kernel_or_reduction observed).trans
    cases decision with
    | pending _ | probeFailed _ _ | probeWait _ _ _ | inputsFailed _ _ _ => exact .stable rfl
    | resume _ _ _ resumed =>
      have issued := (readout.resume.resume_with_ticket resumed).2
      cases result with
      | Err _ => exact .stable issued.1
      | Ok _ => exact append_no_kernel_or_reduction issued.1 (by nofun) (by nofun)
    | component _ _ _ _ requested =>
      rcases (readout.componentRequest.component_with_tickets requested).2 with stable | appended
      · exact .stable stable
      · exact append_no_kernel_or_reduction appended (by nofun) (by nofun)
    | sealedReady _ _ _ sealed => exact sealed_no_kernel_or_reduction readout sealed

theorem close_readers_no_kernel_or_reduction
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (ready : wellFormed before) (dispatched : service.dispatched before (.CloseReaders source next limit) result after) :
    NoKernelOrReduction (pending before) (pending after) := by
  obtain ⟨_, called⟩ := readout.closeReaders.dispatched before source next limit result after dispatched
  have native := readout.closeReaders.service_frame_spec readout.handler.check
    (fun prior final => NoKernelOrReduction (pending prior) (pending final))
    (fun _ => .stable rfl) (by
      intro _ _ _ early late
      exact early.trans late)
    (checked_no_kernel_or_reduction readout) (fun state source next limit healthy => by
      apply WP.spec_mono (readout.closeReaders.resume state source next limit healthy)
      rintro ⟨_, after⟩ ⟨_, _, _, _, admitted⟩
      exact admit_no_kernel_or_reduction readout.consume.storage admitted (by nofun) (by nofun))
    before source next limit ready
  rw [called, WP.spec_ok] at native
  exact native

theorem component_no_kernel_or_reduction
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {result : core.result.Result Effect Error}
    (ready : wellFormed before) (dispatched : service.dispatched before .Closure result after) :
    NoKernelOrReduction (pending before) (pending after) := by
  obtain ⟨_, called⟩ := readout.component.dispatched before result after dispatched
  let frame := fun prior final => NoKernelOrReduction (pending prior) (pending final)
  have native := readout.component.service_frame_spec readout.handler.check (frame := frame) (by
      intro _ _ _ early late
      exact early.trans late)
    ⟨fun _ _ stable => .stable stable.pending,
      fun before ready => by
        apply WP.spec_mono (readout.component.schedule before ready)
        rintro ⟨_, after⟩ ⟨_, _, _, _, admitted⟩
        exact admit_no_kernel_or_reduction readout.consume.storage admitted (by nofun) (by nofun),
      checked_no_kernel_or_reduction readout, fun _ _ _ _ sealed => sealed_no_kernel_or_reduction readout sealed⟩ before ready
  rw [called, WP.spec_ok] at native
  exact native

theorem sealed_no_kernels
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {table : Usize} {result : core.result.Result Unit Error}
    (sealed : service.closure.sealTable before table result after) :
    NoKernel (pending before) (pending after) :=
  (sealed_no_kernel_or_reduction readout sealed).noKernel

theorem sealed_no_reductions
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {table : Usize} {result : core.result.Result Unit Error}
    (sealed : service.closure.sealTable before table result after) :
    NoReduction (pending before) (pending after) :=
  (sealed_no_kernel_or_reduction readout sealed).noReduction

theorem checked_no_kernels
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (before : S) (table : Usize) (result : core.result.Result Unit Error) (after : S)
    (checked : service.checked before table result after) :
    NoKernel (pending before) (pending after) :=
  (checked_no_kernel_or_reduction readout before table result after checked).noKernel

theorem checked_no_reductions
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (before : S) (table : Usize) (result : core.result.Result Unit Error) (after : S)
    (checked : service.checked before table result after) :
    NoReduction (pending before) (pending after) :=
  (checked_no_kernel_or_reduction readout before table result after checked).noReduction

theorem close_readers_no_kernels
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (ready : wellFormed before) (dispatched : service.dispatched before (.CloseReaders source next limit) result after) :
    NoKernel (pending before) (pending after) :=
  (close_readers_no_kernel_or_reduction readout ready dispatched).noKernel

theorem close_readers_no_reductions
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (ready : wellFormed before) (dispatched : service.dispatched before (.CloseReaders source next limit) result after) :
    NoReduction (pending before) (pending after) :=
  (close_readers_no_kernel_or_reduction readout ready dispatched).noReduction

theorem component_no_kernels
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {result : core.result.Result Effect Error}
    (ready : wellFormed before) (dispatched : service.dispatched before .Closure result after) :
    NoKernel (pending before) (pending after) :=
  (component_no_kernel_or_reduction readout ready dispatched).noKernel

theorem component_no_reductions
    (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    {before after : S} {result : core.result.Result Effect Error}
    (ready : wellFormed before) (dispatched : service.dispatched before .Closure result after) :
    NoReduction (pending before) (pending after) :=
  (component_no_kernel_or_reduction readout ready dispatched).noReduction

end RwLogVerified.RuntimeClosureKernels
