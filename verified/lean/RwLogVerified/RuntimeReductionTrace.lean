import RwLogVerified.RuntimeKernelTrace

/-! Native reduction admission keeps the accepted row. A pending step
replaces the physical ticket and retains the logical reduction ID. -/

namespace RwLogVerified.RuntimeReductionTrace

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (NativeStep PumpReadout)
open RuntimeConsume (IsReductionTicket ReductionDelta NoReduction)
open RuntimeKernelTrace (activationWork)
open RuntimeProducer (ServiceView)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
local notation "Reduction" => reduction.ReductionJob ReductionState
local notation "Work" => RuntimeConsume.Work Job Row Reduction Key

variable {pump : queue.Pump S (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {wellFormed failed closed : S → Prop} {invalid : Error}

/-- A new ticket is tied to the exact work offered in the same credit. -/
inductive Born (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (before : S) : queue.Ticketed Work → Prop where
  | activation {running : S} {target : Usize} {resolved : Option Usize} {ticket : queue.Ticketed Work} :
      pump.offer before = .ok (.Ready (activationWork target resolved), running) →
      readout.activation.UnitReductionOrigin running target resolved ticket →
      Born readout before ticket
  | kernel {running sent : S} {target : Usize} {stamp id : U64} {job : Job} {enforce : Bool}
      {ticket : queue.Ticketed Work} :
      (⟨stamp, .Kernel target id job enforce⟩ : queue.Ticketed Work) ∈ pending before →
      pump.offer before = .ok (.Ready (.Kernel target id job enforce), running) →
      readout.kernel.ReductionOrigin running sent target job enforce ticket →
      Born readout before ticket
  | resumed {running sent : S} {target : Usize} {stamp : U64} {job : Reduction}
      {ticket : queue.Ticketed Work} :
      (⟨stamp, .Reduce target job⟩ : queue.Ticketed Work) ∈ pending before →
      pump.offer before = .ok (.Ready (.Reduce target job), running) →
      readout.reduction.ResumeOrigin running sent target job ticket →
      Born readout before ticket

private theorem noNew {Publish Red : Type} {before after : List (queue.Ticketed (producer.Work Job Publish Red Key))}
    (kept : NoReduction before after) (permits : queue.Ticketed (producer.Work Job Publish Red Key) → Prop) :
    ReductionDelta before after permits :=
  kept.mono (fun _ absent reduced => (absent reduced).elim)

theorem step
    {readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid}
    {before after : S}
    (ready : RuntimeAdvance.BoundaryAt service pending first allocated wellFormed failed before)
    (ran : NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows before after) :
    ReductionDelta (pending before) (pending after) (Born readout before) := by
  let born := Born readout before
  refine readout.queue_delta ready ran ?_ (fun _ _ _ _ checked =>
    noNew (RuntimeClosureKernels.checked_no_reductions readout _ _ _ _ checked) born)
  intro head running reply sent headAt offered valid actual
  have activation (target : Usize) (resolved : Option Usize) (named : head.work = activationWork target resolved)
      (called : service.dispatched running (activationWork target resolved) reply sent) :
      ReductionDelta (pending running) (pending sent) born := by
    let native := readout.rootDispatch.subscription
    let mapError := readout.rootDispatch.watchError
    have issued := readout.activation.activation_reduction_tickets
      (RuntimeActivationDispatch.RegistryPort.ofNative_subscribe_no_reductions native mapError)
      (RuntimeActivationDispatch.RegistryPort.ofNative_probe_no_reductions native mapError)
      (target := target) resolved called
    exact issued.mono (fun _ fresh isReduction => .activation (named ▸ offered) (fresh isReduction))
  have namedHead {task : Work} (named : head.work = task) :
      (⟨head.ticket, task⟩ : queue.Ticketed Work) ∈ pending before := by
    have headEq : head = (⟨head.ticket, task⟩ : queue.Ticketed Work) :=
      congrArg (fun work => (⟨head.ticket, work⟩ : queue.Ticketed Work)) named
    exact headEq ▸ headAt
  cases work : head.work with
  | Activate target => exact activation target none work (by simpa only [activationWork, work] using actual)
  | ResumeActivation target instruction =>
    exact activation target (some instruction) work (by simpa only [activationWork, work] using actual)
  | Kernel _ _ _ _ =>
    exact (readout.kernel.kernel_reductions (work ▸ actual)).mono
      (fun _ fresh isReduction => .kernel (namedHead work) (work ▸ offered) (fresh isReduction))
  | Reduce _ _ =>
    exact (readout.reduction.reduce_tickets (work ▸ actual)).mono
      (fun _ fresh isReduction => .resumed (namedHead work) (work ▸ offered) (fresh isReduction))
  | CheckClose table =>
    obtain ⟨_, checked, _⟩ := (readout.handler.notice running table reply sent).mp (work ▸ actual)
    exact noNew (RuntimeClosureKernels.checked_no_reductions readout _ _ _ _ checked) born
  | Consume _ _ =>
    exact noNew (readout.consume.consume_no_reductions (RuntimeClosureKernels.checked_no_reductions readout) (work ▸ actual)) born
  | Join _ => exact noNew (readout.pair.join_no_reductions (work ▸ actual)) born
  | CloseReaders _ _ _ =>
    exact noNew (RuntimeClosureKernels.close_readers_no_reductions readout valid (work ▸ actual)) born
  | Closure => exact noNew (RuntimeClosureKernels.component_no_reductions readout valid (work ▸ actual)) born
  | BuildCompletion => exact noNew (readout.rootDispatch.build_no_reductions (work ▸ actual)) born
  | CopyCompletion _ => exact noNew (readout.rootDispatch.copy_no_reductions (work ▸ actual)) born
  | Wake _ _ _ => exact noNew (readout.wake.wake_no_reductions (work ▸ actual)) born
  | Publish _ _ => exact noNew (readout.publicationAgenda.dispatch_no_reductions (work ▸ actual)) born

end RwLogVerified.RuntimeReductionTrace
