import RwLogVerified.RuntimeClosureKernels

/-! Kernel admissions and continuations through the native pump. -/

namespace RwLogVerified.RuntimeKernelTrace

open Aeneas Aeneas.Std rwlog_agenda
open RuntimeAdvance (NativeStep PumpReadout)
open RuntimeProducer (ServiceView)
open RuntimeQueue (NewTickets)
open RuntimeConsume (IsKernelTicket NoKernel)

variable {S Job ReductionState Key Effect Error : Type}
local notation "Row" => rwlog_answers.Answer
local notation "Work" => RuntimeConsume.Work Job Row (reduction.ReductionJob ReductionState) Key

variable {pump : queue.Pump S (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {service : ServiceView S (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key) Effect Error}
  {pending : S → List (queue.Ticketed
    (RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key))} {first allocated : S → U64}
  {rows : S → List Row} {wellFormed failed closed : S → Prop} {invalid : Error}

def activationWork (target : Usize) :
    Option Usize → RuntimeConsume.Work Job rwlog_answers.Answer (reduction.ReductionJob ReductionState) Key
  | none => .Activate target
  | some instruction => .ResumeActivation target instruction

/-- The exact native primitive admission came from this offered activation. -/
structure Activation (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (before : S) (target : Usize) (ticket : queue.Ticketed Work) where
  running : S
  resolved : Option Usize
  offered : pump.offer before = .ok (.Ready (activationWork target resolved), running)
  selected : readout.activation.PrimitiveKernelOrigin running target resolved ticket

inductive Derived (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (running : S) : Work → queue.Ticketed Work → Prop where
  | delivered {source reader ticket} :
      readout.consume.ConsumeKernelOrigin running source reader ticket → Derived readout running (.Consume source reader) ticket
  | joined {work ticket} :
      readout.pair.JoinKernelOrigin running work ticket → Derived readout running (.Join work) ticket
  | restricted {stepped retired after target id job row} :
      readout.kernel.host.step_job running job = .ok (.Ok (.Ready (some row)), stepped) →
      readout.kernel.host.retire_kernel stepped = .ok (.Ok (), retired) →
      readout.kernel.host.satisfies_key retired target row = .ok false →
      readout.kernel.RestrictionAdmission retired after target row →
      Derived readout running (.Kernel target id job true)
        ⟨allocated retired, .Kernel target (allocated retired) (readout.kernel.restrictJob retired target row) false⟩

/-- An admission refers to the actual offered work, so its inputs can
be read from the same scheduler snapshot. -/
structure DerivedAt (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (before : S) (ticket : queue.Ticketed Work) where
  running : S
  stamp : U64
  work : Work
  queued : (⟨stamp, work⟩ : queue.Ticketed Work) ∈ pending before
  offered : pump.offer before = .ok (.Ready work, running)
  origin : Derived readout running work ticket

/-- A resume keeps the owner, logical ID and key flag of the work at
the previous head. Delivery, joins and key restriction start a new job. -/
inductive Born (readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid)
    (before : S) : queue.Ticketed Work → Prop where
  | activation {target ticket} : Activation readout before target ticket → Born readout before ticket
  | continued {target id flag oldStamp oldJob nextJob running stepped posted} :
      (⟨oldStamp, .Kernel target id oldJob flag⟩ : queue.Ticketed Work) ∈ pending before →
      readout.kernel.host.step_job running oldJob = .ok (.Ok (.Pending nextJob), stepped) →
      pending posted = pending running ++ [⟨allocated running, .Kernel target id nextJob flag⟩] →
      Born readout before ⟨allocated running, .Kernel target id nextJob flag⟩
  | derived {ticket} : DerivedAt readout before ticket → Born readout before ticket

private theorem noNew {Publish Reduce : Type} {before after : List (queue.Ticketed (producer.Work Job Publish Reduce Key))}
    (kept : NoKernel before after) (permits : queue.Ticketed (producer.Work Job Publish Reduce Key) → Prop) :
    NewTickets before after (fun ticket => IsKernelTicket ticket → permits ticket) :=
  kept.mono (fun _ absent kernel => (absent kernel).elim)

/-- Compose offer, dispatch, retirement, closure and a possible failure
latch for one pump credit. -/
theorem step
    {readout : PumpReadout pump service pending first allocated rows wellFormed failed closed invalid}
    {before after : S}
    (ready : RuntimeAdvance.BoundaryAt service pending first allocated wellFormed failed before)
    (ran : NativeStep pump service invalid (fun state => failed state ∨ closed state) pending rows before after) :
    NewTickets (pending before) (pending after) (fun ticket => IsKernelTicket ticket → Born readout before ticket) := by
  obtain ⟨live, head, running, result, serviced, front, popped, _, served, returned, _, _⟩ := ran
  have offer := readout.offer.offers before ready.1 (ready.2.resolve_left fun fault => live (.inl fault))
  rw [popped, WP.spec_ok] at offer
  let born := Born readout before
  let permits := fun ticket => IsKernelTicket ticket → born ticket
  have taken : NewTickets (pending before) (pending running) permits :=
    fun _ queued => .inl (front.symm ▸ List.mem_cons_of_mem head queued)
  have headAt : head ∈ pending before := by rw [front]; exact List.mem_cons_self
  have derived {work : Work} (named : head.work = work) {ticket : queue.Ticketed Work}
      (origin : Derived readout running work ticket) : born ticket := by
    have exactHead : head = (⟨head.ticket, work⟩ : queue.Ticketed Work) :=
      congrArg (fun payload => (⟨head.ticket, payload⟩ : queue.Ticketed Work)) named
    exact .derived ⟨running, head.ticket, work, exactHead ▸ headAt, named ▸ popped, origin⟩
  have activation (target : Usize) (resolved : Option Usize) (named : head.work = activationWork target resolved)
      {result : core.result.Result Effect Error} {sent : S}
      (actual : service.dispatched running (activationWork target resolved) result sent) :
      NewTickets (pending running) (pending sent) permits := by
    let native := readout.rootDispatch.subscription
    let mapError := readout.rootDispatch.watchError
    have issued := readout.activation.activation_kernel_tickets
      (RuntimeActivationDispatch.RegistryPort.ofNative_subscribe_no_kernels native mapError)
      (RuntimeActivationDispatch.RegistryPort.ofNative_probe_no_kernels native mapError)
      (target := target) resolved actual
    exact issued.mono (fun _ fresh isKernel => .activation ⟨running, resolved, named ▸ popped, fresh isKernel⟩)
  have dispatch {reply : core.result.Result Effect Error} {sent : S}
      (actual : service.dispatched running head.work reply sent) :
      NewTickets (pending running) (pending sent) permits := by
    cases work : head.work with
    | Activate target => exact activation target none work (work ▸ actual)
    | ResumeActivation target instruction => exact activation target (some instruction) work (work ▸ actual)
    | Kernel target id job flag =>
      have named : head = (⟨head.ticket, .Kernel target id job flag⟩ : queue.Ticketed Work) :=
        congrArg (fun task => (⟨head.ticket, task⟩ : queue.Ticketed Work)) work
      refine (readout.kernel.kernel_tickets (work ▸ actual)).mono ?_
      intro ticket issued isKernel
      cases issued isKernel with
      | resume advanced _ _ queued => exact .continued (named ▸ headAt) advanced queued
      | restrict stepped retired enforcing keyed _ admitted _ =>
        exact derived (work.trans (congrArg (producer.Work.Kernel target id job) enforcing))
          (.restricted stepped retired keyed admitted)
    | CheckClose table =>
      obtain ⟨_, checked, _⟩ := (readout.handler.notice running table reply sent).mp (work ▸ actual)
      exact noNew (RuntimeClosureKernels.checked_no_kernels readout _ _ _ _ checked) born
    | Consume _ _ =>
      exact (readout.consume.consume_kernel_tickets (RuntimeClosureKernels.checked_no_kernels readout)
        (work ▸ actual)).mono (fun _ produced isKernel => derived work (.delivered (produced isKernel)))
    | Join _ =>
      exact (readout.pair.join_kernel_tickets (work ▸ actual)).mono
        (fun _ produced isKernel => derived work (.joined (produced isKernel)))
    | CloseReaders _ _ _ =>
      exact noNew (RuntimeClosureKernels.close_readers_no_kernels readout offer.1.1 (work ▸ actual)) born
    | Closure =>
      exact noNew (RuntimeClosureKernels.component_no_kernels readout offer.1.1 (work ▸ actual)) born
    | BuildCompletion => exact noNew (readout.rootDispatch.build_no_kernels (work ▸ actual)) born
    | CopyCompletion _ => exact noNew (readout.rootDispatch.copy_no_kernels (work ▸ actual)) born
    | Reduce _ _ => exact noNew (readout.reduction.reduce_no_kernels (work ▸ actual)) born
    | Wake _ _ _ => exact noNew (readout.wake.wake_no_kernels (work ▸ actual)) born
    | Publish _ _ => exact noNew (readout.publicationAgenda.dispatch_no_kernels (work ▸ actual)) born
  have issued : NewTickets (pending running) (pending serviced) permits := by
    cases served with
    | dispatchFailed actual | unowned _ actual | missingOwner _ actual _ | underflow _ actual _ _ =>
      exact dispatch actual
    | retired _ actual _ _ installed _ checked =>
      exact ((dispatch actual).trans (NewTickets.stable (readout.retireFrame _ _ _ _ installed).1)).trans
        (noNew (RuntimeClosureKernels.checked_no_kernels readout _ _ _ _ checked) born)
  cases result with
  | Ok _ => exact returned.symm ▸ taken.trans issued
  | Err _ => exact (taken.trans issued).trans (NewTickets.stable returned.2.2.1)

end RwLogVerified.RuntimeKernelTrace
