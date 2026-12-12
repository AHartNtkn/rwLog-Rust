import RwLogVerified.RuntimeConsume

namespace RwLogVerified.RuntimeReduction

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeConsume (Frame OwnedFields PublishDelta StableFields StorageAt Work)
open RuntimeProducer (ServiceView)
open RuntimeConsume (NoKernel IsKernelTicket)
open queue (Ticketed)

variable {S Job Row State Key Effect Error : Type}

structure Readout (service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key)))
    (first allocated : S → U64) (rows : S → List Row) (storage : StorageAt service pending) where
  host : reduction.ReductionHost S State Row Error
  step : ∀ before state, host.step_reduction before state ⦃ out =>
    StableFields service pending first allocated rows before out.2 ∧
    (storage.debt out.2).reductions = (storage.debt before).reductions ⦄
  resume : ∀ before target job, host.resume_reduction before target job ⦃ out =>
    storage.ResumeAt first allocated rows before out.2 target (.Reduce target job) ∧
    (storage.debt out.2).reductions = (storage.debt before).reductions ⦄
  retire : ∀ before, host.retire_reduction before ⦃ out =>
    StableFields service pending first allocated rows before out.2 ∧
    ∃ result, producer.retire (storage.debt before).reductions = .ok (result, (storage.debt out.2).reductions) ∧
      (out.1 = .Ok () → result = .Ok ()) ⦄
  publish : ∀ before target row, host.publish_reduced before target row ⦃ out =>
    OwnedFields service first rows before out.2 target ∧
    ∃ result, producer.start_publication storage.fifo target row (storage.cell before target)
      (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (result, storage.cell out.2 target, storage.debt out.2, storage.storage out.2, storage.probe out.2, allocated out.2) ⦄
  dispatched : ∀ before target job result after,
    service.dispatched before (.Reduce target job) result after →
    ∃ observed, reduction.service_reduction host before target job = .ok (observed, after)

open RuntimeConsume (IsReductionTicket ReductionDelta)
open RuntimeQueue (NewTickets)

section ResumeOrigin

variable {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
  {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
  {first allocated : S → U64} {rows : S → List Row}
  {storage : StorageAt service pending}

/-- A suspended reduction submits just the native successor of the
current job. It keeps the same owner and logical reduction ID while
the physical ticket advances. -/
def Readout.ResumeOrigin (readout : Readout service pending first allocated rows storage)
    (before after : S) (target : Usize) (job : reduction.ReductionJob State)
    (ticket : Ticketed (Work Job Row (reduction.ReductionJob State) Key)) : Prop :=
  ∃ stepped next reply,
    readout.host.step_reduction before job.state = .ok (.Ok (.Pending next), stepped) ∧
    readout.host.resume_reduction stepped target {job with state := next} = .ok (reply, after) ∧
    producer.admit storage.fifo (storage.storage stepped) (storage.probe stepped) (allocated stepped)
      (.Reduce target {job with state := next}) (storage.cell stepped target) =
        .ok (.Ok (), storage.storage after, storage.probe after, allocated after, storage.cell after target) ∧
    ticket = ⟨allocated before, .Reduce target {job with state := next}⟩ ∧
    pending after = pending before ++ [ticket]

private theorem admitted_resume
    {before after : S} {target : Usize} {task : Work Job Row (reduction.ReductionJob State) Key}
    (resume : storage.ResumeAt first allocated rows before after target task) :
    NewTickets (pending before) (pending after) (fun ticket =>
      producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
        task (storage.cell before target) =
          .ok (.Ok (), storage.storage after, storage.probe after, allocated after, storage.cell after target) ∧
      ticket = ⟨allocated before, task⟩ ∧ pending after = pending before ++ [ticket]) := by
  rcases resume with ⟨_, rfl⟩ | ⟨_, _, result, called⟩
  · exact .stable rfl
  · have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
      (storage.storage before) (storage.probe before) (allocated before) task (storage.cell before target)
    rw [called, WP.spec_ok] at receipt
    cases result with
    | Err err => cases err <;> exact .stable (by simpa only [storage.aligned] using receipt.1)
    | Ok done =>
      cases done
      have written := storage.aligned before ▸ storage.aligned after ▸ receipt.2.1
      exact .append written ⟨called, rfl, written⟩

private theorem with_return {T : Type} {call : Result T} {P : T → Prop}
    (checked : call ⦃ value => P value ⦄) :
    call ⦃ value => P value ∧ call = .ok value ⦄ := by
  cases actual : call using Result.cases with
  | ret out =>
    rw [actual, WP.spec_ok] at checked
    exact (WP.spec_ok _).mpr ⟨checked, rfl⟩
  | vis effect next => exact ((WP.spec_vis _ _).mp (actual ▸ checked)).elim
  | div => exact (WP.spec_div.mp (actual ▸ checked)).elim

end ResumeOrigin

/-- The native handler requeues the same reduction ID or starts
publication of the row returned by the constraint reducer. Any native
error preserves the agenda steps already taken. -/
private theorem Readout.service_effects_spec
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    {first allocated : S → U64} {rows : S → List Row}
    {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (job : reduction.ReductionJob State) :
    reduction.service_reduction readout.host before target job ⦃ (result, after) =>
      Frame service pending first allocated rows before after ∧
      (match result with
      | .Err _ => True
      | .Ok .Pending => (storage.debt after).reductions = (storage.debt before).reductions
      | .Ok (.Ready _) => (storage.debt after).reductions.val + 1 = (storage.debt before).reductions.val) ∧
      PublishDelta (pending before) (pending after) (fun table row => table = target ∧
        ∃ stepped, readout.host.step_reduction before job.state = .ok (.Ok (.Ready (some row)), stepped)) ∧
      NoKernel (pending before) (pending after) ∧
      ReductionDelta (pending before) (pending after) (readout.ResumeOrigin before after target job) ∧
      RuntimeConsume.QuietQueue (pending before) (pending after) ⦄ := by
  have compose {a b c : S} (early : Frame service pending first allocated rows a b)
      (late : Frame service pending first allocated rows b c) :
      Frame service pending first allocated rows a c :=
    ⟨early.1.trans late.1, late.2.trans early.2⟩
  let permits := fun table row => table = target ∧
    ∃ stepped, readout.host.step_reduction before job.state = .ok (.Ok (.Ready (some row)), stepped)
  unfold reduction.service_reduction
  step with with_return (readout.step before job.state) as ⟨result, stepped, framed, stepDebt, stepCall⟩
  cases result with
  | Err error =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using
      And.intro framed.frame ⟨PublishDelta.stable (permits := permits) framed.pending,
        NewTickets.stable (accepted := fun ticket => ¬ IsKernelTicket ticket) framed.pending,
        NewTickets.stable (accepted := fun ticket => IsReductionTicket ticket →
          readout.ResumeOrigin before stepped target job ticket) framed.pending, RuntimeConsume.QuietQueue.same framed.pending⟩
  | Ok step =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases step with
    | Pending state =>
      step with with_return (readout.resume stepped target {job with state}) as
        ⟨resumed, after, queued, resumeDebt, resumedCall⟩
      have carried := compose framed.frame (storage.resumed rfl queued)
      have newPublications : PublishDelta (pending before) (pending after) permits :=
        (PublishDelta.stable framed.pending).trans
          (storage.resumed_publish_delta queued (by intro table held impossible; cases impossible))
      have noKernels : NoKernel (pending before) (pending after) :=
        (NewTickets.stable framed.pending).trans (queued.newTickets (by simp [IsKernelTicket]))
      have reductions : ReductionDelta (pending before) (pending after) (readout.ResumeOrigin before after target job) := by
        refine (NewTickets.stable framed.pending).trans ((admitted_resume queued).mono ?_)
        rintro ticket ⟨admitted, named, written⟩ _
        exact ⟨stepped, state, resumed, stepCall, resumedCall, admitted,
          framed.allocated ▸ named, written.trans (congrArg (· ++ [ticket]) framed.pending)⟩
      have quiet := (RuntimeConsume.QuietQueue.same framed.pending).trans (queued.quiet (by nofun))
      cases resumed with
      | Err error =>
        simpa [core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using
            And.intro carried ⟨newPublications, noKernels, reductions, quiet⟩
      | Ok _ =>
        simpa [Std.bind_ok, WP.spec_ok] using And.intro carried ⟨resumeDebt.trans stepDebt, newPublications, noKernels, reductions, quiet⟩
    | Ready row =>
      step with readout.retire stepped as ⟨outcome, retired, kept, status, retiredCall, returned⟩
      have carried := compose framed.frame kept.frame
      have noPublications : PublishDelta (pending before) (pending retired) permits :=
        PublishDelta.stable (kept.pending.trans framed.pending)
      have noKernels : NoKernel (pending before) (pending retired) :=
        NewTickets.stable (kept.pending.trans framed.pending)
      have noReductions (final : S) :
          ReductionDelta (pending before) (pending retired) (readout.ResumeOrigin before final target job) :=
        NewTickets.stable (kept.pending.trans framed.pending)
      have quiet := RuntimeConsume.QuietQueue.same (kept.pending.trans framed.pending)
      cases outcome with
      | Err error =>
        simpa [core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using
            And.intro carried ⟨noPublications, noKernels, noReductions retired, quiet⟩
      | Ok paid =>
        cases paid
        have charged := RuntimeProducer.retire_spec (storage.debt stepped).reductions
        rw [retiredCall, returned rfl, WP.spec_ok, stepDebt] at charged
        simp only [Std.bind_ok]
        cases row with
        | none =>
          simpa [WP.spec_ok, core.option.Option.is_some] using And.intro carried ⟨charged, noPublications, noKernels, noReductions retired, quiet⟩
        | some row =>
          step with readout.publish retired target row as ⟨submitted, after, fields, native, called⟩
          have published := compose carried (storage.started_publication fields called)
          have newPublications : PublishDelta (pending before) (pending after) permits :=
            noPublications.trans (storage.publication_delta called ⟨rfl, stepped, stepCall⟩)
          have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries
            storage.fifoLaw target row (storage.cell retired target) (storage.debt retired)
            (storage.storage retired) (storage.probe retired) (allocated retired)
          rw [called, WP.spec_ok] at receipt
          have noNew : NewTickets (pending retired) (pending after)
              (fun ticket => ¬ IsKernelTicket ticket ∧ ¬ IsReductionTicket ticket) := by
            cases native with
            | Err _ => exact .stable (by simpa only [storage.aligned] using receipt.2.2.1)
            | Ok done =>
              cases done
              exact .append (by simpa only [storage.aligned] using receipt.2.2.1.2.1)
                (by simp [IsKernelTicket, IsReductionTicket])
          have noNewKernels := noKernels.trans (noNew.mono fun _ excluded => excluded.1)
          have reductions : ReductionDelta (pending before) (pending after) (readout.ResumeOrigin before after target job) :=
            (noReductions after).trans (noNew.mono fun _ excluded isReduction => (excluded.2 isReduction).elim)
          have sameDebt : (storage.debt after).reductions = (storage.debt retired).reductions := by
            cases native with
            | Err _ => exact congrArg Outstanding.reductions receipt.2.1
            | Ok done =>
              cases done
              have debt := congrArg Outstanding.reductions receipt.1
              exact debt
          have quietAfter := quiet.trans (storage.publication_quiet called)
          cases submitted with
          | Err error =>
            simpa [core.convert.FromSame.from,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using
                And.intro published ⟨newPublications, noNewKernels, reductions, quietAfter⟩
          | Ok _ =>
            have paidAfter : (storage.debt after).reductions.val + 1 =
                (storage.debt before).reductions.val := by
              rw [sameDebt]
              exact charged
            simpa [Std.bind_ok, WP.spec_ok, core.option.Option.is_some] using And.intro published ⟨paidAfter, newPublications, noNewKernels, reductions, quietAfter⟩

theorem Readout.service_publications_spec
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    {first allocated : S → U64} {rows : S → List Row}
    {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (job : reduction.ReductionJob State) :
    reduction.service_reduction readout.host before target job ⦃ (result, after) =>
      Frame service pending first allocated rows before after ∧
      (match result with
      | .Err _ => True
      | .Ok .Pending => (storage.debt after).reductions = (storage.debt before).reductions
      | .Ok (.Ready _) => (storage.debt after).reductions.val + 1 = (storage.debt before).reductions.val) ∧
      PublishDelta (pending before) (pending after) (fun table row => table = target ∧
        ∃ stepped, readout.host.step_reduction before job.state = .ok (.Ok (.Ready (some row)), stepped)) ⦄ :=
  WP.spec_mono (readout.service_effects_spec before target job) fun _ receipt => ⟨receipt.1, receipt.2.1, receipt.2.2.1⟩

theorem Readout.service_spec
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    {first allocated : S → U64} {rows : S → List Row}
    {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (job : reduction.ReductionJob State) :
    reduction.service_reduction readout.host before target job ⦃ (result, after) =>
      Frame service pending first allocated rows before after ∧
      match result with
      | .Err _ => True
      | .Ok .Pending => (storage.debt after).reductions = (storage.debt before).reductions
      | .Ok (.Ready _) => (storage.debt after).reductions.val + 1 = (storage.debt before).reductions.val ⦄ := by
  apply WP.spec_mono (readout.service_publications_spec before target job)
  exact fun _ receipt => ⟨receipt.1, receipt.2.1⟩

theorem Readout.reduce_steps
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    {first allocated : S → U64} {rows : S → List Row}
    {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {target : Usize} {job : reduction.ReductionJob State}
    {result : core.result.Result Effect Error} (ran : service.dispatched before (.Reduce target job) result after) :
    Frame service pending first allocated rows before after := by
  obtain ⟨observed, called⟩ := readout.dispatched before target job result after ran
  have native := readout.service_spec before target job
  rw [called, WP.spec_ok] at native
  exact native.1

/-- Every publication appended by a reduction dispatch carries the
row returned by its actual native reduction step. -/
theorem Readout.reduce_publications
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    {first allocated : S → U64} {rows : S → List Row}
    {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {target : Usize} {job : reduction.ReductionJob State}
    {result : core.result.Result Effect Error} (ran : service.dispatched before (.Reduce target job) result after) :
    PublishDelta (pending before) (pending after) (fun table row => table = target ∧
      ∃ stepped, readout.host.step_reduction before job.state = .ok (.Ok (.Ready (some row)), stepped)) := by
  obtain ⟨observed, called⟩ := readout.dispatched before target job result after ran
  have native := readout.service_publications_spec before target job
  rw [called, WP.spec_ok] at native
  exact native.2.2

theorem Readout.reduce_no_kernels
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    {first allocated : S → U64} {rows : S → List Row}
    {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {target : Usize} {job : reduction.ReductionJob State}
    {result : core.result.Result Effect Error} (ran : service.dispatched before (.Reduce target job) result after) :
    NoKernel (pending before) (pending after) := by
  obtain ⟨observed, called⟩ := readout.dispatched before target job result after ran
  have native := readout.service_effects_spec before target job
  rw [called, WP.spec_ok] at native
  exact native.2.2.2.1

/-- Each newly queued reduction is the exact Pending successor, even
when the native callback returns an error after writing its agenda. -/
theorem Readout.reduce_tickets
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    {first allocated : S → U64} {rows : S → List Row}
    {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {target : Usize} {job : reduction.ReductionJob State}
    {result : core.result.Result Effect Error} (ran : service.dispatched before (.Reduce target job) result after) :
    ReductionDelta (pending before) (pending after) (readout.ResumeOrigin before after target job) := by
  obtain ⟨_, called⟩ := readout.dispatched before target job result after ran
  have native := readout.service_effects_spec before target job
  rw [called, WP.spec_ok] at native
  exact native.2.2.2.2.1

theorem Readout.reduce_quiet_queue
    {service : ServiceView S (Work Job Row (reduction.ReductionJob State) Key) Effect Error}
    {pending : S → List (Ticketed (Work Job Row (reduction.ReductionJob State) Key))}
    {first allocated : S → U64} {rows : S → List Row}
    {storage : StorageAt service pending}
    (readout : Readout service pending first allocated rows storage)
    {before after : S} {target : Usize} {job : reduction.ReductionJob State}
    {result : core.result.Result Effect Error} (ran : service.dispatched before (.Reduce target job) result after) :
    RuntimeConsume.QuietQueue (pending before) (pending after) := by
  obtain ⟨_, called⟩ := readout.dispatched before target job result after ran
  have native := readout.service_effects_spec before target job
  rw [called, WP.spec_ok] at native
  exact native.2.2.2.2.2

end RwLogVerified.RuntimeReduction
