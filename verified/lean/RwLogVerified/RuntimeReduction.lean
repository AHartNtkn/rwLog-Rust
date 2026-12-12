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
      NoKernel (pending before) (pending after) ⦄ := by
  have compose {a b c : S} (early : Frame service pending first allocated rows a b)
      (late : Frame service pending first allocated rows b c) :
      Frame service pending first allocated rows a c :=
    ⟨early.1.trans late.1, late.2.trans early.2⟩
  let permits := fun table row => table = target ∧
    ∃ stepped, readout.host.step_reduction before job.state = .ok (.Ok (.Ready (some row)), stepped)
  have stepSpec := readout.step before job.state
  have returned : readout.host.step_reduction before job.state ⦃ out =>
      readout.host.step_reduction before job.state = .ok out ⦄ := by
    cases actual : readout.host.step_reduction before job.state using Result.cases with
    | ret out => exact (WP.spec_ok _).mpr rfl
    | vis effect next => exact ((WP.spec_vis _ _).mp (actual ▸ stepSpec)).elim
    | div => exact (WP.spec_div.mp (actual ▸ stepSpec)).elim
  unfold reduction.service_reduction
  step with WP.spec_and stepSpec returned as ⟨result, stepped, framed, stepDebt, stepCall⟩
  cases result with
  | Err error =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using
      And.intro framed.frame ⟨PublishDelta.stable (permits := permits) framed.pending,
        RuntimeQueue.NewTickets.stable (accepted := fun ticket => ¬ IsKernelTicket ticket) framed.pending⟩
  | Ok step =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases step with
    | Pending state =>
      step with readout.resume stepped target {job with state} as ⟨resumed, after, queued, resumeDebt⟩
      have carried := compose framed.frame (storage.resumed rfl queued)
      have newPublications : PublishDelta (pending before) (pending after) permits :=
        (PublishDelta.stable framed.pending).trans
          (storage.resumed_publish_delta queued (by intro table held impossible; cases impossible))
      have noKernels : NoKernel (pending before) (pending after) :=
        (RuntimeQueue.NewTickets.stable framed.pending).trans (queued.newTickets (by simp [IsKernelTicket]))
      cases resumed with
      | Err error =>
        simpa [core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using
            And.intro carried ⟨newPublications, noKernels⟩
      | Ok _ =>
        simpa [Std.bind_ok, WP.spec_ok] using And.intro carried ⟨resumeDebt.trans stepDebt, newPublications, noKernels⟩
    | Ready row =>
      step with readout.retire stepped as ⟨outcome, retired, kept, status, retiredCall, returned⟩
      have carried := compose framed.frame kept.frame
      have noPublications : PublishDelta (pending before) (pending retired) permits :=
        PublishDelta.stable (kept.pending.trans framed.pending)
      have noKernels : NoKernel (pending before) (pending retired) :=
        RuntimeQueue.NewTickets.stable (kept.pending.trans framed.pending)
      cases outcome with
      | Err error =>
        simpa [core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using
            And.intro carried ⟨noPublications, noKernels⟩
      | Ok paid =>
        cases paid
        have charged := RuntimeProducer.retire_spec (storage.debt stepped).reductions
        rw [retiredCall, returned rfl, WP.spec_ok, stepDebt] at charged
        simp only [Std.bind_ok]
        cases row with
        | none =>
          simpa [WP.spec_ok, core.option.Option.is_some] using And.intro carried ⟨charged, noPublications, noKernels⟩
        | some row =>
          step with readout.publish retired target row as ⟨submitted, after, fields, native, called⟩
          have published := compose carried (storage.started_publication fields called)
          have newPublications : PublishDelta (pending before) (pending after) permits :=
            noPublications.trans (storage.publication_delta called ⟨rfl, stepped, stepCall⟩)
          have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries
            storage.fifoLaw target row (storage.cell retired target) (storage.debt retired)
            (storage.storage retired) (storage.probe retired) (allocated retired)
          rw [called, WP.spec_ok] at receipt
          have noNewKernels : NoKernel (pending retired) (pending after) := by
            cases native with
            | Err _ =>
              exact RuntimeQueue.NewTickets.stable (by simpa only [storage.aligned] using receipt.2.2.1)
            | Ok done =>
              cases done
              exact RuntimeQueue.NewTickets.append (by simpa only [storage.aligned] using receipt.2.2.1.2.1)
                (by simp [IsKernelTicket])
          have sameDebt : (storage.debt after).reductions = (storage.debt retired).reductions := by
            cases native with
            | Err _ => exact congrArg Outstanding.reductions receipt.2.1
            | Ok done =>
              cases done
              have debt := congrArg Outstanding.reductions receipt.1
              exact debt
          cases submitted with
          | Err error =>
            simpa [core.convert.FromSame.from,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using
                And.intro published ⟨newPublications, noKernels.trans noNewKernels⟩
          | Ok _ =>
            have paidAfter : (storage.debt after).reductions.val + 1 =
                (storage.debt before).reductions.val := by
              rw [sameDebt]
              exact charged
            simpa [Std.bind_ok, WP.spec_ok, core.option.Option.is_some] using And.intro published ⟨paidAfter, newPublications, noKernels.trans noNewKernels⟩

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
  exact native.2.2.2

end RwLogVerified.RuntimeReduction
