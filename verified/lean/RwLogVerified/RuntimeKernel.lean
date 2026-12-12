import RwlogAnswers.Funs
import RwLogVerified.RuntimeConsume

/-! The native kernel service either queues the same job with a new
ticket or retires it before routing the completed row. -/

namespace RwLogVerified.RuntimeMatchService

open Aeneas Aeneas.Std Result
open rwlog_answers.solve (JobProgress KernelHost KernelStep)
open RuntimeRelay (OnSuccess)

structure KernelEffects (State Job Row : Type) where
  stepped : State → Job → JobProgress Job Row → State → Prop
  resumed : State → Usize → U64 → Job → Bool → State → Prop
  retired : State → State → Prop
  keyed : State → Usize → Row → Bool
  restricted : State → Usize → Row → State → Prop
  reduced : State → Usize → Row → State → Prop

structure KernelHostAt {State Job Row Error : Type} (host : KernelHost State Job Row Error)
    (view : KernelEffects State Job Row) : Prop where
  step : ∀ state job, host.step_job state job ⦃ (result, after) =>
    OnSuccess result fun progress => view.stepped state job progress after ⦄
  resume : ∀ state target id job enforce, host.resume_job state target id job enforce ⦃ (result, after) =>
    OnSuccess result fun _ => view.resumed state target id job enforce after ⦄
  retire : ∀ state, host.retire_kernel state ⦃ (result, after) =>
    OnSuccess result fun _ => view.retired state after ⦄
  key : ∀ state target row, host.satisfies_key state target row ⦃ out => out = view.keyed state target row ⦄
  restrict : ∀ state target row, host.restrict_row state target row ⦃ (result, after) =>
    OnSuccess result fun _ => view.restricted state target row after ⦄
  reduce : ∀ state target row, host.reduce_row state target row ⦃ (result, after) =>
    OnSuccess result fun _ => view.reduced state target row after ⦄

def KernelDispatchAt {State Job Row : Type} (view : KernelEffects State Job Row)
    (state : State) (target : Usize) (id : U64) (job : Job) (enforce : Bool)
    (after : State) : KernelStep → Prop
  | .Pending => ∃ stepped next, view.stepped state job (.Pending next) stepped ∧
      view.resumed stepped target id next enforce after
  | .Ready false => ∃ stepped, view.stepped state job (.Ready none) stepped ∧ view.retired stepped after
  | .Ready true => ∃ stepped retired row, view.stepped state job (.Ready (some row)) stepped ∧
      view.retired stepped retired ∧
      if !enforce || view.keyed retired target row then view.reduced retired target row after
      else view.restricted retired target row after

/-- The mutating native kernel callbacks preserve the supplied relation
on both successful and error returns. The key check only reads the host. -/
structure KernelFrames {State Job Row Error : Type} (host : KernelHost State Job Row Error)
    (frame : State → State → Prop)
    (route : State → Usize → Row → State → Prop := fun before _ _ after => frame before after)
    (resumeRoute : State → Usize → U64 → Job → Bool → State → Prop :=
      fun before _ _ _ _ after => frame before after)
    (restrictRoute : State → Usize → Row → State → Prop := fun before _ _ after => frame before after) : Prop where
  step : ∀ state job, host.step_job state job ⦃ out => frame state out.2 ⦄
  resume : ∀ state target id job enforce, host.resume_job state target id job enforce ⦃ out =>
    resumeRoute state target id job enforce out.2 ⦄
  retire : ∀ state, host.retire_kernel state ⦃ out => frame state out.2 ⦄
  restrict : ∀ state target row, host.restrict_row state target row ⦃ out => restrictRoute state target row out.2 ⦄
  reduce : ∀ state target row, host.reduce_row state target row ⦃ out => route state target row out.2 ⦄

private theorem trivial_kernel_frames {State Job Row Error : Type} {host : KernelHost State Job Row Error}
    {view : KernelEffects State Job Row} (law : KernelHostAt host view) :
    KernelFrames host (fun _ _ => True) where
  step := fun state job => WP.spec_mono (law.step state job) (fun _ _ => trivial)
  resume := fun state target id job enforce => WP.spec_mono (law.resume state target id job enforce) (fun _ _ => trivial)
  retire := fun state => WP.spec_mono (law.retire state) (fun _ _ => trivial)
  restrict := fun state target row => WP.spec_mono (law.restrict state target row) (fun _ _ => trivial)
  reduce := fun state target row => WP.spec_mono (law.reduce state target row) (fun _ _ => trivial)

private theorem with_return {T : Type} {call : Result T} {P : T → Prop}
    (checked : call ⦃ value => P value ⦄) :
    call ⦃ value => P value ∧ call = .ok value ⦄ := by
  cases returned : call using Result.cases with
  | ret value =>
    rw [returned, WP.spec_ok] at checked
    exact (WP.spec_ok _).mpr ⟨checked, rfl⟩
  | vis effect resume => exact ((WP.spec_vis _ _).mp (returned ▸ checked)).elim
  | div => exact (WP.spec_div.mp (returned ▸ checked)).elim

/-- When the key gate lets a candidate through, preserve the exact
step and retirement even if submission later returns an error. -/
def RoutedAt {State Job Row Error : Type} (host : KernelHost State Job Row Error)
    (view : KernelEffects State Job Row) (frame : State → State → Prop)
    (route : State → Usize → Row → State → Prop) (before : State) (target : Usize)
    (job : Job) (enforce : Bool) (after : State) : Prop :=
  frame before after ∨
  ∃ stepped retired row,
    host.step_job before job = .ok (.Ok (.Ready (some row)), stepped) ∧
    host.retire_kernel stepped = .ok (.Ok (), retired) ∧
    (!enforce || view.keyed retired target row) = true ∧
    frame before retired ∧ route retired target row after

/-- The final callback is tied to the actual native step and key branch
before projecting its effects onto a specific queue invariant. -/
private inductive DispatchRouteAt {State Job Row Error : Type} (host : KernelHost State Job Row Error)
    (view : KernelEffects State Job Row) (frame : State → State → Prop)
    (reduce : State → Usize → Row → State → Prop)
    (resume : State → Usize → U64 → Job → Bool → State → Prop)
    (restrict : State → Usize → Row → State → Prop)
    (before : State) (target : Usize) (id : U64) (job : Job) (enforce : Bool) (after : State) : Prop where
  | stable : frame before after → DispatchRouteAt host view frame reduce resume restrict before target id job enforce after
  | resumed {stepped : State} {next : Job} {reply : core.result.Result Unit Error} :
      host.step_job before job = .ok (.Ok (.Pending next), stepped) →
      host.resume_job stepped target id next enforce = .ok (reply, after) →
      frame before stepped → resume stepped target id next enforce after →
      DispatchRouteAt host view frame reduce resume restrict before target id job enforce after
  | restricted {stepped retired : State} {row : Row} {reply : core.result.Result Unit Error} :
      host.step_job before job = .ok (.Ok (.Ready (some row)), stepped) →
      host.retire_kernel stepped = .ok (.Ok (), retired) →
      enforce = true → host.satisfies_key retired target row = .ok false →
      host.restrict_row retired target row = .ok (reply, after) →
      frame before retired → restrict retired target row after →
      DispatchRouteAt host view frame reduce resume restrict before target id job enforce after
  | reduced {stepped retired : State} {row : Row} :
      host.step_job before job = .ok (.Ok (.Ready (some row)), stepped) →
      host.retire_kernel stepped = .ok (.Ok (), retired) →
      (!enforce || view.keyed retired target row) = true →
      frame before retired → reduce retired target row after →
      DispatchRouteAt host view frame reduce resume restrict before target id job enforce after

/-- Compose the actual stepped, resumed, retired, and routed states,
including when a callback has already mutated the host before an error. -/
private theorem service_job_with_routes_spec {State Job Row Error : Type} (host : KernelHost State Job Row Error)
    (view : KernelEffects State Job Row) (law : KernelHostAt host view)
    (frame : State → State → Prop)
    (frameTrans : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    {route restrictRoute : State → Usize → Row → State → Prop}
    {resumeRoute : State → Usize → U64 → Job → Bool → State → Prop}
    (frames : KernelFrames host frame route resumeRoute restrictRoute)
    (state : State) (target : Usize) (id : U64) (job : Job) (enforce : Bool) :
    rwlog_answers.solve.service_job host state target id job enforce ⦃ (result, after) =>
      DispatchRouteAt host view frame route resumeRoute restrictRoute state target id job enforce after ∧
        OnSuccess result (KernelDispatchAt view state target id job enforce after) ⦄ := by
  unfold rwlog_answers.solve.service_job
  step with with_return (WP.spec_and (frames.step state job) (law.step state job)) as
    ⟨result, stepped, first, service, stepCalled⟩
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
    exact .stable first
  | Ok progress =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases progress with
    | Pending next =>
      step with with_return (WP.spec_and (frames.resume stepped target id next enforce)
        (law.resume stepped target id next enforce)) as ⟨queued, after, appended, resumed, resumeCalled⟩
      have continued : DispatchRouteAt host view frame route resumeRoute restrictRoute state target id job enforce after :=
        .resumed stepCalled resumeCalled first appended
      cases queued with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
        exact continued
      | Ok done =>
        simp only [Std.bind_ok, WP.spec_ok, OnSuccess, KernelDispatchAt]
        exact ⟨continued, stepped, next, service, resumed⟩
    | Ready candidate =>
      step with with_return (WP.spec_and (frames.retire stepped) (law.retire stepped)) as
        ⟨retiredResult, retired, removed, paid, retireCalled⟩
      have finished := frameTrans first removed
      cases retiredResult with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
        exact .stable finished
      | Ok done =>
        cases done
        simp only [Std.bind_ok]
        cases candidate with
        | none =>
          rw [WP.spec_ok]
          exact ⟨.stable finished, stepped, service, paid⟩
        | some row =>
          have accepted : (if enforce then host.satisfies_key retired target row else ok true) ⦃ result =>
              result = (!enforce || view.keyed retired target row) ⦄ := by
            cases enforce
            · simp [WP.spec_ok]
            · simpa using law.key retired target row
          step with with_return accepted as ⟨accepts, agrees, keyCalled⟩
          split
          · rename_i reduces
            step with WP.spec_and (frames.reduce retired target row) (law.reduce retired target row) as
              ⟨routed, changed, reduced⟩
            rcases routed with ⟨submitted, after⟩
            have acceptedKey := agrees.symm.trans reduces
            have composed : DispatchRouteAt host view frame route resumeRoute restrictRoute state target id job enforce after :=
              .reduced stepCalled retireCalled acceptedKey finished changed
            cases submitted with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, composed]
            | Ok done =>
              simp [OnSuccess, KernelDispatchAt]
              have acceptedRoute : enforce = false ∨ view.keyed retired target row = true := by
                simpa using acceptedKey
              exact ⟨composed, stepped, retired, row, service, paid, by simpa [acceptedRoute, OnSuccess] using reduced⟩
          · rename_i restricts
            have rejected := Bool.eq_false_of_not_eq_true restricts
            have enforcing : enforce = true := by
              cases enforce <;> simp_all
            have keyFailed : host.satisfies_key retired target row = .ok false := by
              simpa only [enforcing, ite_true, rejected] using keyCalled
            step with with_return (WP.spec_and (frames.restrict retired target row)
              (law.restrict retired target row)) as ⟨routed, changed, restricted, restrictCalled⟩
            rcases routed with ⟨submitted, after⟩
            have composed : DispatchRouteAt host view frame route resumeRoute restrictRoute state target id job enforce after :=
              .restricted stepCalled retireCalled enforcing keyFailed restrictCalled finished changed
            cases submitted with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, composed]
            | Ok done =>
              simp [OnSuccess, KernelDispatchAt]
              have rejectedKey : ¬ (enforce = false ∨ view.keyed retired target row = true) := by
                have rejected : ¬ ((!enforce || view.keyed retired target row) = true) :=
                  fun accepted => restricts (agrees.trans accepted)
                simpa using rejected
              exact ⟨composed, stepped, retired, row, service, paid, by simpa [rejectedKey, OnSuccess] using restricted⟩

theorem service_job_with_route_spec {State Job Row Error : Type} (host : KernelHost State Job Row Error)
    (view : KernelEffects State Job Row) (law : KernelHostAt host view)
    (frame : State → State → Prop)
    (frameTrans : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (route : State → Usize → Row → State → Prop) (frames : KernelFrames host frame route)
    (state : State) (target : Usize) (id : U64) (job : Job) (enforce : Bool) :
    rwlog_answers.solve.service_job host state target id job enforce ⦃ (result, after) =>
      RoutedAt host view frame route state target job enforce after ∧
        OnSuccess result (KernelDispatchAt view state target id job enforce after) ⦄ := by
  apply WP.spec_mono (service_job_with_routes_spec host view law frame frameTrans frames state target id job enforce)
  rintro ⟨_, _⟩ ⟨routed, result⟩
  refine ⟨?_, result⟩
  cases routed with
  | stable same => exact .inl same
  | resumed _ _ early late => exact .inl (frameTrans early late)
  | restricted _ _ _ _ _ early late => exact .inl (frameTrans early late)
  | reduced stepped retired keyed early late => exact .inr ⟨_, _, _, stepped, retired, keyed, early, late⟩

theorem service_job_with_frame_spec {State Job Row Error : Type} (host : KernelHost State Job Row Error)
    (view : KernelEffects State Job Row) (law : KernelHostAt host view)
    (frame : State → State → Prop)
    (frameTrans : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (frames : KernelFrames host frame)
    (state : State) (target : Usize) (id : U64) (job : Job) (enforce : Bool) :
    rwlog_answers.solve.service_job host state target id job enforce ⦃ (result, after) =>
      frame state after ∧ OnSuccess result (KernelDispatchAt view state target id job enforce after) ⦄ := by
  apply WP.spec_mono (service_job_with_route_spec host view law frame frameTrans _ frames state target id job enforce)
  rintro ⟨_, _⟩ ⟨ordinary | ⟨_, _, _, _, _, _, early, late⟩, result⟩
  · exact ⟨ordinary, result⟩
  · exact ⟨frameTrans early late, result⟩

/-- The live service retains the job identity while it pauses. A ready
row goes to restriction or reduction after the completed kernel retires. -/
theorem service_job_spec {State Job Row Error : Type} (host : KernelHost State Job Row Error)
    (view : KernelEffects State Job Row) (law : KernelHostAt host view)
    (state : State) (target : Usize) (id : U64) (job : Job) (enforce : Bool) :
    rwlog_answers.solve.service_job host state target id job enforce ⦃ (result, after) =>
      OnSuccess result (KernelDispatchAt view state target id job enforce after) ⦄ :=
  WP.spec_mono
    (service_job_with_frame_spec host view law (fun _ _ => True) (by intros; trivial)
      (trivial_kernel_frames law) state target id job enforce)
    (fun _ receipt => receipt.2)

end RwLogVerified.RuntimeMatchService

namespace RwLogVerified.RuntimeKernel

open Aeneas Aeneas.Std rwlog_agenda
open rwlog_answers.solve (KernelHost KernelStep)
open RuntimeConsume (Frame OwnedFields StableFields StorageAt PublishDelta)
open RuntimeMatchService (KernelEffects KernelHostAt KernelFrames KernelDispatchAt service_job_with_frame_spec service_job_with_route_spec)
open RuntimeProducer (ServiceView)
open RuntimeRelay (OnSuccess)
open queue (Ticketed)

abbrev Work (Job Row Reduce Key : Type) := RuntimeConsume.Work Job Row (reduction.ReductionJob Reduce) Key

variable {S Job Row Reduce Key Effect Error : Type}

variable {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
  {pending : S → List (Ticketed (Work Job Row Reduce Key))} {first allocated : S → U64} {rows : S → List Row}
  {storage : StorageAt service pending}

/-- The resumed work retains the original job identity. Its new physical
ticket is allocated from the frontier at the resume callback. -/
def resumeView (host : KernelHost S Job Row Error) (view : KernelEffects S Job Row)
    (pending : S → List (Ticketed (Work Job Row Reduce Key)))
    (allocated : S → U64) : KernelEffects S Job Row :=
  { view with
    stepped := fun before job progress after =>
      view.stepped before job progress after ∧ host.step_job before job = .ok (.Ok progress, after) ∧
        pending after = pending before ∧ allocated after = allocated before
    resumed := fun before target id job enforce after =>
      view.resumed before target id job enforce after ∧
        pending after = pending before ++ [⟨allocated before, .Kernel target id job enforce⟩] }

/-- The Engine kernel callback routes through the same native admissions
as other handlers. The readout identifies exact borrowed fields and the
outgoing job on both successful and rejected admissions. -/
structure Readout (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64) (rows : S → List Row) (storage : StorageAt service pending) where
  host : KernelHost S Job Row Error
  view : KernelEffects S Job Row
  law : KernelHostAt host view
  restrictJob : S → Usize → Row → Job
  requiresReduction : Row → Bool
  reductionState : Row → Reduce
  step : ∀ before job, host.step_job before job ⦃ out =>
    StableFields service pending first allocated rows before out.2 ⦄
  retire : ∀ before, host.retire_kernel before ⦃ out =>
    StableFields service pending first allocated rows before out.2 ⦄
  resume : ∀ before target id job enforce, host.resume_job before target id job enforce ⦃ (reply, after) =>
    storage.ResumeAt first allocated rows before after target (.Kernel target id job enforce) ∧
    OnSuccess reply (fun _ =>
      producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
        (.Kernel target id job enforce) (storage.cell before target) =
          .ok (.Ok (), storage.storage after, storage.probe after, allocated after, storage.cell after target)) ⦄
  restrict : ∀ before target row, host.restrict_row before target row ⦃ (reply, after) =>
    (after = before ∧ ∃ error, reply = .Err error) ∨
      (OwnedFields service first rows before after target ∧
      ∃ result, producer.start_kernel storage.fifo target (restrictJob before target row) false
        (storage.cell before target) (storage.debt before) (storage.storage before)
        (storage.probe before) (allocated before) =
          .ok (result, storage.cell after target, storage.debt after, storage.storage after,
            storage.probe after, allocated after)) ⦄
  reduce : ∀ before target row, host.reduce_row before target row ⦃ (_, after) =>
    OwnedFields service first rows before after target ∧
    if requiresReduction row then
      ∃ result, producer.start_reduction storage.fifo target (reductionState row)
        (storage.cell before target) (storage.debt before) (storage.storage before)
        (storage.probe before) (allocated before) =
          .ok (result, storage.cell after target, storage.debt after, storage.storage after,
            storage.probe after, allocated after)
    else
      ∃ result, producer.start_publication storage.fifo target row
        (storage.cell before target) (storage.debt before) (storage.storage before)
        (storage.probe before) (allocated before) =
          .ok (result, storage.cell after target, storage.debt after, storage.storage after,
            storage.probe after, allocated after) ⦄
  effect : KernelStep → Effect
  dispatched : ∀ before target id job enforce result after,
    service.dispatched before (.Kernel target id job enforce) result after →
    ∃ reply, rwlog_answers.solve.service_job host before target id job enforce = .ok (reply, after) ∧
      result = match reply with | .Ok step => .Ok (effect step) | .Err error => .Err error

private theorem Readout.resume_spec (readout : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (id : U64) (job : Job) (enforce : Bool) :
    readout.host.resume_job before target id job enforce ⦃ (reply, after) =>
      Frame service pending first allocated rows before after ∧ OnSuccess reply (fun _ =>
        pending after = pending before ++ [⟨allocated before, .Kernel target id job enforce⟩]) ⦄ := by
  apply WP.spec_mono (readout.resume before target id job enforce)
  rintro ⟨reply, after⟩ ⟨resume, called⟩
  refine ⟨storage.resumed rfl resume, ?_⟩
  cases reply with
  | Err => trivial
  | Ok done =>
    have native := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
      (storage.storage before) (storage.probe before) (allocated before)
      (.Kernel target id job enforce) (storage.cell before target)
    simp only [OnSuccess] at called
    rw [called, WP.spec_ok] at native
    simpa only [OnSuccess, storage.aligned before, storage.aligned after] using native.2.1

private theorem Readout.frames (readout : Readout service pending first allocated rows storage) :
    KernelFrames readout.host (Frame service pending first allocated rows) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun before job => WP.spec_mono (readout.step before job) fun _ fields => fields.frame
  · exact fun before target id job enforce =>
      WP.spec_mono (readout.resume_spec before target id job enforce) fun _ receipt => receipt.1
  · exact fun before => WP.spec_mono (readout.retire before) fun _ fields => fields.frame
  · intro before target row
    apply WP.spec_mono (readout.restrict before target row)
    rintro ⟨_, after⟩ (⟨rfl, _, _⟩ | ⟨fields, _, called⟩)
    · exact ⟨.refl, rfl⟩
    · exact storage.started_kernel fields called
  · intro before target row
    apply WP.spec_mono (readout.reduce before target row)
    rintro ⟨_, after⟩ ⟨fields, routed⟩
    split at routed
    · obtain ⟨_, called⟩ := routed
      exact storage.started_reduction fields called
    · obtain ⟨_, called⟩ := routed
      exact storage.started_publication fields called

private theorem Readout.semantics (readout : Readout service pending first allocated rows storage) :
    KernelHostAt readout.host (resumeView readout.host readout.view pending allocated) where
  step := fun before job => by
    refine WP.spec_mono (RuntimeMatchService.with_return
      (WP.spec_and (readout.law.step before job) (readout.step before job))) ?_
    rintro ⟨reply, after⟩ ⟨⟨stepped, stable⟩, called⟩
    cases reply with
    | Err => trivial
    | Ok => exact ⟨stepped, called, stable.pending, stable.allocated⟩
  resume := fun before target id job enforce => by
    refine WP.spec_mono (WP.spec_and (readout.law.resume before target id job enforce)
      (readout.resume_spec before target id job enforce)) ?_
    rintro ⟨reply, after⟩ ⟨resume, receipt⟩
    cases reply with
    | Err => trivial
    | Ok => exact ⟨resume, receipt.2⟩
  retire := readout.law.retire
  key := readout.law.key
  restrict := readout.law.restrict
  reduce := readout.law.reduce

/-- The native answer service carries the concrete agenda changes of each
callback. A successful pause also exposes its exact queued resume. -/
theorem Readout.service_spec {rows : S → List Row} (readout : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (id : U64) (job : Job) (enforce : Bool) :
    rwlog_answers.solve.service_job readout.host before target id job enforce ⦃ (reply, after) =>
      Frame service pending first allocated rows before after ∧
        OnSuccess reply (KernelDispatchAt (resumeView readout.host readout.view pending allocated)
          before target id job enforce after) ⦄ :=
  service_job_with_frame_spec readout.host _ readout.semantics (Frame service pending first allocated rows)
    (by
      intro _ _ _ a b
      exact ⟨a.1.trans b.1, b.2.trans a.2⟩)
    readout.frames before target id job enforce

theorem Readout.kernel_steps (readout : Readout service pending first allocated rows storage)
    {before after : S} {target : Usize} {id : U64} {job : Job} {enforce : Bool}
    {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Kernel target id job enforce) result after) :
    Frame service pending first allocated rows before after := by
  obtain ⟨_, called, _⟩ := readout.dispatched _ _ _ _ _ _ _ dispatched
  have stepped := readout.service_spec before target id job enforce
  rw [called, WP.spec_ok] at stepped
  exact stepped.1

private abbrev NoPublications (before after : S) : Prop :=
  PublishDelta (pending before) (pending after) (fun _ _ => False)

private def DirectPublication (readout : Readout service pending first allocated rows storage)
    (target : Usize) (row : Row) (destination : Usize) (published : Row) : Prop :=
  destination = target ∧ published = row ∧ readout.requiresReduction row = false

private theorem Readout.publication_frames (readout : Readout service pending first allocated rows storage) :
    KernelFrames readout.host (NoPublications (pending := pending))
      (fun before target row after => PublishDelta (pending before) (pending after)
        (DirectPublication readout target row)) := by
  constructor
  · intro before job
    exact WP.spec_mono (readout.step before job) (fun _ stable => .stable stable.pending)
  · intro before target id job enforce
    exact WP.spec_mono (readout.resume before target id job enforce)
      (fun _ receipt => storage.resumed_publish_delta receipt.1 (by nofun))
  · intro before
    exact WP.spec_mono (readout.retire before) (fun _ stable => .stable stable.pending)
  · intro before target row
    apply WP.spec_mono (readout.restrict before target row)
    rintro ⟨_, after⟩ (⟨rfl, _, _⟩ | ⟨_, _, called⟩)
    · exact .stable rfl
    · exact storage.kernel_publish_delta called
  · intro before target row
    apply WP.spec_mono (readout.reduce before target row)
    rintro ⟨_, after⟩ ⟨_, routed⟩
    by_cases reducing : readout.requiresReduction row = true
    · simp only [reducing, ite_true] at routed
      obtain ⟨_, called⟩ := routed
      exact storage.reduction_publish_delta called
    · obtain ⟨_, called⟩ := ite_eq_right reducing ▸ routed
      exact storage.publication_delta called ⟨rfl, rfl, Bool.eq_false_of_not_eq_true reducing⟩

/-- A new kernel publication uses the row returned by this job's native
step, after the job retires and the row passes the demand's key gate. -/
def Readout.PublicationOrigin (readout : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (job : Job) (enforce : Bool) (destination : Usize) (row : Row) : Prop :=
  destination = target ∧ readout.requiresReduction row = false ∧
  ∃ stepped retired,
    readout.host.step_job before job = .ok (.Ok (.Ready (some row)), stepped) ∧
    readout.host.retire_kernel stepped = .ok (.Ok (), retired) ∧
    (!enforce || readout.view.keyed retired target row) = true

theorem Readout.service_publications (readout : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (id : U64) (job : Job) (enforce : Bool) :
    rwlog_answers.solve.service_job readout.host before target id job enforce ⦃ out =>
      PublishDelta (pending before) (pending out.2) (readout.PublicationOrigin before target job enforce) ⦄ := by
  apply WP.spec_mono (service_job_with_route_spec readout.host readout.view readout.law
    (NoPublications (pending := pending)) (by intro _ _ _ a b; exact a.trans b) _ readout.publication_frames before target id job enforce)
  rintro ⟨_, after⟩ ⟨ordinary | ⟨stepped, retired, row, step, paid, keyed, early, routed⟩, _⟩
  · exact ordinary.mono (by nofun)
  · refine (early.mono (by nofun)).trans (routed.mono ?_)
    rintro destination published ⟨owner, rfl, direct⟩
    exact ⟨owner, direct, stepped, retired, step, paid, keyed⟩

/-- The native dispatcher propagates the queue written by the kernel,
including an admission performed before a later error return. -/
theorem Readout.kernel_publications (readout : Readout service pending first allocated rows storage)
    {before after : S} {target : Usize} {id : U64} {job : Job} {enforce : Bool}
    {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Kernel target id job enforce) result after) :
    PublishDelta (pending before) (pending after) (readout.PublicationOrigin before target job enforce) := by
  obtain ⟨_, called, _⟩ := readout.dispatched _ _ _ _ _ _ _ dispatched
  have publications := readout.service_publications before target id job enforce
  rw [called, WP.spec_ok] at publications
  exact publications

open RuntimeQueue (NewTickets)
open RuntimeConsume (IsKernelTicket NoKernel)

/-- A resumed kernel retains the owner, logical ID and key policy of the
dispatched job. The physical ticket is the frontier at the native admit. -/
def ResumeAdmission (storage : StorageAt service pending) (allocated : S → U64)
    (before after : S) (target : Usize) (id : U64) (next : Job) (enforce : Bool) : Prop :=
  producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
    (.Kernel target id next enforce) (storage.cell before target) =
      .ok (.Ok (), storage.storage after, storage.probe after, allocated after, storage.cell after target)

/-- The failed key gate restricts the exact candidate that the old kernel
returned and starts a fresh job whose key policy is already fixed. -/
def Readout.RestrictionAdmission (readout : Readout service pending first allocated rows storage)
    (before after : S) (target : Usize) (row : Row) : Prop :=
  producer.start_kernel storage.fifo target (readout.restrictJob before target row) false
    (storage.cell before target) (storage.debt before) (storage.storage before)
    (storage.probe before) (allocated before) =
      .ok (.Ok (), storage.cell after target, storage.debt after, storage.storage after,
        storage.probe after, allocated after)

/-- A newly queued kernel is a successor of the actual Pending step or
a fresh restriction of the actual Ready row after the key check fails. -/
inductive Readout.KernelOrigin (readout : Readout service pending first allocated rows storage)
    (before after : S) (target : Usize) (id : U64) (job : Job) (enforce : Bool) :
    Ticketed (Work Job Row Reduce Key) → Prop where
  | resume {stepped : S} {next : Job} {reply : core.result.Result Unit Error}
      (step : readout.host.step_job before job = .ok (.Ok (.Pending next), stepped))
      (resumed : readout.host.resume_job stepped target id next enforce = .ok (reply, after))
      (admitted : ResumeAdmission storage allocated stepped after target id next enforce)
      (written : pending after = pending before ++ [⟨allocated before, .Kernel target id next enforce⟩]) :
      KernelOrigin readout before after target id job enforce ⟨allocated before, .Kernel target id next enforce⟩
  | restrict {stepped retired : S} {row : Row} {reply : core.result.Result Unit Error}
      (step : readout.host.step_job before job = .ok (.Ok (.Ready (some row)), stepped))
      (retiredJob : readout.host.retire_kernel stepped = .ok (.Ok (), retired))
      (enforcing : enforce = true) (failed : readout.host.satisfies_key retired target row = .ok false)
      (restricted : readout.host.restrict_row retired target row = .ok (reply, after))
      (admitted : readout.RestrictionAdmission retired after target row)
      (written : pending after = pending before ++
        [⟨allocated retired, .Kernel target (allocated retired) (readout.restrictJob retired target row) false⟩]) :
      KernelOrigin readout before after target id job enforce
        ⟨allocated retired, .Kernel target (allocated retired) (readout.restrictJob retired target row) false⟩

private def Readout.ResumeTickets (_ : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (id : U64) (next : Job) (enforce : Bool) (after : S) : Prop :=
  NewTickets (pending before) (pending after) fun ticket =>
    ResumeAdmission storage allocated before after target id next enforce ∧
    ticket = ⟨allocated before, .Kernel target id next enforce⟩ ∧ pending after = pending before ++ [ticket]

private def Readout.RestrictionTickets (readout : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (row : Row) (after : S) : Prop :=
  NewTickets (pending before) (pending after) fun ticket =>
    readout.RestrictionAdmission before after target row ∧
    ticket = ⟨allocated before, .Kernel target (allocated before) (readout.restrictJob before target row) false⟩ ∧
    pending after = pending before ++ [ticket]

private theorem Readout.ticket_frames (readout : Readout service pending first allocated rows storage) :
    KernelFrames readout.host (fun before after => pending after = pending before ∧ allocated after = allocated before)
      (fun before _ _ after => NoKernel (pending before) (pending after))
      readout.ResumeTickets readout.RestrictionTickets := by
  constructor
  · intro before job
    exact WP.spec_mono (readout.step before job) (fun _ stable => ⟨stable.pending, stable.allocated⟩)
  · intro before target id next enforce
    apply WP.spec_mono (readout.resume before target id next enforce)
    rintro ⟨_, after⟩ ⟨⟨_, rfl⟩ | ⟨_, _, result, called⟩, _⟩
    · exact NewTickets.stable rfl
    · have receipt := RuntimeProducer.admit_spec storage.fifo storage.entries storage.fifoLaw
        (storage.storage before) (storage.probe before) (allocated before)
        (.Kernel target id next enforce) (storage.cell before target)
      rw [called, WP.spec_ok] at receipt
      cases result with
      | Err err =>
        cases err <;> exact NewTickets.stable (by simpa only [storage.aligned] using receipt.1)
      | Ok done =>
        cases done
        have written := storage.aligned before ▸ storage.aligned after ▸ receipt.2.1
        exact NewTickets.append written ⟨called, rfl, written⟩
  · intro before
    exact WP.spec_mono (readout.retire before) (fun _ stable => ⟨stable.pending, stable.allocated⟩)
  · intro before target row
    apply WP.spec_mono (readout.restrict before target row)
    rintro ⟨_, after⟩ (⟨rfl, _, _⟩ | ⟨_, result, called⟩)
    · exact NewTickets.stable rfl
    · have receipt := RuntimeProducer.start_kernel_spec storage.fifo storage.entries storage.fifoLaw
        target (readout.restrictJob before target row) false (storage.cell before target) (storage.debt before)
        (storage.storage before) (storage.probe before) (allocated before)
      rw [called, WP.spec_ok] at receipt
      cases result with
      | Err _ => exact NewTickets.stable (by simpa only [storage.aligned] using receipt.2.2.1)
      | Ok done =>
        cases done
        have written := storage.aligned before ▸ storage.aligned after ▸ receipt.2.2.1.2.1
        exact NewTickets.append written ⟨called, rfl, written⟩
  · intro before target row
    apply WP.spec_mono (readout.reduce before target row)
    rintro ⟨_, after⟩ ⟨_, routed⟩
    split at routed
    · obtain ⟨result, called⟩ := routed
      have receipt := RuntimeProducer.start_reduction_spec storage.fifo storage.entries storage.fifoLaw
        target (readout.reductionState row) (storage.cell before target) (storage.debt before)
        (storage.storage before) (storage.probe before) (allocated before)
      rw [called, WP.spec_ok] at receipt
      cases result with
      | Err _ => exact NewTickets.stable (by simpa only [storage.aligned] using receipt.2.2.1)
      | Ok done =>
        cases done
        refine NewTickets.append (by simpa only [storage.aligned] using receipt.2.2.1.2.1) ?_
        rintro ⟨_, _, _, _, impossible⟩
        cases impossible
    · obtain ⟨result, called⟩ := routed
      have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
        target row (storage.cell before target) (storage.debt before)
        (storage.storage before) (storage.probe before) (allocated before)
      rw [called, WP.spec_ok] at receipt
      cases result with
      | Err _ => exact NewTickets.stable (by simpa only [storage.aligned] using receipt.2.2.1)
      | Ok done =>
        cases done
        refine NewTickets.append (by simpa only [storage.aligned] using receipt.2.2.1.2.1) ?_
        rintro ⟨_, _, _, _, impossible⟩
        cases impossible

theorem Readout.service_kernel_tickets (readout : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (id : U64) (job : Job) (enforce : Bool) :
    rwlog_answers.solve.service_job readout.host before target id job enforce ⦃ out =>
      NewTickets (pending before) (pending out.2)
        (fun ticket => IsKernelTicket ticket → readout.KernelOrigin before out.2 target id job enforce ticket) ⦄ := by
  apply WP.spec_mono (RuntimeMatchService.service_job_with_routes_spec readout.host readout.view readout.law
    (fun before after => pending after = pending before ∧ allocated after = allocated before)
    (by intro _ _ _ a b; exact ⟨b.1.trans a.1, b.2.trans a.2⟩)
    readout.ticket_frames before target id job enforce)
  rintro ⟨_, after⟩ ⟨routed, _⟩
  cases routed with
  | stable same => exact NewTickets.stable same.1
  | resumed step resumed same late =>
    refine (NewTickets.stable same.1).trans (NewTickets.mono late ?_)
    rintro _ ⟨admitted, rfl, written⟩ _
    rw [same.2]
    exact .resume step resumed admitted (by simpa only [same.1, same.2] using written)
  | restricted step retired enforcing failed restricted same late =>
    refine (NewTickets.stable same.1).trans (NewTickets.mono late ?_)
    rintro _ ⟨admitted, rfl, written⟩ _
    exact .restrict step retired enforcing failed restricted admitted (by simpa only [same.1] using written)
  | reduced _ _ _ same late =>
    exact (NewTickets.stable same.1).trans (late.mono (fun _ other kernel => (other kernel).elim))

/-- Every new kernel ticket in the dispatcher's returned queue has a
native admission on the exact serviced job's path, including on errors. -/
theorem Readout.kernel_tickets (readout : Readout service pending first allocated rows storage)
    {before after : S} {target : Usize} {id : U64} {job : Job} {enforce : Bool}
    {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Kernel target id job enforce) result after) :
    NewTickets (pending before) (pending after)
      (fun ticket => IsKernelTicket ticket → readout.KernelOrigin before after target id job enforce ticket) := by
  obtain ⟨_, called, _⟩ := readout.dispatched _ _ _ _ _ _ _ dispatched
  have tickets := readout.service_kernel_tickets before target id job enforce
  rw [called, WP.spec_ok] at tickets
  exact tickets

open RuntimeConsume (IsReductionTicket NoReduction ReductionDelta)

/-- The raw admission for a fresh reduction borrows the destination's
producer and submits the initial state for this candidate. -/
def Readout.ReductionAdmission (readout : Readout service pending first allocated rows storage)
    (before after : S) (target : Usize) (row : Row) : Prop :=
  producer.start_reduction storage.fifo target (readout.reductionState row) (storage.cell before target)
    (storage.debt before) (storage.storage before) (storage.probe before) (allocated before) =
      .ok (.Ok (), storage.cell after target, storage.debt after, storage.storage after,
        storage.probe after, allocated after)

private def Readout.FreshReduction (readout : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (row : Row) (after : S)
    (ticket : Ticketed (Work Job Row Reduce Key)) : Prop :=
  readout.requiresReduction row = true ∧ readout.ReductionAdmission before after target row ∧
    ticket = ⟨allocated before, .Reduce target ⟨allocated before, readout.reductionState row⟩⟩ ∧
    pending after = pending before ++ [ticket]

private theorem Readout.reduction_frames (readout : Readout service pending first allocated rows storage) :
    KernelFrames readout.host (fun before after => NoReduction (pending before) (pending after))
      (fun before target row after =>
        ReductionDelta (pending before) (pending after) (readout.FreshReduction before target row after)) := by
  constructor
  · intro before job
    exact WP.spec_mono (readout.step before job) (fun _ stable => NewTickets.stable stable.pending)
  · intro before target id job enforce
    exact WP.spec_mono (readout.resume before target id job enforce)
      (fun _ receipt => receipt.1.newTickets (by simp [IsReductionTicket]))
  · intro before
    exact WP.spec_mono (readout.retire before) (fun _ stable => NewTickets.stable stable.pending)
  · intro before target row
    apply WP.spec_mono (readout.restrict before target row)
    rintro ⟨_, _⟩ (⟨rfl, _, _⟩ | ⟨_, _, called⟩)
    · exact NewTickets.stable rfl
    · exact (storage.kernel_tickets called).mono (by rintro _ rfl; simp [IsReductionTicket])
  · intro before target row
    apply WP.spec_mono (readout.reduce before target row)
    rintro ⟨_, after⟩ ⟨_, routed⟩
    split at routed
    · rename_i requires
      obtain ⟨result, called⟩ := routed
      have receipt := RuntimeProducer.start_reduction_spec storage.fifo storage.entries storage.fifoLaw
        target (readout.reductionState row) (storage.cell before target) (storage.debt before)
        (storage.storage before) (storage.probe before) (allocated before)
      rw [called, WP.spec_ok] at receipt
      cases result with
      | Err _ => exact NewTickets.stable (by simpa only [storage.aligned] using receipt.2.2.1)
      | Ok done =>
        cases done
        have written := storage.aligned before ▸ storage.aligned after ▸ receipt.2.2.1.2.1
        exact NewTickets.append written (fun _ => ⟨requires, called, rfl, written⟩)
    · obtain ⟨result, called⟩ := routed
      have receipt := RuntimeProducer.start_publication_spec storage.fifo storage.entries storage.fifoLaw
        target row (storage.cell before target) (storage.debt before)
        (storage.storage before) (storage.probe before) (allocated before)
      rw [called, WP.spec_ok] at receipt
      cases result with
      | Err _ => exact NewTickets.stable (by simpa only [storage.aligned] using receipt.2.2.1)
      | Ok done =>
        cases done
        exact NewTickets.append (by simpa only [storage.aligned] using receipt.2.2.1.2.1)
          (by simp [IsReductionTicket])

/-- The row sent to the fresh reduction is the exact native Ready row
after successful retirement and the destination's key gate. -/
def Readout.ReductionOrigin (readout : Readout service pending first allocated rows storage)
    (before after : S) (target : Usize) (job : Job) (enforce : Bool)
    (ticket : Ticketed (Work Job Row Reduce Key)) : Prop :=
  ∃ stepped retired row,
    readout.host.step_job before job = .ok (.Ok (.Ready (some row)), stepped) ∧
    readout.host.retire_kernel stepped = .ok (.Ok (), retired) ∧
    (!enforce || readout.view.keyed retired target row) = true ∧
    readout.requiresReduction row = true ∧
    readout.ReductionAdmission retired after target row ∧
    ticket = ⟨allocated retired, .Reduce target ⟨allocated retired, readout.reductionState row⟩⟩ ∧
    pending after = pending before ++ [ticket]

theorem Readout.service_reductions (readout : Readout service pending first allocated rows storage)
    (before : S) (target : Usize) (id : U64) (job : Job) (enforce : Bool) :
    rwlog_answers.solve.service_job readout.host before target id job enforce ⦃ out =>
      ReductionDelta (pending before) (pending out.2) (readout.ReductionOrigin before out.2 target job enforce) ⦄ := by
  apply WP.spec_mono (service_job_with_route_spec readout.host readout.view readout.law
    (fun before after => NoReduction (pending before) (pending after))
    (by intro _ _ _ early late; exact early.trans late) _ readout.reduction_frames before target id job enforce)
  rintro ⟨_, _⟩ ⟨unchanged | ⟨stepped, retired, row, ready, paid, accepted, early, routed⟩, _⟩
  · exact unchanged.mono (by intro _ none reduced; exact (none reduced).elim)
  · have step := readout.step before job
    rw [ready, WP.spec_ok] at step
    have retire := readout.retire stepped
    rw [paid, WP.spec_ok] at retire
    refine (early.mono (by intro _ none reduced; exact (none reduced).elim)).trans (routed.mono ?_)
    intro ticket candidate reduction
    obtain ⟨requires, admitted, named, written⟩ := candidate reduction
    exact ⟨stepped, retired, row, ready, paid, accepted, requires, admitted, named,
      written.trans (congrArg (· ++ [ticket]) (retire.pending.trans step.pending))⟩

/-- Native dispatch can introduce a fresh reduction even on an error
return. Its admission still identifies the exact accepted candidate. -/
theorem Readout.kernel_reductions (readout : Readout service pending first allocated rows storage)
    {before after : S} {target : Usize} {id : U64} {job : Job} {enforce : Bool}
    {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Kernel target id job enforce) result after) :
    ReductionDelta (pending before) (pending after) (readout.ReductionOrigin before after target job enforce) := by
  obtain ⟨_, called, _⟩ := readout.dispatched _ _ _ _ _ _ _ dispatched
  have reductions := readout.service_reductions before target id job enforce
  rw [called, WP.spec_ok] at reductions
  exact reductions

/-- Solving can append another solver or publication job. It cannot
activate a newly allocated producer. -/
theorem Readout.kernel_quiet_queue (readout : Readout service pending first allocated rows storage)
    {before after : S} {target : Usize} {id : U64} {job : Job} {enforce : Bool}
    {result : core.result.Result Effect Error}
    (dispatched : service.dispatched before (.Kernel target id job enforce) result after) :
    RuntimeConsume.QuietQueue (pending before) (pending after) := by
  let frame : S → S → Prop := fun a b => RuntimeConsume.QuietQueue (pending a) (pending b)
  have callbacks : KernelFrames readout.host frame (fun before _ _ after => frame before after) := by
    constructor
    · intro before job
      exact WP.spec_mono (readout.step before job) (fun _ stable => .same stable.pending)
    · intro before target id next enforce
      exact WP.spec_mono (readout.resume before target id next enforce)
        (fun _ receipt => receipt.1.quiet (by nofun))
    · intro before
      exact WP.spec_mono (readout.retire before) (fun _ stable => .same stable.pending)
    · intro before target row
      apply WP.spec_mono (readout.restrict before target row)
      rintro ⟨_, _⟩ (⟨rfl, _, _⟩ | ⟨_, _, called⟩)
      · exact .same rfl
      · exact storage.kernel_quiet called
    · intro before target row
      apply WP.spec_mono (readout.reduce before target row)
      rintro ⟨_, after⟩ ⟨_, routed⟩
      split at routed
      · obtain ⟨_, called⟩ := routed
        exact storage.reduction_quiet called
      · obtain ⟨_, called⟩ := routed
        exact storage.publication_quiet called
  obtain ⟨_, called, _⟩ := readout.dispatched _ _ _ _ _ _ _ dispatched
  have tracked := service_job_with_frame_spec readout.host _ readout.semantics frame
    (by intro _ _ _ early late; exact early.trans late) callbacks before target id job enforce
  rw [called, WP.spec_ok] at tracked
  exact tracked.1

/-- The exact host step produces the successor stored in the appended
ticket. Stepping the job itself preserves the queue and its frontier. -/
theorem Readout.pending_ticket (readout : Readout service pending first allocated rows storage)
    {before after : S} {target : Usize} {id : U64} {job : Job} {enforce : Bool}
    (called : rwlog_answers.solve.service_job readout.host before target id job enforce = .ok (.Ok .Pending, after)) :
    ∃ stepped next,
      readout.host.step_job before job = .ok (.Ok (.Pending next), stepped) ∧
      pending after = pending before ++ [⟨allocated before, .Kernel target id next enforce⟩] := by
  have receipt := readout.service_spec before target id job enforce
  rw [called, WP.spec_ok] at receipt
  obtain ⟨stepped, next, ⟨_, ran, sameAgenda, sameFrontier⟩, _, queued⟩ := receipt.2
  exact ⟨stepped, next, ran, by simpa only [sameAgenda, sameFrontier] using queued⟩

/-- The native continuations of an admitted job keep its logical owner,
ID, and key policy as the successor payload replaces the old one. -/
inductive Readout.Continues (readout : Readout service pending first allocated rows storage)
    (target : Usize) (id : U64) (enforce : Bool) (initial : Job) : Job → Prop where
  | start : Continues readout target id enforce initial initial
  | pause {before after stepped : S} {job next : Job} :
      Continues readout target id enforce initial job →
      readout.host.step_job before job = .ok (.Ok (.Pending next), stepped) →
      pending after = pending before ++ [⟨allocated before, .Kernel target id next enforce⟩] →
      Continues readout target id enforce initial next

theorem Readout.Continues.after_pause
    {readout : Readout service pending first allocated rows storage} {before after : S}
    {target : Usize} {id : U64} {enforce : Bool} {initial job : Job}
    (input : readout.Continues target id enforce initial job)
    (called : rwlog_answers.solve.service_job readout.host before target id job enforce = .ok (.Ok .Pending, after)) :
    ∃ next, readout.Continues target id enforce initial next ∧
      pending after = pending before ++ [⟨allocated before, .Kernel target id next enforce⟩] := by
  obtain ⟨_, next, stepped, queued⟩ := readout.pending_ticket called
  exact ⟨next, .pause input stepped queued, queued⟩

end RwLogVerified.RuntimeKernel
