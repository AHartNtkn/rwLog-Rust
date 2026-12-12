import RwLogVerified.RuntimeComponent
import RwLogVerified.RuntimeConsume

namespace RwLogVerified.RuntimeComponentDispatch

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeConsume (Frame PublishDelta StableFields StorageAt Work rowWork)
open RuntimeProducer (ServiceView)
open RuntimeRelay (ClosureAgendaAt)
open queue (Ticketed)

variable {S Job Row Reduce Key Effect Error : Type}

section Dispatch
variable {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
  {pending : S → List (Ticketed (Work Job Row Reduce Key))}
  {first allocated : S → U64} {rows : S → List Row} {valid : S → Prop}

/-- Stamping changes only the mark on the selected producer. -/
def stateFields (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64)
    (rows : S → List Row) (valid : S → Prop) (state : S) :=
  (first state, allocated state, pending state, rowWork service state, rows state, valid state)

private theorem stable_fields_at {before after : S}
    (same : stateFields service pending first allocated rows valid after =
      stateFields service pending first allocated rows valid before)
    (ready : valid before) : valid after ∧ StableFields service pending first allocated rows before after := by
  simp only [stateFields, Prod.mk.injEq] at same
  obtain ⟨sameFirst, sameEnd, sameQueue, sameCharge, sameRows, sameValid⟩ := same
  exact ⟨sameValid.symm ▸ ready, sameFirst, sameEnd, sameQueue, congrFun sameCharge, sameRows⟩

/-- Physical fields of the active component walk and its waiting list.
The only new agenda ticket issued here is the unowned follow-up visit. -/
structure Readout (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64)
    (rows : S → List Row) (storage : StorageAt service pending)
    (closing : completion.TableClosure S Error) (invalid : Error) (valid : S → Prop) where
  graph : completion.ComponentGraph S
  requests : completion.ComponentRequests S
  native : completion.ComponentAgenda S Error
  conversion : core.convert.From Error completion.ComponentError
  convert : completion.ComponentError → Error
  convertLaw : ∀ error, conversion.from error ⦃ result => result = convert error ⦄
  marks : S → Usize → U64
  dependencies : S → Usize → Option RuntimeComponent.Dependencies
  graphLaw : RuntimeComponent.GraphAt graph marks dependencies
  stampFrame : RuntimeComponent.StampFrame graph (stateFields service pending first allocated rows valid)
  requestView : RuntimeCompletion.ComponentRequestView S
  requestLaw : RuntimeCompletion.ComponentRequestLaws requests requestView valid
  retain : ∀ before probe after, requestView.retained before probe after →
    StableFields service pending first allocated rows before after
  release : ∀ before root after, requestView.released before root after →
    StableFields service pending first allocated rows before after
  takeActive : ∀ before, valid before → native.take_active_component before ⦃ (_, after) =>
    valid after ∧ StableFields service pending first allocated rows before after ⦄
  takeWaiting : ∀ before, valid before → native.take_waiting_component before ⦃ (_, after) =>
    valid after ∧ StableFields service pending first allocated rows before after ⦄
  stamp : ∀ before, valid before → native.component_stamp before ⦃ token => token = first before ⦄
  more : ∀ before, valid before → native.has_component_work before ⦃ _ => True ⦄
  schedule : ∀ before, valid before → native.schedule_component_visit before ⦃ (_, after) =>
    first after = first before ∧ rows after = rows before ∧
    (∀ table, rowWork service after table = rowWork service before table) ∧
    ∃ result, producer.admit storage.fifo (storage.storage before) (storage.probe before)
      (allocated before) .Closure none =
        .ok (result, storage.storage after, storage.probe after, allocated after, none) ⦄
  clear : ∀ before, valid before → native.clear_component_ticket before ⦃ after =>
    StableFields service pending first allocated rows before after ⦄
  dispatched : ∀ before result after, service.dispatched before .Closure result after →
    ∃ outcome, completion.service_component_ticket graph closing requests native conversion before invalid =
      .ok (outcome, after)

variable {storage : StorageAt service pending} {closing : completion.TableClosure S Error} {invalid : Error}

/-- Effects of the component controller's mutating callbacks, projected
into the relation carried through its native service. -/
structure Frames (readout : Readout service pending first allocated rows storage closing invalid valid)
    (frame : S → S → Prop) : Prop where
  stable : ∀ before after, StableFields service pending first allocated rows before after → frame before after
  schedule : ∀ before, valid before → readout.native.schedule_component_visit before ⦃ out => frame before out.2 ⦄
  check : ∀ before target result after, service.checked before target result after → frame before after
  sealTable : ∀ before target result after, service.closure.sealTable before target result after → frame before after

/-- Exact component walker frames can observe the native visit that
selected a retry or seal and the release that immediately preceded it. -/
structure ExactFrames (readout : Readout service pending first allocated rows storage closing invalid valid)
    (frame : S → S → Prop) where
  Snapshot : Type
  snapshot : S → Snapshot
  stamp : RuntimeComponent.StampFrame readout.graph snapshot
  stamped : ∀ before after, valid before → snapshot after = snapshot before → frame before after
  retain : ∀ before probe after, readout.requestView.retained before probe after → frame before after
  release : ∀ before root after, readout.requestView.released before root after → frame before after
  takeActive : ∀ before, valid before → readout.native.take_active_component before ⦃ out => frame before out.2 ⦄
  takeWaiting : ∀ before, valid before → readout.native.take_waiting_component before ⦃ out => frame before out.2 ⦄
  clear : ∀ before, valid before → readout.native.clear_component_ticket before ⦃ frame before ⦄
  schedule : ∀ before, valid before → readout.native.schedule_component_visit before ⦃ out => frame before out.2 ⦄
  retry : ∀ before probe stamped next target released result after,
    completion.service_component readout.graph before probe = .ok (.Ok (.Retry target), stamped, next) →
    readout.requestView.released stamped target released →
    service.checked released target result after → frame released after
  sealComponent : ∀ before probe stamped next target released result after,
    completion.service_component readout.graph before probe = .ok (.Ok (.Sealed target), stamped, next) →
    readout.requestView.released stamped target released →
    service.closure.sealTable released target result after → frame released after

/-- Component preparations and the single result callback carry separate
relations, so a prefix can reach the exact release read. -/
structure ExactSplitFrames (readout : Readout service pending first allocated rows storage closing invalid valid)
    (frame : S → S → Prop) (callback : S → S → Prop) where
  Snapshot : Type
  snapshot : S → Snapshot
  stamp : RuntimeComponent.StampFrame readout.graph snapshot
  stamped : ∀ before after, valid before → snapshot after = snapshot before → frame before after
  retain : ∀ before probe after, readout.requestView.retained before probe after → frame before after
  release : ∀ before root after, readout.requestView.released before root after → frame before after
  takeActive : ∀ before, valid before → readout.native.take_active_component before ⦃ out => frame before out.2 ⦄
  takeWaiting : ∀ before, valid before → readout.native.take_waiting_component before ⦃ out => frame before out.2 ⦄
  clear : ∀ before, valid before → readout.native.clear_component_ticket before ⦃ frame before ⦄
  schedule : ∀ before, valid before → readout.native.schedule_component_visit before ⦃ out => frame before out.2 ⦄
  retry : ∀ before probe stamped next target released result after,
    completion.service_component readout.graph before probe = .ok (.Ok (.Retry target), stamped, next) →
    readout.requestView.released stamped target released →
    service.checked released target result after → callback released after
  sealComponent : ∀ before probe stamped next target released result after,
    completion.service_component readout.graph before probe = .ok (.Ok (.Sealed target), stamped, next) →
    readout.requestView.released stamped target released →
    service.closure.sealTable released target result after → callback released after

private theorem ExactSplitFrames.stamp_both
    {readout : Readout service pending first allocated rows storage closing invalid valid}
    {frame callback : S → S → Prop} (frames : ExactSplitFrames readout frame callback) :
    RuntimeComponent.StampFrame readout.graph
      (fun state => (stateFields service pending first allocated rows valid state, frames.snapshot state)) := by
  intro state node token
  exact WP.spec_mono (WP.spec_and (readout.stampFrame state node token) (frames.stamp state node token))
    (fun _ same => Prod.ext same.1 same.2)

private theorem Readout.finish_exact_frame_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    {frame callback : S → S → Prop} (frames : ExactSplitFrames readout frame callback) (before : S) (ready : valid before) :
    completion.finish_component_ticket readout.native before ⦃ out => frame before out.2 ⦄ := by
  unfold completion.finish_component_ticket
  step with readout.more before ready as ⟨waiting⟩
  cases waiting with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    step with frames.clear before ready as ⟨after, kept⟩
    exact kept
  | true =>
    simp only [ite_true]
    step with frames.schedule before ready as ⟨result, after, admitted⟩
    cases result <;> simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using admitted

private theorem Readout.advance_exact_frame_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    {frame callback : S → S → Prop}
    (compose : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (enter : ∀ ⦃before between after⦄, frame before between → callback between after → callback before after)
    (frames : ExactSplitFrames readout frame callback)
    (before : S) (probe : completion.ComponentProbe) (ready : valid before) :
    completion.advance_component readout.graph closing readout.requests readout.conversion before probe ⦃ out =>
      valid out.2 ∧ (frame before out.2 ∨ callback before out.2) ⦄ := by
  have visit := RuntimeComponent.service_component_with_frame_spec readout.graph readout.marks readout.dependencies
    readout.graphLaw _ frames.stamp_both before probe
  cases ran : completion.service_component readout.graph before probe using Result.cases with
  | vis effect next => exact ((WP.spec_vis _ _).mp (ran ▸ visit)).elim
  | div => exact (WP.spec_div.mp (ran ▸ visit)).elim
  | ret output =>
    obtain ⟨event, stamped, next⟩ := output
    rw [ran, WP.spec_ok] at visit
    obtain ⟨visited, _⟩ := stable_fields_at (congrArg Prod.fst visit.2) ready
    apply WP.spec_mono (RuntimeCompletion.advance_component_spec readout.graph readout.conversion
      closureLaw readout.requestLaw readout.convert readout.convertLaw ran visited)
    rintro ⟨result, after⟩ ⟨healthy, effect⟩
    refine ⟨healthy, ?_⟩
    have prepared := frames.stamped _ _ ready (congrArg Prod.snd visit.2)
    cases event with
    | Err error =>
      have same : after = stamped := effect.2
      subst after
      exact .inl prepared
    | Ok step =>
      cases step with
      | Pending => exact .inl (compose prepared (frames.retain stamped next after effect.2))
      | Busy root => exact .inl (compose prepared (frames.release stamped root after effect.2))
      | Retry root =>
        obtain ⟨released, freed, checked⟩ := effect
        exact .inr (enter (compose prepared (frames.release _ _ _ freed)) (frames.retry _ _ _ _ _ _ _ _ ran freed checked))
      | Sealed root =>
        obtain ⟨released, freed, sealed⟩ := effect
        exact .inr (enter (compose prepared (frames.release _ _ _ freed)) (frames.sealComponent _ _ _ _ _ _ _ _ ran freed sealed))

/-- A visit runs at most one outcome callback. The intervening controller writes
are composed only before or after that invocation. -/
theorem Readout.service_exact_split_frame_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    {frame callback : S → S → Prop}
    (compose : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (enter : ∀ ⦃before between after⦄, frame before between → callback between after → callback before after)
    (finish : ∀ ⦃before between after⦄, callback before between → frame between after → callback before after)
    (frames : ExactSplitFrames readout frame callback)
    (before : S) (ready : valid before) :
    completion.service_component_ticket readout.graph closing readout.requests readout.native readout.conversion
      before invalid ⦃ out => frame before out.2 ∨ callback before out.2 ⦄ := by
  have advance (state : S) (probe : completion.ComponentProbe) (healthy : valid state)
      (prior : frame before state) :
      completion.visit_component_ticket readout.graph closing readout.requests readout.native readout.conversion
        state probe ⦃ out => frame before out.2 ∨ callback before out.2 ⦄ := by
    unfold completion.visit_component_ticket
    step with readout.advance_exact_frame_spec closureLaw compose enter frames state probe healthy as
      ⟨result, after, healthyAfter, advanced⟩
    have preceding := advanced.imp (compose prior) (enter prior)
    cases result with
    | Err error =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using preceding
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      exact WP.spec_mono (readout.finish_exact_frame_spec frames after healthyAfter) fun _ finished => preceding.imp (compose · finished) (finish · finished)
  have release (state : S) (root : Usize) (healthy : valid state)
      (prior : frame before state) :
      (do
        let after ← readout.requests.release_component state root
        completion.finish_component_ticket readout.native after) ⦃
        out => frame before out.2 ∨ callback before out.2 ⦄ := by
    step with readout.requestLaw.release state root healthy as ⟨released, validReleased, freed⟩
    exact WP.spec_mono (readout.finish_exact_frame_spec frames released validReleased) fun _ finished =>
      .inl (compose (compose prior (frames.release state root released freed)) finished)
  unfold completion.service_component_ticket
  step with WP.spec_and (readout.takeActive before ready) (frames.takeActive before ready) as
    ⟨active, afterActive, activeValid, _, tookActive⟩
  cases active with
  | some probe => exact advance afterActive probe activeValid tookActive
  | none =>
    step with WP.spec_and (readout.takeWaiting afterActive activeValid) (frames.takeWaiting afterActive activeValid) as
      ⟨waiting, afterWaiting, waitingValid, _, tookWaiting⟩
    have removed := compose tookActive tookWaiting
    cases waiting with
    | none =>
      simpa [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using (Or.inl removed : frame before afterWaiting ∨ callback before afterWaiting)
    | some root =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step with closureLaw.sealed afterWaiting root waitingValid as ⟨closed, readClosed⟩
      cases closed with
      | Err error =>
        simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using (Or.inl removed : frame before afterWaiting ∨ callback before afterWaiting)
      | Ok closed =>
        simp only [Std.bind_ok]
        cases closed with
        | true => exact release afterWaiting root waitingValid removed
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          step with closureLaw.pending afterWaiting root waitingValid as ⟨count, readCount⟩
          split
          · exact release afterWaiting root waitingValid removed
          · step with readout.stamp afterWaiting waitingValid as ⟨stamp, stampAt⟩
            have begin := RuntimeComponent.begin_component_with_frame_spec readout.graph readout.marks
              readout.dependencies readout.graphLaw
              (fun state => (stateFields service pending first allocated rows valid state, frames.snapshot state))
              frames.stamp_both afterWaiting root stamp
            refine WP.spec_bind begin ?_
            rintro ⟨began, started⟩ ⟨same, _⟩
            obtain ⟨startedValid, _⟩ := stable_fields_at (congrArg Prod.fst same) waitingValid
            have preceding := compose removed (frames.stamped _ _ waitingValid (congrArg Prod.snd same))
            cases began with
            | Ok probe =>
              change Std.bind _ _ ⦃ _ => _ ⦄
              rw [Std.bind_ok]
              exact advance started probe startedValid preceding
            | Err error =>
              change Std.bind _ _ ⦃ _ => _ ⦄
              rw [Std.bind_ok]
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
              have mapped : (do
                  let err ← readout.conversion.from error
                  ok (core.result.Result.Err err : core.result.Result Unit Error)) ⦃ _ => True ⦄ := by
                step with readout.convertLaw error
              exact WP.spec_bind mapped fun _ _ => (WP.spec_ok _).mpr (.inl preceding)

theorem Readout.service_exact_frame_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    {frame : S → S → Prop}
    (compose : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (frames : ExactFrames readout frame) (before : S) (ready : valid before) :
    completion.service_component_ticket readout.graph closing readout.requests readout.native readout.conversion
      before invalid ⦃ out => frame before out.2 ⦄ :=
  WP.spec_mono (readout.service_exact_split_frame_spec closureLaw compose compose compose
    { Snapshot := frames.Snapshot
      snapshot := frames.snapshot
      stamp := frames.stamp
      stamped := frames.stamped
      retain := frames.retain
      release := frames.release
      takeActive := frames.takeActive
      takeWaiting := frames.takeWaiting
      clear := frames.clear
      schedule := frames.schedule
      retry := frames.retry
      sealComponent := frames.sealComponent } before ready) (fun _ result => result.elim id id)

theorem Readout.service_frame_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    {frame : S → S → Prop}
    (compose : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (frames : Frames readout frame)
    (before : S) (ready : valid before) :
    completion.service_component_ticket readout.graph closing readout.requests readout.native readout.conversion
      before invalid ⦃ out => frame before out.2 ⦄ :=
  readout.service_exact_frame_spec closureLaw compose
    { Snapshot := _
      snapshot := stateFields service pending first allocated rows valid
      stamp := readout.stampFrame
      stamped := fun _ _ ready same => frames.stable _ _ (stable_fields_at same ready).2
      retain := fun _ _ _ kept => frames.stable _ _ (readout.retain _ _ _ kept)
      release := fun _ _ _ freed => frames.stable _ _ (readout.release _ _ _ freed)
      takeActive := fun _ ready => WP.spec_mono (readout.takeActive _ ready) (fun _ h => frames.stable _ _ h.2)
      takeWaiting := fun _ ready => WP.spec_mono (readout.takeWaiting _ ready) (fun _ h => frames.stable _ _ h.2)
      clear := fun _ ready => WP.spec_mono (readout.clear _ ready) (fun _ h => frames.stable _ _ h)
      schedule := frames.schedule
      retry := fun _ _ _ _ _ _ _ _ _ _ checked => frames.check _ _ _ _ checked
      sealComponent := fun _ _ _ _ _ _ _ _ _ _ sealed => frames.sealTable _ _ _ _ sealed }
    before ready

/-- A closure ticket accounts for its visit, table check or seal, and its
optional successor. Errors keep the native steps already performed. -/
theorem Readout.service_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    (checks : ClosureAgendaAt service.closure pending first allocated (rowWork service))
    (closeRows : ∀ before target result after, service.checked before target result after → rows after = rows before)
    (sealRows : ∀ before target result after, service.closure.sealTable before target result after → rows after = rows before)
    (before : S) (ready : valid before) :
    completion.service_component_ticket readout.graph closing readout.requests readout.native readout.conversion
      before invalid ⦃ out => Frame service pending first allocated rows before out.2 ⦄ :=
  readout.service_frame_spec closureLaw (frame := Frame service pending first allocated rows)
    (by
      intro _ _ _ early late
      exact ⟨early.1.trans late.1, late.2.trans early.2⟩)
    ⟨fun _ _ stable => stable.frame,
      fun before ready => by
        apply WP.spec_mono (readout.schedule before ready)
        rintro ⟨_, after⟩ ⟨front, retained, counts, _, admitted⟩
        exact storage.unowned (task := .Closure) rfl front retained counts admitted,
      fun before target result after checked =>
        ⟨RuntimeRelay.closure_agenda_steps checks checked, closeRows before target result after checked⟩,
      fun before target result after sealed =>
        ⟨checks.sealTable _ _ _ _ sealed, sealRows before target result after sealed⟩⟩
    before ready

theorem Readout.closure_steps (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    (checks : ClosureAgendaAt service.closure pending first allocated (rowWork service))
    (closeRows : ∀ before target result after, service.checked before target result after → rows after = rows before)
    (sealRows : ∀ before target result after, service.closure.sealTable before target result after → rows after = rows before)
    {before after : S} {result : core.result.Result Effect Error}
    (ready : valid before) (dispatched : service.dispatched before .Closure result after) :
    Frame service pending first allocated rows before after := by
  obtain ⟨_, called⟩ := readout.dispatched before result after dispatched
  have native := readout.service_spec closureLaw checks closeRows sealRows before ready
  rw [called, WP.spec_ok] at native
  exact native

/-- Stamping, releasing or retaining the component, and scheduling its
next visit add no publications. The actual retry or seal keeps its
separate callback frame on success and error. -/
theorem Readout.closure_no_publications (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    (checkedDelta : ∀ before target result after, service.checked before target result after →
      PublishDelta (pending before) (pending after) (fun _ _ => False))
    (sealDelta : ∀ before target result after, service.closure.sealTable before target result after →
      PublishDelta (pending before) (pending after) (fun _ _ => False))
    {before after : S} {result : core.result.Result Effect Error}
    (ready : valid before) (dispatched : service.dispatched before .Closure result after) :
    PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  obtain ⟨_, called⟩ := readout.dispatched before result after dispatched
  let frame := fun before after => PublishDelta (pending before) (pending after) (fun _ _ => False)
  have native := readout.service_frame_spec closureLaw (frame := frame) (by
      intro _ _ _ early late
      exact early.trans late)
    ⟨fun _ _ stable => .stable stable.pending,
      fun before ready => by
        apply WP.spec_mono (readout.schedule before ready)
        rintro ⟨_, after⟩ ⟨_, _, _, _, admitted⟩
        exact storage.admit_publish_delta admitted (by nofun),
      checkedDelta, sealDelta⟩ before ready
  rw [called, WP.spec_ok] at native
  exact native

end Dispatch

end RwLogVerified.RuntimeComponentDispatch
