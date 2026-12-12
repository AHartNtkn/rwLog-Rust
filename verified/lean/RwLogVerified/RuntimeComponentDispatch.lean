import RwLogVerified.RuntimeComponent
import RwLogVerified.RuntimeConsume

namespace RwLogVerified.RuntimeComponentDispatch

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeConsume (Frame StableFields StorageAt Work rowWork)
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

private theorem stable_at {before after : S}
    (same : stateFields service pending first allocated rows valid after =
      stateFields service pending first allocated rows valid before)
    (ready : valid before) : valid after ∧ Frame service pending first allocated rows before after := by
  simp only [stateFields, Prod.mk.injEq] at same
  obtain ⟨sameFirst, sameEnd, sameQueue, sameCharge, sameRows, sameValid⟩ := same
  exact ⟨sameValid.symm ▸ ready,
    ⟨Relation.ReflTransGen.single (.stable sameFirst sameEnd sameQueue (congrFun sameCharge)), sameRows⟩⟩

private theorem frame_trans {a b c : S} (early : Frame service pending first allocated rows a b)
    (late : Frame service pending first allocated rows b c) :
    Frame service pending first allocated rows a c :=
  ⟨early.1.trans late.1, late.2.trans early.2⟩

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

private theorem Readout.finish_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    (before : S) (ready : valid before) :
    completion.finish_component_ticket readout.native before ⦃ out =>
      Frame service pending first allocated rows before out.2 ⦄ := by
  unfold completion.finish_component_ticket
  step with readout.more before ready as ⟨waiting⟩
  cases waiting with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    step with readout.clear before ready as ⟨after, kept⟩
    exact kept.frame
  | true =>
    simp only [ite_true]
    step with readout.schedule before ready as ⟨result, after, start, kept, counts, _, called⟩
    have admitted := storage.unowned (task := .Closure) rfl start kept counts called
    cases result <;> simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using admitted

private theorem Readout.advance_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    (checks : ClosureAgendaAt service.closure pending first allocated (rowWork service))
    (closeRows : ∀ before target result after, service.checked before target result after → rows after = rows before)
    (sealRows : ∀ before target result after, service.closure.sealTable before target result after → rows after = rows before)
    (before : S) (probe : completion.ComponentProbe) (ready : valid before) :
    completion.advance_component readout.graph closing readout.requests readout.conversion before probe ⦃ out =>
      valid out.2 ∧ Frame service pending first allocated rows before out.2 ⦄ := by
  have visit := RuntimeComponent.service_component_with_frame_spec readout.graph readout.marks readout.dependencies
    readout.graphLaw _ readout.stampFrame before probe
  cases ran : completion.service_component readout.graph before probe using Result.cases with
  | vis effect next => exact ((WP.spec_vis _ _).mp (ran ▸ visit)).elim
  | div => exact (WP.spec_div.mp (ran ▸ visit)).elim
  | ret output =>
    obtain ⟨event, stamped, next⟩ := output
    rw [ran, WP.spec_ok] at visit
    obtain ⟨visited, markFrame⟩ := stable_at visit.2 ready
    apply WP.spec_mono (RuntimeCompletion.advance_component_spec readout.graph readout.conversion
      closureLaw readout.requestLaw readout.convert readout.convertLaw ran visited)
    rintro ⟨result, after⟩ ⟨healthy, effect⟩
    refine ⟨healthy, frame_trans markFrame ?_⟩
    cases event with
    | Err error =>
      have same : after = stamped := effect.2
      subst after
      exact ⟨.refl, rfl⟩
    | Ok step =>
      cases step with
      | Pending => exact (readout.retain stamped next after effect.2).frame
      | Busy root => exact (readout.release stamped root after effect.2).frame
      | Retry root =>
        obtain ⟨released, freed, checked⟩ := effect
        exact frame_trans (readout.release stamped root released freed).frame
          ⟨RuntimeRelay.closure_agenda_steps checks checked, closeRows released root result after checked⟩
      | Sealed root =>
        obtain ⟨released, freed, sealed⟩ := effect
        exact frame_trans (readout.release stamped root released freed).frame
          ⟨RuntimeRelay.seal_agenda_steps checks sealed, sealRows released root result after sealed⟩

/-- A closure ticket accounts for its visit, table check or seal, and its
optional successor. Errors keep the native steps already performed. -/
theorem Readout.service_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    (checks : ClosureAgendaAt service.closure pending first allocated (rowWork service))
    (closeRows : ∀ before target result after, service.checked before target result after → rows after = rows before)
    (sealRows : ∀ before target result after, service.closure.sealTable before target result after → rows after = rows before)
    (before : S) (ready : valid before) :
    completion.service_component_ticket readout.graph closing readout.requests readout.native readout.conversion
      before invalid ⦃ out => Frame service pending first allocated rows before out.2 ⦄ := by
  have advance (state : S) (probe : completion.ComponentProbe) (healthy : valid state)
      (prior : Frame service pending first allocated rows before state) :
      completion.visit_component_ticket readout.graph closing readout.requests readout.native readout.conversion
        state probe ⦃ out => Frame service pending first allocated rows before out.2 ⦄ := by
    unfold completion.visit_component_ticket
    step with readout.advance_spec closureLaw checks closeRows sealRows state probe healthy as
      ⟨result, after, healthyAfter, advanced, kept⟩
    have preceding := frame_trans prior ⟨advanced, kept⟩
    cases result with
    | Err error =>
      simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using preceding
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      exact WP.spec_mono (readout.finish_spec after healthyAfter) fun _ finished => frame_trans preceding finished
  have release (state : S) (root : Usize) (healthy : valid state)
      (prior : Frame service pending first allocated rows before state) :
      (do
        let after ← readout.requests.release_component state root
        completion.finish_component_ticket readout.native after) ⦃
        out => Frame service pending first allocated rows before out.2 ⦄ := by
    step with readout.requestLaw.release state root healthy as ⟨released, validReleased, freed⟩
    exact WP.spec_mono (readout.finish_spec released validReleased) fun _ finished =>
      frame_trans (frame_trans prior (readout.release state root released freed).frame) finished
  unfold completion.service_component_ticket
  step with readout.takeActive before ready as ⟨active, afterActive, activeValid, tookActive⟩
  cases active with
  | some probe => exact advance afterActive probe activeValid tookActive.frame
  | none =>
    step with readout.takeWaiting afterActive activeValid as ⟨waiting, afterWaiting, waitingValid, tookWaiting⟩
    have removed := frame_trans tookActive.frame tookWaiting.frame
    cases waiting with
    | none =>
      simpa [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using removed
    | some root =>
      simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      step with closureLaw.sealed afterWaiting root waitingValid as ⟨closed, readClosed⟩
      cases closed with
      | Err error =>
        simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using removed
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
            step with RuntimeComponent.begin_component_with_frame_spec readout.graph readout.marks
              readout.dependencies readout.graphLaw _ readout.stampFrame afterWaiting root stamp as
              ⟨began, started, same, _⟩
            obtain ⟨startedValid, marked⟩ := stable_at same waitingValid
            have preceding := frame_trans removed marked
            cases began with
            | Ok probe =>
              simpa only [Std.bind_ok] using advance started probe startedValid preceding
            | Err error =>
              simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Std.bind_ok]
              have mapped : (do
                  let err ← readout.conversion.from error
                  ok (core.result.Result.Err err : core.result.Result Unit Error)) ⦃ _ => True ⦄ := by
                step with readout.convertLaw error
              exact WP.spec_bind mapped fun _ _ => (WP.spec_ok _).mpr preceding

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

end Dispatch

end RwLogVerified.RuntimeComponentDispatch
