import RwLogVerified.RuntimeConsume

namespace RwLogVerified.RuntimeCloseReaders

open Aeneas Aeneas.Std Result rwlog_agenda
open RuntimeConsume (Frame PublishDelta StorageAt Work rowWork)
open RuntimeProducer (ServiceView)
open RuntimeRelay (ClosureAgendaAt)
open queue (Ticketed)

variable {S Job Row Reduce Key Effect Error : Type}

/-- The native reader notice borrows its sealed source and uses the
shared closure check before admitting the next notice. -/
structure Readout (service : ServiceView S (Work Job Row Reduce Key) Effect Error)
    (pending : S → List (Ticketed (Work Job Row Reduce Key))) (first allocated : S → U64)
    (rows : S → List Row) (storage : StorageAt service pending)
    (closing : completion.TableClosure S Error) (invalid : Error) (valid : S → Prop) where
  native : delivery.CloseReadersHost S Error
  source : S → Usize → core.result.Result (Slice (delivery.Reader delivery.Consumer) × Bool) Error
  read : ∀ before sourceId, valid before → native.closed_readers before sourceId ⦃ out => out = source before sourceId ⦄
  resume : ∀ before sourceId next limit, valid before →
    native.resume_close_readers before sourceId next limit ⦃ (_, after) =>
      first after = first before ∧ rows after = rows before ∧
      (∀ table, rowWork service after table = rowWork service before table) ∧
      ∃ result, producer.admit storage.fifo (storage.storage before) (storage.probe before) (allocated before)
        (.CloseReaders sourceId next limit) none =
          .ok (result, storage.storage after, storage.probe after, allocated after, none) ⦄
  dispatched : ∀ before sourceId next limit result after,
    service.dispatched before (.CloseReaders sourceId next limit) result after →
    ∃ observed, delivery.service_close_readers native closing before sourceId next limit invalid = .ok (observed, after)

section CloseReaders

variable {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
  {pending : S → List (Ticketed (Work Job Row Reduce Key))} {first allocated : S → U64} {rows : S → List Row}
  {storage : StorageAt service pending} {closing : completion.TableClosure S Error} {invalid : Error} {valid : S → Prop}

theorem Readout.service_check_frame_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    (steady frame : S → S → Prop) (reflexive : ∀ state, steady state state)
    (lift : ∀ ⦃before after⦄, steady before after → frame before after)
    (compose : ∀ ⦃before between after⦄, frame before between → steady between after → frame before after)
    (checkFrame : ∀ before target result after, service.checked before target result after → frame before after)
    (resumeFrame : ∀ before source next limit, valid before →
      readout.native.resume_close_readers before source next limit ⦃ out => steady before out.2 ⦄)
    (before : S) (source next limit : Usize) (ready : valid before) :
    delivery.service_close_readers readout.native closing before source next limit invalid ⦃ out =>
      frame before out.2 ⦄ := by
  have unchanged := lift (reflexive before)
  unfold delivery.service_close_readers
  step with readout.read before source ready as ⟨result, sourceAt⟩
  cases result with
  | Err error =>
    simpa [core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using unchanged
  | Ok payload =>
    obtain ⟨readers, closed⟩ := payload
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with RuntimeRelay.close_notice_spec readers closed next limit as ⟨selected, selectedAt⟩
    cases selected with
    | none =>
      simpa [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.convert.FromSame.from,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using unchanged
    | some notice =>
      obtain ⟨target, resume⟩ := notice
      simp only [core.option.Option.ok_or, Std.bind_ok]
      step with RuntimeCompletion.check_table_spec closureLaw before target ready as ⟨checked, afterCheck, healthy, happened⟩
      have carried := checkFrame before target checked afterCheck happened
      cases checked with
      | Err error =>
        simpa [core.convert.FromSame.from,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using carried
      | Ok _ =>
        simp only [Std.bind_ok]
        cases resume with
        | none => exact (WP.spec_ok _).mpr carried
        | some after =>
          step with resumeFrame afterCheck source after limit healthy as ⟨resumed, final, continued⟩
          have complete := compose carried continued
          cases resumed <;> simpa [core.convert.FromSame.from,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok] using complete

theorem Readout.service_frame_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    (frame : S → S → Prop) (reflexive : ∀ state, frame state state)
    (transitive : ∀ ⦃before between after⦄, frame before between → frame between after → frame before after)
    (checkFrame : ∀ before target result after, service.checked before target result after → frame before after)
    (resumeFrame : ∀ before source next limit, valid before →
      readout.native.resume_close_readers before source next limit ⦃ out => frame before out.2 ⦄)
    (before : S) (source next limit : Usize) (ready : valid before) :
    delivery.service_close_readers readout.native closing before source next limit invalid ⦃ out =>
      frame before out.2 ⦄ :=
  readout.service_check_frame_spec closureLaw frame frame reflexive (by intros; assumption) transitive checkFrame resumeFrame
    before source next limit ready

/-- The exact selected reader reaches the closure controller. Only a
successful check resumes the same sealed prefix, even when either
callback can fail after an earlier agenda write. -/
theorem Readout.service_spec (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    (checks : ClosureAgendaAt service.closure pending first allocated (rowWork service))
    (closeRows : ∀ state target result after, service.checked state target result after → rows after = rows state)
    (before : S) (source next limit : Usize) (ready : valid before) :
    delivery.service_close_readers readout.native closing before source next limit invalid ⦃ out =>
      Frame service pending first allocated rows before out.2 ⦄ :=
  readout.service_frame_spec closureLaw (Frame service pending first allocated rows)
    (fun _ => ⟨.refl, rfl⟩) (by
      intro _ _ _ a b
      exact ⟨a.1.trans b.1, b.2.trans a.2⟩)
    (fun before target result after checked =>
      ⟨RuntimeRelay.closure_agenda_steps checks checked, closeRows before target result after checked⟩)
    (fun state source next limit healthy => by
      apply WP.spec_mono (readout.resume state source next limit healthy)
      rintro ⟨_, after⟩ ⟨sameFirst, sameRows, sameCounts, _, called⟩
      exact storage.unowned (task := .CloseReaders source next limit) rfl sameFirst sameRows sameCounts called)
    before source next limit ready

theorem Readout.dispatch_agenda (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    (checks : ClosureAgendaAt service.closure pending first allocated (rowWork service))
    (closeRows : ∀ state target result after, service.checked state target result after → rows after = rows state)
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (ready : valid before) (dispatched : service.dispatched before (.CloseReaders source next limit) result after) :
    Frame service pending first allocated rows before after := by
  obtain ⟨_, called⟩ := readout.dispatched before source next limit result after dispatched
  have native := readout.service_spec closureLaw checks closeRows before source next limit ready
  rw [called, WP.spec_ok] at native
  exact native

/-- A close-reader continuation can enqueue only another close notice.
The actual closure call supplies its separate no-publication frame. -/
theorem Readout.close_readers_no_publications
    (readout : Readout service pending first allocated rows storage closing invalid valid)
    (closureLaw : RuntimeCompletion.ClosureLaws closing service.closure valid)
    (checkedDelta : ∀ before target result after, service.checked before target result after →
      PublishDelta (pending before) (pending after) (fun _ _ => False))
    {before after : S} {source next limit : Usize} {result : core.result.Result Effect Error}
    (ready : valid before) (dispatched : service.dispatched before (.CloseReaders source next limit) result after) :
    PublishDelta (pending before) (pending after) (fun _ _ => False) := by
  obtain ⟨_, called⟩ := readout.dispatched before source next limit result after dispatched
  have native := readout.service_frame_spec closureLaw
    (fun before after => PublishDelta (pending before) (pending after) (fun _ _ => False))
    (fun _ => .stable rfl) (by
      intro _ _ _ a b
      exact a.trans b)
    checkedDelta (fun state source next limit healthy => by
      apply WP.spec_mono (readout.resume state source next limit healthy)
      rintro ⟨_, after⟩ ⟨_, _, _, _, admitted⟩
      exact storage.admit_publish_delta admitted (by nofun))
    before source next limit ready
  rw [called, WP.spec_ok] at native
  exact native

end CloseReaders

end RwLogVerified.RuntimeCloseReaders
