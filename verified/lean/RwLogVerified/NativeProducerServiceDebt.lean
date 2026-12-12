import RwLogVerified.NativeProducerDebt
import RwLogVerified.NativeRootSettlement

open Aeneas Aeneas.Std Result alloc.vec

namespace RwLogVerified.NativeProducerServiceDebt

open rwlog_engine
open _root_.rwlog_engine.rwlog_agenda
open NativeProducerDebt

noncomputable section

private theorem active_head {before after : NativeEngine} {effect : engine.StepEffect}
    {head : StartupTicket} {tail : List StartupTicket}
    (step : PumpStep before effect after) (queued : before.pending = head :: tail) :
    ActiveHead before head tail := by
  cases step with
  | rejected offered _ | serviced offered _ _ => exact ⟨offered.healthy, offered.rootOpen, queued⟩

private theorem retire_root_aligned {dispatched after : NativeEngine} {root remaining : Usize}
    {work : StartupWork} {owner : engine.Table} {controller : engine.CompletionSearch}
    (aligned : Aligned dispatched (some work))
    (occupied : dispatched.tables.val[root.val]? = some owner)
    (owns : _root_.rwlog_engine.rwlog_agenda.producer.Work.owner work = .ok (some root))
    (retired : owner.producer.outstanding.checked_sub 1#usize = some remaining)
    (atRoot : dispatched.root = some root) (active : dispatched.completion = some controller)
    (takesOver : controller.phase = .Drain ∨ ∃ source next limit, controller.phase = .Copy source next limit)
    (closing : engine.Engine.try_close nativeStorage
      { dispatched with
        tables := dispatched.tables.set root
          { owner with producer := { owner.producer with outstanding := remaining } } } root =
        .ok (.Ok (), after)) :
    Aligned after := by
  let retiredState : NativeEngine := { dispatched with
    tables := dispatched.tables.set root { owner with producer := { owner.producer with outstanding := remaining } } }
  let retiredTable := { owner with producer := { owner.producer with outstanding := remaining } }
  have retiredAligned : Aligned retiredState := retire_aligned aligned occupied owns retired
  have selected : retiredState.tables.val[root.val]? = some retiredTable := by
    have inside := (List.getElem?_eq_some_iff.mp occupied).1
    simp only [retiredState, Vec.set_val_eq, List.getElem?_set_self inside, retiredTable]
  rcases try_close_root_copy_drain (before := retiredState) atRoot selected active takesOver closing with
    same | ⟨_, sealed⟩
  · exact same.symm ▸ retiredAligned
  · exact seal_aligned retiredAligned sealed

/-- A healthy actual Publish step during Copy or Drain preserves the exact
local debt equation through offer, publication, retirement, and the real
closure check. A closing step may append only unowned reader notices. -/
theorem root_publish_aligned {before after : NativeEngine} {root : Usize} {effect : engine.StepEffect}
    {ticket : U64} {tail : List StartupTicket}
    {task : _root_.rwlog_engine.rwlog_agenda.publication.RowPublication rwlog_native_answers.Answer}
    {table : engine.Table} {controller : engine.CompletionSearch}
    (aligned : Aligned before)
    (step : PumpStep before effect after) (healthy : after.failure = none)
    (head : before.pending = ⟨ticket, .Publish root task⟩ :: tail)
    (atRoot : before.root = some root) (stored : before.tables.val[root.val]? = some table)
    (active : before.completion = some controller)
    (takesOver : controller.phase = .Drain ∨ ∃ source next limit, controller.phase = .Copy source next limit) :
    Aligned after := by
  have activeHead := active_head step head
  obtain ⟨first, dispatched, owner, remaining, actual, occupied, retired, closing⟩ :=
    step.owned_service (work := .Publish root task) healthy head rfl
  let offered : NativeEngine := { before with pending := tail, first_ticket := first }
  have offeredAligned : Aligned offered (some (.Publish root task)) := offer_aligned activeHead first aligned
  have publishes : engine.Engine.publish nativeStorage offered root task = .ok (.Ok effect, dispatched) := actual
  have dispatchAligned := publish_aligned offeredAligned stored publishes
  obtain ⟨middle, key, advanced, verdict⟩ := NativePublication.publish_returned publishes
  obtain ⟨entry, _, middleRoot, middleController, middleRead, _⟩ :=
    NativePublication.index_root_readout (query := ⟨offered⟩) (next := ⟨middle⟩) atRoot stored advanced
  have completionAt : dispatched.root = some root ∧ dispatched.completion = some controller := by
    cases key with
    | some cursor =>
      obtain ⟨path, phase⟩ := cursor
      obtain ⟨_, queued⟩ := verdict
      obtain ⟨_, _, _, _, _, _, _, _, _, kept, rootKept⟩ :=
        NativePublication.owned_push_queued (target := root) rfl queued
      exact ⟨rootKept.trans middleRoot, kept.trans (middleController.trans active)⟩
    | none =>
      obtain ⟨event, committed, _⟩ := verdict
      obtain ⟨_, rootKept, kept, _⟩ := NativePublication.engine_commit_publication_fields middleRead committed
      exact ⟨rootKept.trans middleRoot, kept.trans (middleController.trans active)⟩
  exact retire_root_aligned dispatchAligned occupied rfl retired completionAt.1 completionAt.2 takesOver closing

private theorem vec_get {T : Type} (items : Vec T) (slot : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) items.deref slot =
      .ok items.val[slot.val]? := by
  change Result.ok items.deref.val[slot.val]? = _
  simp [Vec.deref]

private theorem phase_epilogue {before after : NativeEngine} {root : Usize}
    {nextPhase : _root_.rwlog_engine.rwlog_agenda.completion.RootPhase}
    {running : Option StartupWork}
    (aligned : Aligned before running) (atRoot : before.root = some root)
    (called : engine.Engine.set_completion_phase nativeStorage before nextPhase = .ok (.Ok (), after)) :
    Aligned after running ∧ after.root = some root ∧
      ∃ controller, after.completion = some controller ∧ controller.phase = nextPhase := by
  obtain ⟨old, _, updated⟩ := set_completion_phase_returned called
  rw [updated]
  exact ⟨aligned, atRoot, _, rfl, rfl⟩

/-- The native copy cursor charges the captured row's publication and, when
another row remains, charges its own continuation. An exhausted cursor
changes only the completion phase. -/
theorem copy_dispatch_aligned {before after : NativeEngine} {root source next limit : Usize}
    {controller : engine.CompletionSearch} {running : Option StartupWork} {effect : engine.StepEffect}
    (aligned : Aligned before running)
    (active : before.completion = some controller)
    (copying : controller.phase = .Copy source next limit)
    (called : engine.Engine.copy_completion nativeStorage before root = .ok (.Ok effect, after)) :
    Aligned after running ∧ after.root = some root ∧
      ∃ controller, after.completion = some controller ∧
        (controller.phase = .Drain ∨ ∃ source next limit, controller.phase = .Copy source next limit) := by
  obtain ⟨observed, source', next', limit', rootTable, sourceTable, _, atRoot,
    observedAt, phaseAt, rootRead, sourceRead, _, _, _, accepts⟩ := copy_completion_selected called
  have sameController := Option.some.inj (observedAt.symm.trans active)
  subst observed
  obtain ⟨sameSource, sameNext, sameLimit⟩ := completion.RootPhase.Copy.inj (phaseAt.symm.trans copying)
  subst source' next' limit'
  have rootGuard : core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize)
      before.root (some root) = .ok false := by
    simp [atRoot, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  unfold engine.Engine.copy_completion at called
  rw [rootGuard, Std.bind_ok] at called
  simp [active, copying, core.option.Option.as_ref, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, vec_get, rootRead, sourceRead, accepts] at called
  obtain ⟨cursor, advanced, rest⟩ := returnedBind called
  unfold _root_.rwlog_engine.rwlog_agenda.consume_cursor at advanced
  by_cases outside : next ≥ limit
  · simp only [ite_eq_left outside] at advanced
    cases Result.ok_injective advanced
    obtain ⟨⟨reply, updated⟩, phaseCall, packed⟩ := returnedBind rest
    cases reply with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at packed
    | Ok accepted =>
      cases accepted
      simp at packed
      obtain ⟨_, rfl⟩ := packed
      obtain ⟨result, rootAt, controller, stored, phase⟩ := phase_epilogue aligned atRoot phaseCall
      exact ⟨result, rootAt, controller, stored, .inl phase⟩
  · simp only [ite_eq_right outside] at advanced
    obtain ⟨cursorNext, _, cursorEq⟩ := returnedBind advanced
    cases Result.ok_injective cursorEq
    obtain ⟨⟨status, published⟩, written, finish⟩ := returnedBind rest
    cases status with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at finish
    | Ok accepted =>
      cases accepted
      obtain ⟨_, row, _, _, submitted⟩ := publish_from_returned written
      have publishedAligned := start_publication_aligned aligned rootRead submitted
      obtain ⟨_, _, _, _, _, _, _, _, _, rootPub⟩ := NativePublication.start_publication_queued rootRead submitted
      simp at finish
      by_cases more : cursorNext.val < limit.val
      · simp only [ite_eq_left more] at finish
        obtain ⟨⟨reply, scheduled⟩, queued, final⟩ := returnedBind finish
        cases reply with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at final
        | Ok accepted =>
          cases accepted
          simp at final
          have scheduledAligned := owned_push_aligned publishedAligned (work := .CopyCompletion root) rfl queued
          obtain ⟨_, _, _, _, _, _, _, _, _, _, rootScheduled⟩ :=
            NativePublication.owned_push_queued (work := .CopyCompletion root) rfl queued
          obtain ⟨⟨reply, updated⟩, phaseCall, packed⟩ := returnedBind final
          cases reply with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at packed
          | Ok accepted =>
            cases accepted
            simp at packed
            obtain ⟨_, rfl⟩ := packed
            obtain ⟨result, rootAt, controller, stored, phase⟩ :=
              phase_epilogue scheduledAligned (rootScheduled.trans (rootPub.trans atRoot)) phaseCall
            exact ⟨result, rootAt, controller, stored, .inr ⟨source, cursorNext, limit, phase⟩⟩
      · simp only [ite_eq_right more] at finish
        obtain ⟨⟨reply, updated⟩, phaseCall, packed⟩ := returnedBind finish
        cases reply with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at packed
        | Ok accepted =>
          cases accepted
          simp at packed
          obtain ⟨_, rfl⟩ := packed
          obtain ⟨result, rootAt, controller, stored, phase⟩ :=
            phase_epilogue publishedAligned (rootPub.trans atRoot) phaseCall
          exact ⟨result, rootAt, controller, stored, .inl phase⟩

/-- A healthy actual CopyCompletion step transfers the offered credit,
charges its exact admissions, then retires through the actual closure call. -/
theorem root_copy_aligned {before after : NativeEngine} {root source next limit : Usize}
    {effect : engine.StepEffect} {ticket : U64} {tail : List StartupTicket}
    {controller : engine.CompletionSearch}
    (aligned : Aligned before)
    (step : PumpStep before effect after) (healthy : after.failure = none)
    (head : before.pending = ⟨ticket, .CopyCompletion root⟩ :: tail)
    (active : before.completion = some controller)
    (copying : controller.phase = .Copy source next limit) :
    Aligned after := by
  have activeHead := active_head step head
  obtain ⟨first, dispatched, owner, remaining, actual, occupied, retired, closing⟩ :=
    step.owned_service (work := .CopyCompletion root) healthy head rfl
  let offered : NativeEngine := { before with pending := tail, first_ticket := first }
  have offeredAligned : Aligned offered (some (.CopyCompletion root)) := offer_aligned activeHead first aligned
  have copied : engine.Engine.copy_completion nativeStorage offered root = .ok (.Ok effect, dispatched) := actual
  obtain ⟨dispatchAligned, atRoot, current, currentAt, takesOver⟩ :=
    copy_dispatch_aligned offeredAligned active copying copied
  exact retire_root_aligned dispatchAligned occupied rfl retired atRoot currentAt takesOver closing

private theorem unowned_service_dispatch {before after : NativeEngine}
    {work : StartupWork} {effect : engine.StepEffect}
    (unowned : _root_.rwlog_engine.rwlog_agenda.producer.Work.owner work = .ok none)
    (returned : engine.Engine.service nativeStorage before work = .ok (.Ok effect, after)) :
    engine.Engine.dispatch nativeStorage before work = .ok (.Ok effect, after) := by
  unfold engine.Engine.service at returned
  simp only [unowned, Std.bind_ok] at returned
  obtain ⟨⟨outcome, dispatched⟩, called, rest⟩ := returnedBind returned
  cases outcome with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
  | Ok actual =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    obtain ⟨rfl, rfl⟩ := rest
    exact called

/-- Native Wake service preserves every producer's debt after removing its
unowned head and posting only unowned reader or scanner successors. -/
theorem pump_wake_aligned {before after : NativeEngine} {source next limit : Usize}
    {ticket : U64} {tail : List StartupTicket} {effect : engine.StepEffect}
    (aligned : Aligned before) (step : PumpStep before effect after)
    (healthy : after.failure = none)
    (head : before.pending = ⟨ticket, .Wake source next limit⟩ :: tail) :
    Aligned after := by
  cases step with
  | rejected => simp at healthy
  | @serviced head' tail' first result finished offered checked called =>
    have ⟨sameHead, sameTail⟩ := List.cons.inj (offered.queue.symm.trans head)
    subst head' tail'
    cases result with
    | Err error => simp at healthy
    | Ok actual =>
      have offeredAligned := offer_aligned offered first aligned
      have dispatched := unowned_service_dispatch (work := .Wake source next limit) rfl called
      exact release_unowned (wake_aligned offeredAligned dispatched) rfl

end
end RwLogVerified.NativeProducerServiceDebt
