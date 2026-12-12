import RwlogEngine.Pump
import RwLogVerified.NativeCopy
import RwLogVerified.NativePublication
import RwLogVerified.NativePublicationIndex

open Aeneas Aeneas.Std Result alloc.vec

noncomputable section

namespace rwlog_engine

open _root_.rwlog_engine.rwlog_agenda.completion (RootPhase)

/-- During Copy/Drain the native closure check either leaves the engine alone
    or performs its actual idle root seal. It does not replace the row buffer. -/
theorem try_close_root_copy_drain {before after : NativeEngine} {root : Usize} {table : engine.Table}
    {controller : engine.CompletionSearch}
    (rootAt : before.root = some root)
    (stored : before.tables.val[root.val]? = some table)
    (active : before.completion = some controller)
    (owns : controller.phase = .Drain ∨ ∃ source next limit, controller.phase = .Copy source next limit)
    (called : engine.Engine.try_close nativeStorage before root = .ok (.Ok (), after)) :
    after = before ∨ controller.phase = .Drain ∧ SealAt before after root table := by
  have rootSelected : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
      before.root (some root) = .ok true := by
    simp [rootAt, core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  have storedSlice : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice engine.Table)
      before.tables.deref root = .ok (some table) := by
    change Result.ok before.tables.deref[root]? = _
    rw [Slice.getElem?_Usize_eq]
    simpa [Vec.deref] using stored
  have reads : engine.Engine.sealed nativeStorage before root = .ok (.Ok table.producer.closed) := by
    simp [engine.Engine.sealed, storedSlice, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch]
  have setSame : engine.Engine.set_completion_phase nativeStorage before controller.phase =
      .ok (.Ok (), before) := by
    have eta : ({ controller with phase := controller.phase } : engine.CompletionSearch) = controller := by
      cases controller
      rfl
    unfold engine.Engine.set_completion_phase
    simp only [active, core.option.Option.as_mut, Std.bind_ok]
    change Result.ok ((.Ok () : core.result.Result Unit engine.EngineError),
      { before with completion := some { controller with phase := controller.phase } }) = _
    rw [eta, ← active]
  have indexed : Vec.index (core.slice.index.SliceIndexUsizeSlice engine.Table)
      before.tables root = .ok table := by
    simp [Vec.index_usize, stored]
  unfold engine.Engine.try_close at called
  cases closed : table.producer.closed with
  | true =>
    simp [reads, closed, core.result.Result.Insts.CoreOpsTry.branch] at called
    exact .inl called.symm
  | false =>
    simp only [reads, closed, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
      Bool.false_eq_true, ite_false, rootSelected, ite_true] at called
    obtain ⟨⟨reply, observed⟩, checked, continued⟩ := returnedBind called
    cases reply with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at continued
    | Ok didTakeover =>
      have unchanged (owns : didTakeover = true) : observed = after := by
        simp [owns] at continued
        exact continued
      rcases owns with drain | ⟨source, next, limit, copying⟩
      · by_cases idle : table.producer.outstanding = 0#usize
        · obtain ⟨taken, sealed⟩ := observe_drain_seal active drain stored idle checked
          exact .inr ⟨drain, unchanged taken ▸ sealed⟩
        · have rejected : engine.Engine.observe_completion nativeStorage before root = .ok (.Ok true, before) := by
            have setDrain := drain ▸ setSame
            unfold engine.Engine.observe_completion
            simp [active, drain, indexed, idle, setDrain, core.result.Result.Insts.CoreOpsTry.branch,
              RootPhase.owns_publication]
          obtain ⟨taken, stateEq⟩ := Prod.mk.inj (Result.ok_injective (rejected.symm.trans checked))
          exact .inl ((stateEq.trans (unchanged (core.result.Result.Ok.inj taken).symm)).symm)
      · have retained : engine.Engine.observe_completion nativeStorage before root = .ok (.Ok true, before) := by
          have setCopy := copying ▸ setSame
          unfold engine.Engine.observe_completion
          simp [active, copying, setCopy, core.result.Result.Insts.CoreOpsTry.branch,
            RootPhase.owns_publication]
        obtain ⟨taken, stateEq⟩ := Prod.mk.inj (Result.ok_injective (retained.symm.trans checked))
        exact .inl ((stateEq.trans (unchanged (core.result.Result.Ok.inj taken).symm)).symm)

private theorem set_opt_some {A : Type} (values : List A) (index : Nat) (value : A) :
    values.set_opt index (some value) = values.set index value := by
  induction values generalizing index with
  | nil => rfl
  | cons first rest ih =>
    cases index with
    | zero => rfl
    | succ index =>
      simpa [List.set_opt, List.set] using congrArg (first :: ·) (ih index)

open _root_.rwlog_engine.rwlog_agenda.producer (Work)

/-- The native owned service's successful return records the dispatch, the
    exact debt retirement, and the real closure callback. -/
theorem engine.Engine.service_owned_returned {before after : NativeEngine} {work : StartupWork}
    {effect : engine.StepEffect} {target : Usize}
    (owner : Work.owner work = .ok (some target))
    (called : engine.Engine.service nativeStorage before work = .ok (.Ok effect, after)) :
    ∃ (dispatched : NativeEngine) (table : engine.Table) (remaining : Usize),
      engine.Engine.dispatch nativeStorage before work = .ok (.Ok effect, dispatched) ∧
      dispatched.tables.val[target.val]? = some table ∧
      table.producer.outstanding.checked_sub 1#usize = some remaining ∧
      engine.Engine.try_close nativeStorage
        { dispatched with
          tables := dispatched.tables.set target
            { table with producer := { table.producer with outstanding := remaining } } } target =
        .ok (.Ok (), after) := by
  unfold engine.Engine.service at called
  simp only [owner, Std.bind_ok] at called
  obtain ⟨⟨status, dispatched⟩, actual, continued⟩ := returnedBind called
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at continued
  | Ok event =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, Vec.deref_mut, lift] at continued
    obtain ⟨⟨entry, write⟩, selected, tail⟩ := returnedBind continued
    change Result.ok (dispatched.tables.val[target.val]?, dispatched.tables.slice.set_opt target) = _ at selected
    cases Result.ok_injective selected
    cases stored : dispatched.tables.val[target.val]? with
    | none => simp [stored] at tail
    | some table =>
      simp only [stored] at tail
      obtain ⟨⟨booked, remaining⟩, retired, rest⟩ := returnedBind tail
      unfold rwlog_agenda.producer.retire at retired
      simp only [lift, Std.bind_ok] at retired
      cases owed : table.producer.outstanding.checked_sub 1#usize with
      | none =>
        rw [owed] at retired
        cases Result.ok_injective retired
        simp [core.result.Result.map_err_err,
          engine.Engine.service.closure.Insts.CoreOpsFunctionFnOnceTupleProducerErrorEngineError,
          engine.Engine.service.closure.Insts.CoreOpsFunctionFnOnceTupleProducerErrorEngineError.call_once,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
      | some count =>
        rw [owed] at retired
        cases Result.ok_injective retired
        simp at rest
        obtain ⟨⟨closure, returned⟩, ran, packed⟩ := returnedBind rest
        cases closure with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at packed
        | Ok accepted =>
          cases accepted
          simp at packed
          obtain ⟨rfl, rfl⟩ := packed
          refine ⟨dispatched, table, remaining, actual, stored, owed, ?_⟩
          have written : ({ slice := dispatched.tables.slice.set_opt target (some
              { table with producer := { table.producer with outstanding := remaining } }) } : Vec engine.Table) =
            dispatched.tables.set target { table with producer := { table.producer with outstanding := remaining } } := by
            apply Vec.ext
            change (dispatched.tables.slice.set_opt target (some
              { table with producer := { table.producer with outstanding := remaining } })).val = _
            rw [Slice.set_opt_val_eq, Vec.set_val_eq, set_opt_some]
            rfl
          simpa only [written] using ran

private theorem root_rows_stored {state : NativeEngine} {root : Usize} {table : engine.Table}
    (atRoot : state.root = some root) (stored : state.tables.val[root.val]? = some table) :
    (⟨state⟩ : Query).rootRows = table.rows.val := by
  simp [Query.rootRows, atRoot, stored]

/-- The actual idle seal freezes the exact root buffer and its interpretation. -/
theorem SealAt.root_frame {before after : NativeEngine} {root : Usize} {table : engine.Table}
    (sealAt : SealAt before after root table) (atRoot : before.root = some root) :
    after.root = some root ∧ after.plan = before.plan ∧
      (⟨after⟩ : Query).rootRows = (⟨before⟩ : Query).rootRows := by
  obtain ⟨_, _, _, written⟩ := sealAt.write
  have bounded := (List.getElem?_eq_some_iff.mp sealAt.occupied).1
  rw [written]
  refine ⟨atRoot, rfl, ?_⟩
  rw [root_rows_stored atRoot sealAt.occupied]
  simp [Query.rootRows, atRoot, Vec.set_val_eq, List.getElem?_set_self bounded]

open _root_.rwlog_engine.rwlog_agenda

/-- A successful actual pump of an appended root publication keeps the exact
    extension through retirement and the Copy/Drain closure check. -/
theorem PumpStep.root_append {before after : NativeEngine} {root index : Usize} {ticket : U64}
    {queued : List StartupTicket} {task : publication.RowPublication rwlog_native_answers.Answer}
    {table : engine.Table} {controller : engine.CompletionSearch}
    (step : PumpStep before (.Published ⟨root, index⟩) after)
    (head : before.pending = ⟨ticket, .Publish root task⟩ :: queued)
    (atRoot : before.root = some root) (stored : before.tables.val[root.val]? = some table)
    (active : before.completion = some controller)
    (takesOver : controller.phase = .Drain ∨ ∃ source next limit, controller.phase = .Copy source next limit) :
    after.root = some root ∧ after.plan = before.plan ∧
      (⟨after⟩ : Query).rootRows = (⟨before⟩ : Query).rootRows ++ [task.row] := by
  generalize effectEq : engine.StepEffect.Published ⟨root, index⟩ = reportEffect at step
  cases step with
  | rejected => cases effectEq
  | @serviced live tail first result finished offered checked called =>
    have ⟨liveEq, tailEq⟩ := List.cons.inj (offered.queue.symm.trans head)
    subst live tail
    cases result with
    | Err error => cases effectEq
    | Ok effect =>
      simp at effectEq
      subst effect
      let popped : NativeEngine := { before with pending := queued, first_ticket := first }
      change engine.Engine.service nativeStorage popped (.Publish root task) =
        .ok (.Ok (.Published ⟨root, index⟩), finished) at called
      obtain ⟨dispatchState, current, remaining, ran, found, paid, finishing⟩ :=
        engine.Engine.service_owned_returned (target := root) rfl called
      have ⟨plan, rootHere, controllerKept, appended⟩ :=
        RwLogVerified.NativePublication.dispatch_root_append_frame (query := ⟨popped⟩) (next := ⟨dispatchState⟩)
          atRoot stored ran
      let retired : NativeEngine := { dispatchState with
        tables := dispatchState.tables.set root
          { current with producer := { current.producer with outstanding := remaining } } }
      let charged : engine.Table := { current with producer := { current.producer with outstanding := remaining } }
      have retiredAt : retired.tables.val[root.val]? = some charged := by
        have inside := (List.getElem?_eq_some_iff.mp found).1
        simp only [retired, Vec.set_val_eq, List.getElem?_set_self inside, charged]
      have control : retired.completion = some controller := controllerKept.trans active
      have retiredRows : (⟨retired⟩ : Query).rootRows = (⟨dispatchState⟩ : Query).rootRows := by
        rw [root_rows_stored (state := retired) rootHere retiredAt, root_rows_stored rootHere found]
      have frame := try_close_root_copy_drain (before := retired) rootHere retiredAt control takesOver finishing
      rcases frame with rfl | ⟨_, sealed⟩
      · exact ⟨rootHere, plan, retiredRows.trans appended⟩
      · have ⟨rootNow, planKept, rowsKept⟩ := sealed.root_frame rootHere
        exact ⟨rootNow, planKept.trans plan, rowsKept.trans (retiredRows.trans appended)⟩

/-- Native sealing can append a close notice after the full existing FIFO. -/
theorem SealAt.pending_prefix {before after : NativeEngine} {target : Usize} {table : engine.Table}
    (sealed : SealAt before after target table) : before.pending <+: after.pending := by
  obtain ⟨pending, cursor, call, written⟩ := sealed.write
  rw [written]
  change before.pending <+: pending
  unfold delivery.seal_active at call
  simp only [sealed.idle, bne_self_eq_false, Bool.false_eq_true, ite_false] at call
  cases previously : table.producer.closed with
  | true =>
    simp [previously] at call
    rw [← call.1]
  | false =>
    simp only [previously, Bool.false_eq_true, ite_false] at call
    split at call
    · obtain ⟨notice, _, rest⟩ := returnedBind call
      obtain ⟨⟨outcome, queued⟩, issued, packed⟩ := returnedBind rest
      cases outcome with
      | none =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at packed
      | some next =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at packed
        obtain ⟨rfl, _⟩ := packed
        obtain ⟨extended, _⟩ := RwLogVerified.NativePublication.schedule_appended issued
        rw [extended]
        exact List.prefix_append _ _
    · simp at call
      rw [← call.1]

/-- A healthy resulting state means the recorded owned FIFO head returned
    through the successful service path. -/
theorem PumpStep.owned_service {before after : NativeEngine} {effect : engine.StepEffect} {root : Usize}
    {ticket : U64} {work : StartupWork} {tail : List StartupTicket}
    (step : PumpStep before effect after) (healthy : after.failure = none)
    (head : before.pending = ⟨ticket, work⟩ :: tail) (owns : Work.owner work = .ok (some root)) :
    ∃ (first : U64) (dispatched : NativeEngine) (table : engine.Table) (remaining : Usize),
      engine.Engine.dispatch nativeStorage { before with pending := tail, first_ticket := first } work =
        .ok (.Ok effect, dispatched) ∧
      dispatched.tables.val[root.val]? = some table ∧
      table.producer.outstanding.checked_sub 1#usize = some remaining ∧
      engine.Engine.try_close nativeStorage
        { dispatched with
          tables := dispatched.tables.set root
            { table with producer := { table.producer with outstanding := remaining } } } root =
        .ok (.Ok (), after) := by
  cases step with
  | rejected => simp at healthy
  | @serviced offered residual first result state headAt checked called =>
    have ⟨offeredEq, tailEq⟩ := List.cons.inj (headAt.queue.symm.trans head)
    subst offered residual
    cases result with
    | Err error => simp at healthy
    | Ok returned =>
      obtain ⟨dispatched, table, remaining, ran, selected, retired, closed⟩ :=
        engine.Engine.service_owned_returned owns called
      exact ⟨first, dispatched, table, remaining, ran, selected, retired, closed⟩

/-- Root-row and agenda frames across the actual owned service epilogue in
    copy takeover, including a seal which appends a close notice. -/
private theorem root_service_frame {dispatched after : NativeEngine} {root : Usize} {table : engine.Table}
    {remaining : Usize} {controller : engine.CompletionSearch}
    (atRoot : dispatched.root = some root) (present : dispatched.tables.val[root.val]? = some table)
    (active : dispatched.completion = some controller)
    (phase : controller.phase = .Drain ∨ ∃ source next limit, controller.phase = .Copy source next limit)
    (finishing : engine.Engine.try_close nativeStorage
      { dispatched with
        tables := dispatched.tables.set root
          { table with producer := { table.producer with outstanding := remaining } } } root = .ok (.Ok (), after)) :
    after.root = some root ∧ after.plan = dispatched.plan ∧
      (⟨after⟩ : Query).rootRows = (⟨dispatched⟩ : Query).rootRows ∧ dispatched.pending <+: after.pending := by
  let retired : NativeEngine := { dispatched with
    tables := dispatched.tables.set root
      { table with producer := { table.producer with outstanding := remaining } } }
  let charged : engine.Table := { table with producer := { table.producer with outstanding := remaining } }
  have retiredAt : retired.tables.val[root.val]? = some charged := by
    have inside := (List.getElem?_eq_some_iff.mp present).1
    simp only [retired, Vec.set_val_eq, List.getElem?_set_self inside, charged]
  have retiredRows : (⟨retired⟩ : Query).rootRows = (⟨dispatched⟩ : Query).rootRows := by
    rw [root_rows_stored (state := retired) atRoot retiredAt, root_rows_stored atRoot present]
  have closed := try_close_root_copy_drain (before := retired) atRoot retiredAt active phase finishing
  rcases closed with rfl | ⟨_, sealed⟩
  · exact ⟨atRoot, rfl, retiredRows, List.prefix_rfl⟩
  · obtain ⟨rootNow, planKept, rowsKept⟩ := sealed.root_frame atRoot
    exact ⟨rootNow, planKept, rowsKept.trans retiredRows, sealed.pending_prefix⟩

/-- The actual pump of an in-range copy leaves the captured physical row's
    first publication on the returned FIFO, including the closing epilogue. -/
theorem PumpStep.copy_publication_queued {before after : NativeEngine} {effect : engine.StepEffect}
    {root source next limit : Usize} {ticket : U64} {tail : List StartupTicket}
    {controller : engine.CompletionSearch} (step : PumpStep before effect after)
    (healthy : after.failure = none) (head : before.pending = ⟨ticket, .CopyCompletion root⟩ :: tail)
    (active : before.completion = some controller) (phase : controller.phase = .Copy source next limit)
    (inside : next < limit) :
    ∃ sourceTable row,
      before.tables.val[source.val]? = some sourceTable ∧ sourceTable.rows.val[next.val]? = some row ∧
      (⟨before.next_ticket, .Publish root ⟨before.next_ticket, row, 0#usize, .Width⟩⟩ : StartupTicket) ∈
        after.pending := by
  obtain ⟨first, dispatched, owner, remaining, actual, occupied, _, closing⟩ :=
    step.owned_service (work := .CopyCompletion root) healthy head rfl
  let offered : NativeEngine := { before with pending := tail, first_ticket := first }
  have copied : engine.Engine.copy_completion nativeStorage offered root = .ok (.Ok effect, dispatched) := actual
  obtain ⟨_, sourceTable, row, _, _, sourceRead, selected, _, _, enqueued, rootAt, control, storedControl, takeover⟩ :=
    copy_completion_publishes (state := offered) active phase inside copied
  have frame := root_service_frame rootAt occupied storedControl takeover closing
  exact ⟨sourceTable, row, sourceRead, selected, frame.2.2.2.subset enqueued⟩

open RwLogVerified.NativePublicationIndex (keyOf)

/-- The actual serviced publication either keeps its immutable job in the
    FIFO or makes its structural key observable in the retained root buffer. -/
theorem PumpStep.root_publication_progress {before after : NativeEngine} {root : Usize} {effect : engine.StepEffect}
    {ticket : U64} {tail : List StartupTicket} {task : publication.RowPublication rwlog_native_answers.Answer}
    {table : engine.Table} {controller : engine.CompletionSearch}
    (step : PumpStep before effect after) (healthy : after.failure = none)
    (head : before.pending = ⟨ticket, .Publish root task⟩ :: tail)
    (atRoot : before.root = some root) (stored : before.tables.val[root.val]? = some table)
    (active : before.completion = some controller)
    (takesOver : controller.phase = .Drain ∨ ∃ source next limit, controller.phase = .Copy source next limit)
    (indexed : RwLogVerified.NativePublicationIndex.Indexed table.index table.rows.val)
    {visited : List _root_.rwlog_agenda.publication.KeyCell}
    (cursor : RwLogVerified.NativePublicationIndex.CursorAt table.index task.path task.phase task.row visited) :
    (∃ next path phase, (⟨next, .Publish root { task with path, phase }⟩ : StartupTicket) ∈ after.pending) ∨
    ∃ row ∈ (⟨after⟩ : Query).rootRows, keyOf row = keyOf task.row := by
  obtain ⟨first, dispatched, owner, remaining, actual, occupied, _, closing⟩ := step.owned_service healthy head rfl
  let offered : NativeEngine := { before with pending := tail, first_ticket := first }
  have publishes : engine.Engine.publish nativeStorage offered root task = .ok (.Ok effect, dispatched) := actual
  obtain ⟨middle, key, advanced, verdict⟩ := RwLogVerified.NativePublication.publish_returned publishes
  obtain ⟨entry, _, selectedRoot, control, selected, _⟩ :=
    RwLogVerified.NativePublication.index_root_readout (query := ⟨offered⟩) (next := ⟨middle⟩)
      atRoot stored advanced
  change middle.root = some root at selectedRoot
  change middle.completion = before.completion at control
  cases key with
  | some cursor =>
    obtain ⟨path, phase⟩ := cursor
    obtain ⟨_, pushed⟩ := verdict
    obtain ⟨_, _, _, _, _, _, pending, _, _, controllerKept, rootKept⟩ :=
      RwLogVerified.NativePublication.owned_push_queued (target := root) rfl pushed
    have frame := root_service_frame (rootKept.trans selectedRoot) occupied
      (controllerKept.trans (control.trans active)) takesOver closing
    obtain ⟨suffix, queueFrame⟩ := frame.2.2.2
    exact .inl ⟨middle.next_ticket, path, phase, by simp [← queueFrame, pending]⟩
  | none =>
    obtain ⟨event, committed, didCommit⟩ := verdict
    obtain ⟨_, rootKept, controllerKept, rows, trie, tables, effectAt⟩ :=
      RwLogVerified.NativePublication.engine_commit_publication_fields selected committed
    have frame := root_service_frame (rootKept.trans selectedRoot) occupied
      (controllerKept.trans (control.trans active)) takesOver closing
    cases event with
    | Appended index readers =>
      have inside := (List.getElem?_eq_some_iff.mp selected).1
      have member : task.row ∈ (⟨dispatched⟩ : Query).rootRows := by
        unfold Query.rootRows
        simp [rootKept, selectedRoot, tables, List.getElem?_set_self inside, effectAt.1]
      exact .inr ⟨task.row, frame.2.2.1.symm ▸ member, rfl⟩
    | Duplicate =>
      have exactAdvance := RwLogVerified.NativePublicationIndex.engine_advance_exact
        (state := offered) (target := root) stored indexed cursor advanced
      dsimp only at exactAdvance
      obtain ⟨_, updated, _, indexRead, indexExact, _, walk⟩ := exactAdvance
      have sameEntry := Option.some.inj (indexRead.symm.trans selected)
      subst entry
      obtain ⟨_, _, prior, kept, _, keyEq, retainedTable, retainedRow⟩ :=
        RwLogVerified.NativePublicationIndex.engine_duplicate_retained indexRead indexExact walk committed
      have member : prior ∈ (⟨dispatched⟩ : Query).rootRows := by
        rw [root_rows_stored (rootKept.trans selectedRoot) retainedTable]
        exact List.mem_of_getElem? retainedRow
      exact .inr ⟨prior, frame.2.2.1.symm ▸ member, keyEq⟩

private theorem pump_has_head {before after : NativeEngine} {effect : engine.StepEffect}
    (step : PumpStep before effect after) : ∃ head tail, before.pending = head :: tail := by
  cases step with
  | rejected offered _ | serviced offered _ _ => exact ⟨_, _, offered.queue⟩

private theorem pump_before_healthy {before after : NativeEngine} {effect : engine.StepEffect}
    (step : PumpStep before effect after) : before.failure = none := by
  cases step with
  | rejected offered _ | serviced offered _ _ => exact offered.healthy

private theorem PumpTrace.snoc {count : Nat} {first before after : NativeEngine} {effect : engine.StepEffect}
    (trace : PumpTrace count first before) (last : PumpStep before effect after) :
    PumpTrace (count + 1) first after := by
  induction trace with
  | zero => exact .cons last (.zero after)
  | cons earlier _ ih => exact .cons earlier (ih last)

/-- Actual finite publication service tracks an immutable row/key from its
    FIFO admission to the root at seal. Only physical tail/row retention and
    the live trie invariant are needed from unrelated credits. -/
theorem PumpTrace.root_publication_at_seal
    {count : Nat} {start final sealBefore : NativeEngine} {root : Usize} {sealingTable : engine.Table}
    {ticket : U64} {task : publication.RowPublication rwlog_native_answers.Answer}
    (trace : PumpTrace count start final)
    (queued : (⟨ticket, .Publish root task⟩ : StartupTicket) ∈ start.pending)
    (sealed : SealAt sealBefore final root sealingTable)
    (healthy : final.failure = none)
    (accounted : sealingTable.producer.outstanding.val =
      final.pending.countP (fun job => @decide (Work.owner job.work = .ok (some root)) (Classical.propDecidable _)))
    (frames : ∀ {elapsed remaining : Nat} {before after : NativeEngine} {effect : engine.StepEffect},
      PumpTrace elapsed start before → PumpStep before effect after → PumpTrace remaining after final →
      (⟨before⟩ : Query).rootRows <+: (⟨after⟩ : Query).rootRows ∧
      ∀ head tail, before.pending = head :: tail → tail <+: after.pending)
    (rootPublication : ∀ {elapsed remaining : Nat} {before after : NativeEngine} {effect : engine.StepEffect},
      PumpTrace elapsed start before → PumpStep before effect after → PumpTrace remaining after final →
      ∀ ticket cursor tail, before.pending = ⟨ticket, .Publish root cursor⟩ :: tail →
      ∃ (table : engine.Table) (controller : engine.CompletionSearch),
        before.root = some root ∧ before.tables.val[root.val]? = some table ∧
        before.completion = some controller ∧
        (controller.phase = .Drain ∨ ∃ source next limit, controller.phase = .Copy source next limit) ∧
        RwLogVerified.NativePublicationIndex.Indexed table.index table.rows.val ∧
        ∃ visited, RwLogVerified.NativePublicationIndex.CursorAt table.index cursor.path cursor.phase cursor.row visited) :
    (∃ row ∈ (⟨final⟩ : Query).rootRows, keyOf row = keyOf task.row) ∧
    ∀ (M : RwLog.Interp) (names : Nat → RwLog.Sym) (captured : Query),
      captured.engine.plan.arena.nodes.val <+: final.plan.arena.nodes.val →
      RwLogVerified.RuntimeRowArena.Captured
        (RwLogVerified.NativeObservation.termSlice captured.engine.plan.arena) names
        (RwLogVerified.NativeObservation.rowFields task.row) →
      RwLogVerified.NativeObservation.answerDenotation M names captured task.row ⊆
        RwLogVerified.NativeObservation.rootDenotation M names ⟨final⟩ := by
  classical
  have emptyRoot : ∀ t cursor, (⟨t, .Publish root cursor⟩ : StartupTicket) ∉ final.pending := by
    intro t cursor pending
    have zero : (final.pending.countP (fun job =>
        decide (Work.owner job.work = .ok (some root)))) = 0 := by
      rw [← accounted, sealed.idle]
      rfl
    have absent := List.countP_eq_zero.mp zero _ pending
    exact absent (by simp [Work.owner])
  let Tracked := fun state : NativeEngine =>
    (∃ ticket path phase, (⟨ticket, .Publish root { task with path, phase }⟩ : StartupTicket) ∈ state.pending) ∨
    ∃ row ∈ (⟨state⟩ : Query).rootRows, keyOf row = keyOf task.row
  have follow {remaining : Nat} {current : NativeEngine} (rest : PumpTrace remaining current final) :
      ∀ {elapsed : Nat}, PumpTrace elapsed start current → Tracked current → Tracked final := by
    induction remaining generalizing current with
    | zero =>
      cases rest
      exact fun _ observed => observed
    | succ remaining ih =>
      cases rest with
      | @cons before after final effect remaining step later =>
        intro elapsed seen observed
        obtain ⟨rows, pending⟩ := frames seen step later
        have advanced : Tracked after := by
          rcases observed with ⟨t, path, phase, waiting⟩ | ⟨row, member, key⟩
          · obtain ⟨head, tail, pendingAt⟩ := pump_has_head step
            rw [pendingAt, List.mem_cons] at waiting
            rcases waiting with same | still
            · subst head
              have stayedHealthy : after.failure = none := by
                cases later with
                | zero => exact healthy
                | cons next _ => exact pump_before_healthy next
              obtain ⟨table, controller, atRoot, stored, active, owned, indexed, visited, cursorAt⟩ :=
                rootPublication seen step later t { task with path, phase } tail pendingAt
              have progress := step.root_publication_progress stayedHealthy pendingAt atRoot stored active owned indexed cursorAt
              exact progress
            · exact .inl ⟨t, path, phase, (pending head tail pendingAt).subset still⟩
          · exact .inr ⟨row, rows.subset member, key⟩
        exact ih later (seen.snoc step) advanced
  have retainedKey : ∃ row ∈ (⟨final⟩ : Query).rootRows, keyOf row = keyOf task.row := by
    rcases follow trace (.zero start) (.inl ⟨ticket, task.path, task.phase, queued⟩) with
      ⟨t, path, phase, left⟩ | retained
    · exact (emptyRoot t { task with path, phase } left).elim
    · exact retained
  refine ⟨retainedKey, ?_⟩
  intro M names captured arena sound σ observed
  obtain ⟨row, actual, sameKey⟩ := retainedKey
  have stable := RwLogVerified.NativeObservation.answerDenotation_stable
    (query := captured) (next := ⟨final⟩) (M := M) arena sound
  have covers := RwLogVerified.NativePublication.key_denotation M names ⟨final⟩ sameKey σ
  exact ⟨row, actual, covers.mpr (by rwa [stable] at observed)⟩

end rwlog_engine
