import RwLogVerified.NativeDirectory
import RwLogVerified.NativePublication
import RwLogVerified.NativeGroundKey
import RwLogVerified.GraphCompletionLayers
import RwLogVerified.NativePlanBridge
import RwLogVerified.NativeCompletion

open Aeneas Aeneas.Std Result
open RwLogVerified

noncomputable section

namespace rwlog_engine

open _root_.rwlog_engine.rwlog_agenda.completion (RootPhase)

private theorem vec_get {T : Type} (items : alloc.vec.Vec T) (slot : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T)
      (alloc.vec.Vec.deref items) slot = .ok items.val[slot.val]? := by
  change Result.ok (alloc.vec.Vec.deref items).val[slot.val]? = _
  simp [alloc.vec.Vec.deref]

private theorem vec_index {T : Type} {items : alloc.vec.Vec T} {slot : Usize} {value : T}
    (stored : items.val[slot.val]? = some value) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) items slot = .ok value := by
  simp [alloc.vec.Vec.index_usize, stored]

private theorem index_read {T : Type} {items : alloc.vec.Vec T} {slot : Usize} {value : T}
    (called : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) items slot = .ok value) :
    items.val[slot.val]? = some value := by
  rw [alloc.vec.Vec.index_slice_index] at called
  unfold alloc.vec.Vec.index_usize at called
  cases peek : items.val[slot.val]? <;> simp_all

private theorem root_mismatch (state : NativeEngine) (root : Usize) :
    core.cmp.PartialEq.ne.trait_default
      (core.option.Option.Insts.CoreCmpPartialEqOption core.cmp.PartialEqUsize)
      state.root (some root) = .ok (decide (state.root ≠ some root)) := by
  unfold core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
  have exactEq : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
      state.root (some root) = .ok (decide (state.root = some root)) := by
    cases state.root <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]
  change (do ok (!(← core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
    state.root (some root)))) = _
  rw [exactEq]
  by_cases same : state.root = some root <;> simp [same]

/-- The copy gate selects the exact recorded split and checks native key equality. -/
theorem accepts_copy_returned {layers : rwlog_native_graph.open_calls.CompletionLayers}
    {root source : NativeDemand}
    (called : rwlog_graph.open_calls.CompletionLayers.accepts_copy layers root source = .ok true) :
    ∃ split, layers.previous.val[root.instruction.val]? = some split ∧
      split.without_calls = source.instruction ∧ source.key = root.key := by
  unfold rwlog_graph.open_calls.CompletionLayers.accepts_copy at called
  obtain ⟨result, selected, accepted⟩ := returnedBind called
  cases result with
  | none => simp at accepted
  | some retained =>
    by_cases same : retained = source.instruction
    · simp [same, NativeDirectory.key_eq] at accepted
      unfold rwlog_graph.open_calls.CompletionLayers.retained_instruction at selected
      dsimp only at selected
      split at selected
      · obtain ⟨split, read, packed⟩ := returnedBind selected
        have selectedAt := index_read read
        simp only [Result.ok.injEq, Option.some.injEq] at packed
        exact ⟨split, selectedAt, packed.trans same, accepted⟩
      · simp at selected
    · simp [same] at accepted

/-- A successful native copy can only read from the occupied table selected by the completed layer. -/
theorem copy_completion_selected {state nextState : NativeEngine} {root : Usize}
    {effect : engine.StepEffect}
    (called : engine.Engine.copy_completion nativeStorage state root = .ok (.Ok effect, nextState)) :
    ∃ search source next limit rootTable sourceTable split,
      state.root = some root ∧ state.completion = some search ∧
      search.phase = .Copy source next limit ∧
      state.tables.val[root.val]? = some rootTable ∧
      state.tables.val[source.val]? = some sourceTable ∧
      search.layers.previous.val[rootTable.demand.instruction.val]? = some split ∧
      split.without_calls = sourceTable.demand.instruction ∧ sourceTable.demand.key = rootTable.demand.key ∧
      rwlog_graph.open_calls.CompletionLayers.accepts_copy search.layers rootTable.demand sourceTable.demand =
        .ok true := by
  unfold engine.Engine.copy_completion at called
  rw [root_mismatch, Std.bind_ok] at called
  have sameRoot : state.root = some root := by
    by_contra distinct
    simp [distinct] at called
  have matchRoot : decide (state.root ≠ some root) = false := by simp [sameRoot]
  rw [matchRoot] at called
  simp only [Bool.false_eq_true, ite_false] at called
  cases completion : state.completion with
  | none =>
    simp [core.option.Option.as_ref, core.option.Option.ok_or, completion,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at called
  | some search =>
    simp only [core.option.Option.as_ref, completion, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at called
    cases phase : search.phase with
    | Build | Test _ _ | Read _ | Drain => simp [phase] at called
    | Copy source next limit =>
      simp only [phase] at called
      rw [vec_get, Std.bind_ok] at called
      cases rootRead : state.tables.val[root.val]? with
      | none =>
        simp [rootRead,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at called
      | some rootTable =>
        simp only [rootRead, Std.bind_ok] at called
        rw [vec_get, Std.bind_ok] at called
        cases sourceRead : state.tables.val[source.val]? with
        | none =>
          simp [sourceRead,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at called
        | some sourceTable =>
          simp only [sourceRead, Std.bind_ok] at called
          obtain ⟨accepted, checked, copy⟩ := returnedBind called
          cases accepted with
          | false => simp at copy
          | true =>
            obtain ⟨split, selected, retained, key⟩ := accepts_copy_returned checked
            exact ⟨search, source, next, limit, rootTable, sourceTable, split, sameRoot, rfl,
              phase, rfl, sourceRead, selected, retained, key, checked⟩



/-- The completion observer reads the actual source's closed bit and retained
    buffer length. A successful zero count therefore certifies an empty buffer. -/
theorem source_progress_returned {state : NativeEngine} {source : Usize} {closed : Bool} {count : Usize}
    (called : engine.Engine.source_progress nativeStorage state source = .ok (.Ok (closed, count))) :
    ∃ table, state.tables.val[source.val]? = some table ∧ table.producer.closed = closed ∧
      table.rows.val.length = count.val := by
  unfold engine.Engine.source_progress at called
  obtain ⟨observed, read, packed⟩ := returnedBind called
  cases observed with
  | Err error =>
    unfold core.result.Result.map_err at packed
    obtain ⟨_, _, rejected⟩ := returnedBind packed
    simp at rejected
  | Ok verdict =>
    have same := core.result.Result.Ok.inj (Result.ok_injective packed)
    subst verdict
    unfold rwlog_agenda.registry.source_progress at read
    dsimp only at read
    split at read
    · simp at read
    · obtain ⟨table, occupied, verdict⟩ := returnedBind read
      have occupiedAt : state.tables.val[source.val]? = some table := by
        unfold Slice.index_usize at occupied
        cases found : state.tables.val[source.val]? <;>
          simp_all [alloc.vec.Vec.deref]
      simp only [engine.Table.Insts.Rwlog_agendaRegistryTableReaders.closed,
        engine.Table.Insts.Rwlog_agendaRegistryTableReaders.retained, Std.bind_ok] at verdict
      have exact := core.result.Result.Ok.inj (Result.ok_injective verdict)
      exact ⟨table, occupiedAt, congrArg Prod.fst exact,
        (alloc.vec.Vec.len_val _).symm.trans (congrArg (fun x : Bool × Usize => x.2.val) exact)⟩

private theorem slice_deref_index_returned {A : Type} {items : alloc.vec.Vec A}
    {index : Usize} {value : A}
    (called : Slice.index_usize items.deref index = .ok value) :
    items.val[index.val]? = some value := by
  unfold Slice.index_usize at called
  cases read : items.val[index.val]? <;> simp_all [alloc.vec.Vec.deref]

/-- A copied row is read from the source table at the actual retained offset
    and given to the live publication admission without changing its payload. -/
theorem publish_from_returned {state after : NativeEngine} {root source index : Usize}
    (called : engine.Engine.publish_from nativeStorage state root source index = .ok (.Ok (), after)) :
    ∃ table row, state.tables.val[source.val]? = some table ∧ table.rows.val[index.val]? = some row ∧
      engine.Engine.start_publication nativeStorage state root row = .ok (.Ok (), after) := by
  unfold engine.Engine.publish_from at called
  obtain ⟨found, read, publish⟩ := returnedBind called
  cases found with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at publish
  | some row =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      alloc.sync.Arc.Insts.CoreCloneClone.clone] at publish
    unfold engine.Engine.answer rwlog_agenda.registry.retained_row at read
    dsimp only at read
    split at read
    · simp at read
    · obtain ⟨table, occupied, rest⟩ := returnedBind read
      have tableRead := slice_deref_index_returned occupied
      simp [engine.Table.Insts.Rwlog_agendaRegistryTableRowsArcAnswer.rows] at rest
      split at rest
      · simp at rest
      · obtain ⟨held, selected, packaged⟩ := returnedBind rest
        cases Result.ok_injective packaged
        exact ⟨table, _, tableRead, slice_deref_index_returned selected, publish⟩

/-- Successful phase writes update exactly the existing controller's phase. -/
theorem set_completion_phase_returned {before after : NativeEngine} {phase : RootPhase}
    (called : engine.Engine.set_completion_phase nativeStorage before phase = .ok (.Ok (), after)) :
    ∃ controller, before.completion = some controller ∧
      after = { before with completion := some { controller with phase } } := by
  unfold engine.Engine.set_completion_phase at called
  cases active : before.completion with
  | none => simp [active, core.option.Option.as_mut] at called
  | some controller =>
    simp [active, core.option.Option.as_mut] at called
    exact ⟨controller, rfl, called.symm⟩

/-- A successful in-range copy credit reads the cursor's actual retained row
    and submits that row to the native root publication path. -/
theorem copy_completion_publishes {state after : NativeEngine} {root source next limit : Usize}
    {controller : engine.CompletionSearch} {effect : engine.StepEffect}
    (active : state.completion = some controller)
    (phase : controller.phase = .Copy source next limit) (within : next < limit)
    (called : engine.Engine.copy_completion nativeStorage state root = .ok (.Ok effect, after)) :
    ∃ rootTable sourceTable row published,
      state.tables.val[root.val]? = some rootTable ∧ state.tables.val[source.val]? = some sourceTable ∧
      sourceTable.rows.val[next.val]? = some row ∧
      engine.Engine.start_publication nativeStorage state root row = .ok (.Ok (), published) ∧
      published.pending <+: after.pending ∧
      (⟨state.next_ticket, .Publish root ⟨state.next_ticket, row, 0#usize, .Width⟩⟩ : StartupTicket) ∈
        after.pending ∧ after.root = some root ∧
      ∃ updated, after.completion = some updated ∧
        (updated.phase = .Drain ∨ ∃ source next limit, updated.phase = .Copy source next limit) := by
  obtain ⟨observed, source', copied, limit', rootTable, sourceTable, _, sameRoot,
    sameSearch, copiedPhase, rootRead, sourceRead, _, _, _, accepted⟩ := copy_completion_selected called
  have equal := Option.some.inj (sameSearch.symm.trans active)
  subst observed
  obtain ⟨sameSource, sameCopy, sameLimit⟩ := RootPhase.Copy.inj (copiedPhase.symm.trans phase)
  subst source' copied limit'
  unfold engine.Engine.copy_completion at called
  rw [root_mismatch, Std.bind_ok] at called
  simp [sameRoot, active, phase, core.option.Option.as_ref, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch, vec_get, rootRead, sourceRead, accepted] at called
  obtain ⟨cursor, advanced, rest⟩ := returnedBind called
  have less : ¬ next >= limit := by scalar_tac
  unfold rwlog_agenda.consume_cursor at advanced
  simp only [ite_eq_right less] at advanced
  obtain ⟨advance, _, cursorEq⟩ := returnedBind advanced
  cases Result.ok_injective cursorEq
  obtain ⟨⟨status, published⟩, written, finish⟩ := returnedBind rest
  cases status with
  | Err failed =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at finish
  | Ok good =>
    cases good
    obtain ⟨table, row, stored, indexRead, submitted⟩ := publish_from_returned written
    have sameTable := Option.some.inj (stored.symm.trans sourceRead)
    subst table
    refine ⟨rootTable, sourceTable, row, published, rootRead, sourceRead, indexRead, submitted, ?_⟩
    obtain ⟨_, _, _, _, queued, _, _, _, _, rootPub⟩ := NativePublication.start_publication_queued rootRead submitted
    suffices effectAt : published.pending <+: after.pending ∧ after.root = some root ∧
        ∃ updated, after.completion = some updated ∧
          (updated.phase = .Drain ∨ ∃ source next limit, updated.phase = .Copy source next limit) by
      refine ⟨effectAt.1, ?_, effectAt.2⟩
      obtain ⟨tail, frame⟩ := effectAt.1
      simp [← frame, queued]
    simp at finish
    by_cases more : advance.val < limit.val
    · simp only [ite_eq_left more] at finish
      obtain ⟨⟨reply, scheduled⟩, enqueued, tail⟩ := returnedBind finish
      cases reply with
      | Err failed =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at tail
      | Ok good =>
        cases good
        simp at tail
        have pushed := NativePublication.owned_push_queued (work := .CopyCompletion root) rfl enqueued
        obtain ⟨_, _, _, _, _, _, agenda, _, _, _, rootScheduled⟩ := pushed
        obtain ⟨⟨reply, updated⟩, phaseCall, packed⟩ := returnedBind tail
        cases reply with
        | Err failed =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at packed
        | Ok good =>
          cases good
          simp at packed
          obtain ⟨_, rfl⟩ := packed
          obtain ⟨_, _, final⟩ := set_completion_phase_returned phaseCall
          rw [final]
          refine ⟨?_, rootScheduled.trans (rootPub.trans sameRoot), ⟨_, rfl, .inr ⟨source, advance, limit, rfl⟩⟩⟩
          change published.pending <+: scheduled.pending
          rw [agenda]
          exact List.prefix_append _ _
    · simp only [ite_eq_right more] at finish
      obtain ⟨⟨reply, updated⟩, phaseCall, packed⟩ := returnedBind finish
      cases reply with
      | Err failed =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at packed
      | Ok good =>
        cases good
        simp at packed
        obtain ⟨_, rfl⟩ := packed
        obtain ⟨_, _, final⟩ := set_completion_phase_returned phaseCall
        rw [final]
        exact ⟨List.prefix_rfl, rootPub.trans sameRoot, ⟨_, rfl, .inl rfl⟩⟩

/-- At native Drain, the idle observer seals the physical table and its phase
    write leaves the seal's resulting state unchanged. -/
theorem observe_drain_seal {before after : NativeEngine} {root : Usize} {table : engine.Table}
    {controller : engine.CompletionSearch}
    (active : before.completion = some controller) (drain : controller.phase = .Drain)
    (stored : before.tables.val[root.val]? = some table)
    (idle : table.producer.outstanding = 0#usize) {owns : Bool}
    (observed : engine.Engine.observe_completion nativeStorage before root = .ok (.Ok owns, after)) :
    owns = true ∧ SealAt before after root table := by
  unfold engine.Engine.observe_completion at observed
  simp only [active, drain, vec_index stored, Std.bind_ok, idle, ite_true] at observed
  obtain ⟨⟨reply, sealedState⟩, sealing, finish⟩ := returnedBind observed
  cases reply with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at finish
  | Ok accepted =>
    cases accepted
    obtain ⟨sealedTable, sealed⟩ := seal_table_returned sealing
    have sameTable := Option.some.inj (sealed.occupied.symm.trans stored)
    subst sealedTable
    have still : sealedState.completion = some controller := by
      obtain ⟨_, _, _, eq⟩ := sealed.write
      rw [eq]
      exact active
    have phaseWrite : engine.Engine.set_completion_phase nativeStorage sealedState .Drain =
        .ok (.Ok (), sealedState) := by
      unfold engine.Engine.set_completion_phase
      simp only [still, core.option.Option.as_mut, Std.bind_ok]
      have unchanged : ({ controller with phase := .Drain } : engine.CompletionSearch) = controller := by
        cases controller
        simp_all
      change Result.ok ((.Ok () : core.result.Result Unit engine.EngineError),
        { sealedState with completion := some { controller with phase := .Drain } }) = _
      rw [unchanged, ← still]
    simp [core.result.Result.Insts.CoreOpsTry.branch, phaseWrite,
      rwlog_agenda.completion.RootPhase.owns_publication] at finish
    exact ⟨finish.1, finish.2.symm ▸ sealed⟩

private theorem finishes_phase {before after : NativeEngine} {owns : Bool} {phase : RootPhase}
    (called : (do
      let (result, next) ← engine.Engine.set_completion_phase nativeStorage before phase
      let flow ← core.result.Result.Insts.CoreOpsTry.branch result
      match flow with
      | .Continue _ =>
        let owns ← rwlog_agenda.completion.RootPhase.owns_publication phase
        ok (core.result.Result.Ok owns, next)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Bool (core.convert.FromSame engine.EngineError) residual
        ok (error, next)) = .ok (.Ok owns, after)) :
    (after.completion.map (·.phase)) = some phase ∧ after.tables = before.tables ∧
      before.completion.map (·.layers) = after.completion.map (·.layers) := by
  obtain ⟨⟨status, written⟩, write, finish⟩ := returnedBind called
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at finish
  | Ok value =>
    cases value
    obtain ⟨controller, active, writeState⟩ := set_completion_phase_returned write
    simp [core.result.Result.Insts.CoreOpsTry.branch] at finish
    obtain ⟨_, _, packed⟩ := returnedBind finish
    cases Result.ok_injective packed
    simp [writeState, active]

/-- Entering Read from Test certifies the exact physical upper table as
    closed and empty, and invokes the native retained-source watch. -/
theorem observe_test_accepts {before after : NativeEngine} {root upper retained source : Usize}
    {controller : engine.CompletionSearch} {owns : Bool}
    (active : before.completion = some controller) (test : controller.phase = .Test upper retained)
    (observed : engine.Engine.observe_completion nativeStorage before root = .ok (.Ok owns, after))
    (reading : after.completion.map (·.phase) = some (.Read source)) :
    ∃ upperTable watched, before.tables.val[upper.val]? = some upperTable ∧
      upperTable.producer.closed = true ∧ upperTable.rows.val = [] ∧
      engine.Engine.watch nativeStorage before root retained = .ok (.Ok source, watched) ∧
      after.tables = watched.tables := by
  unfold engine.Engine.observe_completion at observed
  simp only [active, test] at observed
  obtain ⟨status, read, observed⟩ := returnedBind observed
  cases status with
  | Err failed =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at observed
  | Ok progress =>
    obtain ⟨closed, count⟩ := progress
    simp [core.result.Result.Insts.CoreOpsTry.branch] at observed
    cases closed with
    | false =>
      dsimp at observed
      have written := (finishes_phase observed).1
      rw [reading] at written
      cases Option.some.inj written
    | true =>
      dsimp at observed
      by_cases empty : count = 0#usize
      · simp only [ite_eq_left empty] at observed
        obtain ⟨⟨begun, watched⟩, watchedAt, finish⟩ := returnedBind observed
        cases begun with
        | Err failed =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at finish
        | Ok retainedSource =>
          simp at finish
          obtain ⟨watchPhase, sameTables, _⟩ := finishes_phase finish
          have sameSource := RootPhase.Read.inj (Option.some.inj (watchPhase.symm.trans reading))
          subst retainedSource
          obtain ⟨upperTable, occupied, didSeal, size⟩ := source_progress_returned read
          exact ⟨upperTable, watched, occupied, didSeal,
            List.length_eq_zero_iff.mp (by simpa [empty] using size), watchedAt, sameTables⟩
      · simp only [ite_eq_right empty] at observed
        obtain ⟨⟨begun, scheduled⟩, _, finish⟩ := returnedBind observed
        cases begun with
        | Err failed =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at finish
        | Ok accepted =>
          simp at finish
          have written := (finishes_phase finish).1
          rw [reading] at written
          cases Option.some.inj written

/-- Entering Copy from Read captures a closed physical source and its precise
    buffer length, starts the cursor at zero, and schedules native copy work. -/
theorem observe_read_captures {before after : NativeEngine} {root source captured next limit : Usize}
    {controller : engine.CompletionSearch} {owns : Bool}
    (active : before.completion = some controller) (readPhase : controller.phase = .Read source)
    (observed : engine.Engine.observe_completion nativeStorage before root = .ok (.Ok owns, after))
    (copying : after.completion.map (·.phase) = some (.Copy captured next limit)) :
    ∃ sourceTable scheduled, before.tables.val[source.val]? = some sourceTable ∧
      sourceTable.producer.closed = true ∧ sourceTable.rows.val.length = limit.val ∧
      captured = source ∧ next = 0#usize ∧
      engine.Engine.schedule_copy nativeStorage before root = .ok (.Ok (), scheduled) ∧
      after.tables = scheduled.tables := by
  unfold engine.Engine.observe_completion at observed
  simp only [active, readPhase] at observed
  obtain ⟨status, read, observed⟩ := returnedBind observed
  cases status with
  | Err failed =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at observed
  | Ok progress =>
    obtain ⟨closed, length⟩ := progress
    simp [core.result.Result.Insts.CoreOpsTry.branch] at observed
    cases closed with
    | false =>
      dsimp at observed
      have written := (finishes_phase observed).1
      rw [copying] at written
      cases Option.some.inj written
    | true =>
      dsimp at observed
      obtain ⟨⟨begun, scheduled⟩, queueCopy, finish⟩ := returnedBind observed
      cases begun with
      | Err failed =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at finish
      | Ok accepted =>
        cases accepted
        simp at finish
        obtain ⟨copyPhase, tableFrame, _⟩ := finishes_phase finish
        obtain ⟨rfl, rfl, rfl⟩ := RootPhase.Copy.inj (Option.some.inj (copyPhase.symm.trans copying))
        obtain ⟨sourceTable, occupied, didSeal, size⟩ := source_progress_returned read
        exact ⟨sourceTable, scheduled, occupied, didSeal, size, rfl, rfl, queueCopy, tableFrame⟩

open RwLog RwLog.Optimized RwLog.Runtime

private abbrev bindings (identify : Usize → GTerm) (demand : NativeDemand) :=
  RuntimeDemand.decodeBindings identify (NativeGroundKey.keyFields demand.key)

/-- A previously sealed physical producer holds every assignment admitted by
    its exact demand. This is the completeness invariant used across credits. -/
def SealedSlotsComplete (plan : DecodedPlan) (M : Interp) (names : Nat → Sym)
    (identify : Usize → GTerm) (state : NativeEngine) : Prop :=
  ∀ (slot : Usize) (table : engine.Table), state.tables.val[slot.val]? = some table →
    table.producer.closed = true → ∀ depth σ,
      ScopedEngineCorrect.Allowed plan M
        ⟨table.demand.instruction.val, bindings identify table.demand⟩ depth σ →
      NativeObservation.tableDenotation M names ⟨state⟩ slot σ

/-- The actual selected retained table covers the source query on the copied
    key after a sealed empty upper table certifies the same recorded split. -/
theorem retained_table_covers {state : NativeEngine} {upperSlot sourceSlot : Usize}
    {rootTable upperTable sourceTable : engine.Table} {controller : engine.CompletionSearch}
    {split : rwlog_native_graph.open_calls.Split}
    (accepted : rwlog_graph.open_calls.CompletionLayers.accepts_copy controller.layers
      rootTable.demand sourceTable.demand = .ok true)
    (upperRead : state.tables.val[upperSlot.val]? = some upperTable)
    (upperClosed : upperTable.producer.closed = true)
    (upperEmpty : upperTable.rows.val = [])
    (retainedRead : state.tables.val[sourceSlot.val]? = some sourceTable)
    (retainedClosed : sourceTable.producer.closed = true)
    (selected : controller.layers.previous.val[rootTable.demand.instruction.val]? = some split)
    (upperAddress : split.with_call = upperTable.demand.instruction)
    (upperKey : upperTable.demand.key = rootTable.demand.key)
    (source : alloc.vec.Vec GraphOpenCalls.Instruction) (roots : GraphSpanDriver.Roots)
    (term : Usize → Pat) (raw : Nat → Graph) (P : Program) (q : Rel)
    (compiled : (GraphProgramDriver.decodePlan source rootTable.demand.instruction roots term P.sorts).SourceAt P q)
    (ordered : GraphLowering.Postorder source.val) (sourceAt : GraphOpenCalls.SourceTape term raw source.val)
    (depth : Nat) {plan : DecodedPlan}
    (reads : GraphLowering.DecodesTape plan term state.plan.nodes.val)
    (splitAt : GraphOpenCalls.SplitAt term P.sorts.interp state.plan.nodes.val
      (GraphCompletionLayers.describedLayers source.val ordered term raw depth rootTable.demand.instruction.val)
      split)
    {names : Nat → Sym} {identify : Usize → GTerm}
    (complete : SealedSlotsComplete plan P.sorts.interp names identify state) :
    ∀ σ, DemandSemantics.Holds (bindings identify rootTable.demand) σ →
      (compileGraph q).holds P.sorts.interp (P.meaningAt P.sorts.interp) σ →
      NativeObservation.tableDenotation P.sorts.interp names ⟨state⟩ sourceSlot σ := by
  obtain ⟨selectedSplit, selectedAt, sourceAddress, sourceKey⟩ := accepts_copy_returned accepted
  have same := Option.some.inj (selectedAt.symm.trans selected)
  subst selectedSplit
  have upperSem := splitAt.withCall
  change GraphOpenCalls.At _ _ _ split.with_call _ at upperSem
  rw [upperAddress] at upperSem
  have keptSem := splitAt.withoutCalls
  change GraphOpenCalls.At _ _ _ split.without_calls _ at keptSem
  rw [sourceAddress] at keptSem
  have emptyOnKey σ (key : DemandSemantics.Holds (bindings identify rootTable.demand) σ) :
      ¬ OpenCalls.Possible P.sorts.interp
        (GraphCompletionLayers.describedLayers source.val ordered term raw depth rootTable.demand.instruction.val)
        σ := by
    intro possible
    have keyRead : DemandSemantics.Holds (bindings identify upperTable.demand) σ := by
      simpa only [bindings, upperKey] using key
    have row := complete upperSlot upperTable upperRead upperClosed 0 σ
      ⟨keyRead, (upperSem plan reads 0 σ).mpr possible⟩
    unfold NativeObservation.tableDenotation at row
    rw [NativeObservation.tableRows_read (query := ⟨state⟩) upperRead, upperEmpty] at row
    simp at row
  intro σ requested held
  have layer := GraphCompletionLayers.compiled_layer_refutation
    source rootTable.demand.instruction roots term raw P q compiled ordered sourceAt P.sorts.interp
    depth (bindings identify rootTable.demand) emptyOnKey σ requested
  have keptKey : DemandSemantics.Holds (bindings identify sourceTable.demand) σ := by
    simpa only [bindings, sourceKey] using requested
  exact complete sourceSlot sourceTable retainedRead retainedClosed 0 σ
    ⟨keptKey, (keptSem plan reads 0 σ).mpr (layer.mpr held)⟩

end rwlog_engine
