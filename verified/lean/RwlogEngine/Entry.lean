import RwlogEngine.Funs

open Aeneas Aeneas.Std Result

noncomputable section

namespace rwlog_engine

abbrev nativeStorage :=
  engine.StdStorage.Insts.RwlogEngineEngineStorageHashMapDemandUsizeRandomStateGlobalVecDequeTicketedWorkAnswerJobRowPublicationArcAnswerReductionJobRowReductionJoinHeadGlobalVecDequeUsizeGlobal

/-- A source validation error is returned by the public entry point. -/
theorem start_source_error (program : rwlog_native_graph.source.SourceProgram)
    (query : rwlog_native_graph.source.Expr) (budget : rwlog.validation.ValidationBudget)
    (error : rwlog.validation.ValidationError)
    (checked : rwlog_validation_source.validation.validate_structure program query = .ok (.Err error)) :
    start program query budget = .ok (.Err error) := by
  simp [start, checked, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- A call with zero credits keeps the exact query and returns an empty row range. -/
theorem Query.advance_zero (query : Query) (count : Usize) (state : engine.EngineStatus)
    (rows : engine.Engine.root_rows nativeStorage query.engine = .ok count)
    (status : engine.Engine.status nativeStorage query.engine = .ok state) :
    query.advance 0#usize =
      .ok ({ status := state, spent := 0#usize, emitted := { start := count, «end» := count } }, query) := by
  have paused : engine.Engine.advance_loop nativeStorage query.engine 0#usize 0#usize =
      .ok (query.engine, 0#usize) := by
    unfold engine.Engine.advance_loop
    rw [loop]
    simp [engine.Engine.advance_loop.body]
  simp [Query.advance, engine.Engine.advance, rows, status, paused]

theorem returnedBind {A B : Type} {call : Result A} {next : A → Result B} {out : B}
    (returned : Std.bind call next = .ok out) : ∃ value, call = .ok value ∧ next value = .ok out := by
  cases ran : call using Result.cases with
  | ret value =>
    exact ⟨value, rfl, by simpa only [ran, Std.bind_ok] using returned⟩
  | vis effect resume => simp only [ran, Std.bind_vis, vis_not_ok] at returned
  | div => simp only [ran, Std.bind_div, div_not_ok] at returned

/-- The public result reports the returned query's status and the exact interval
    between the original and returned root-row counts. -/
theorem Query.advance_readout {query next : Query} {work : Usize} {report : engine.Advance}
    (returned : query.advance work = .ok (report, next)) :
    engine.Engine.root_rows nativeStorage query.engine = .ok report.emitted.start ∧
    engine.Engine.root_rows nativeStorage next.engine = .ok report.emitted.«end» ∧
    engine.Engine.status nativeStorage next.engine = .ok report.status := by
  unfold Query.advance at returned
  obtain ⟨⟨summary, updated⟩, ran, packaged⟩ := returnedBind returned
  have pair := Result.ok_injective packaged
  cases pair
  unfold engine.Engine.advance at ran
  obtain ⟨first, initial, rest⟩ := returnedBind ran
  obtain ⟨⟨engine, spent⟩, _, rest⟩ := returnedBind rest
  obtain ⟨status, observed, rest⟩ := returnedBind rest
  obtain ⟨last, finalRows, packed⟩ := returnedBind rest
  cases Result.ok_injective packed
  exact ⟨initial, finalRows, observed⟩

private theorem closed_of_status_complete (query : Query)
    (complete : engine.Engine.status nativeStorage query.engine = .ok .Complete) :
    engine.Engine.root_closed nativeStorage query.engine = .ok true := by
  unfold engine.Engine.status at complete
  obtain ⟨empty, _, rest⟩ := returnedBind complete
  obtain ⟨closed, root, rest⟩ := returnedBind rest
  cases closed with
  | true => exact root
  | false =>
    obtain ⟨status, read, returned⟩ := returnedBind rest
    have completeStatus : status = .Ok true := by
      cases status with
      | Err error => simp at returned
      | Ok ready => cases ready <;> simp_all
    subst status
    unfold rwlog_agenda.advance.query_status at read
    cases failure : query.engine.failure with
    | some error => simp [failure] at read
    | none =>
      simp only [failure] at read
      obtain ⟨lifecycle, outcome, mapped⟩ := returnedBind read
      unfold rwlog_agenda.completion.query_lifecycle at outcome
      obtain ⟨checked, _, mappedStatus⟩ := returnedBind outcome
      cases checked <;> simp at mappedStatus <;> subst lifecycle <;> simp at mapped

/-- A completed result requires the returned query's root to be closed. -/
theorem Query.advance_complete_root_closed {query next : Query} {work : Usize}
    {report : engine.Advance} (returned : query.advance work = .ok (report, next))
    (complete : report.status = .Complete) :
    engine.Engine.root_closed nativeStorage next.engine = .ok true := by
  apply closed_of_status_complete next
  rw [← complete]
  exact (Query.advance_readout returned).2.2

/-- Advancing a completed query again preserves the state and emits no rows. -/
theorem Query.advance_after_complete {query next : Query} {work : Usize}
    {report : engine.Advance} (returned : query.advance work = .ok (report, next))
    (complete : report.status = .Complete) (more : Usize) :
    next.advance more = .ok ({
      status := .Complete
      spent := 0#usize
      emitted := { start := report.emitted.«end», «end» := report.emitted.«end» }
    }, next) := by
  have root := Query.advance_complete_root_closed returned complete
  obtain ⟨_, rows, status⟩ := Query.advance_readout returned
  have stopped : engine.Engine.pump nativeStorage next.engine = .ok (none, next.engine) := by
    cases failure : next.engine.failure <;> simp [engine.Engine.pump, failure, root]
  have paused : engine.Engine.advance_loop nativeStorage next.engine more 0#usize =
      .ok (next.engine, 0#usize) := by
    unfold engine.Engine.advance_loop
    rw [loop]
    simp [engine.Engine.advance_loop.body, stopped]
  simp [Query.advance, engine.Engine.advance, rows, status, complete, paused]

/-- The public family is the retained buffer of the query's root table. -/
def Query.rootRows (query : Query) : List rwlog_native_answers.Answer :=
  ((query.engine.root.bind fun root => query.engine.tables.val[root.val]?).map
    fun table => table.rows.val).getD []

private theorem root_rows_count {query : Query} {count : Usize}
    (returned : engine.Engine.root_rows nativeStorage query.engine = .ok count) :
    count.val = query.rootRows.length := by
  unfold engine.Engine.root_rows at returned
  cases root : query.engine.root with
  | none =>
    simp only [root] at returned
    cases Result.ok_injective returned
    simp [Query.rootRows, root]
  | some slot =>
    have read :
        core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice engine.Table)
          (alloc.vec.Vec.deref query.engine.tables) slot =
          .ok query.engine.tables.val[slot.val]? := by
      change Result.ok (alloc.vec.Vec.deref query.engine.tables).val[slot.val]? =
        Result.ok query.engine.tables.val[slot.val]?
      simp only [alloc.vec.Vec.deref, Slice.from_val]
    simp only [root] at returned
    rw [read, Std.bind_ok] at returned
    cases found : query.engine.tables.val[slot.val]? <;>
      simp only [found] at returned <;>
      cases Result.ok_injective returned <;>
      simp [Query.rootRows, root, found]

/-- The emitted interval is measured in the actual retained root families. -/
theorem Query.advance_row_interval {query next : Query} {work : Usize} {report : engine.Advance}
    (returned : query.advance work = .ok (report, next)) :
    report.emitted.start.val = query.rootRows.length ∧
      report.emitted.«end».val = next.rootRows.length := by
  obtain ⟨first, last, _⟩ := Query.advance_readout returned
  exact ⟨root_rows_count first, root_rows_count last⟩

/-- The public status accessor agrees with the status in the last advance. -/
theorem Query.status_after_advance {query next : Query} {work : Usize} {report : engine.Advance}
    (returned : query.advance work = .ok (report, next)) :
    next.status = .ok report.status :=
  (Query.advance_readout returned).2.2

/-- The actual public answer slice contains exactly the retained root rows. -/
theorem Query.answers_readout (query : Query) :
    query.answers ⦃ rows => rows.val = query.rootRows ⦄ := by
  cases root : query.engine.root with
  | none =>
    simp [Query.answers, engine.Engine.answers, Query.rootRows, root, Array.to_slice,
      Aeneas.Std.Array.empty, WP.spec_ok]
  | some slot =>
    cases found : query.engine.tables.val[slot.val]? <;>
      simp [Query.answers, engine.Engine.answers, engine.Engine.rows, Query.rootRows,
        root, found, core.slice.Slice.get, alloc.vec.Vec.deref, Slice.from_val,
        Array.to_slice, Aeneas.Std.Array.empty, WP.spec_ok]

/-- The actual node accessor reads the shared arena at the requested handle. -/
theorem Query.node_readout (query : Query) (id : Usize) :
    query.node id = .ok query.engine.plan.arena.nodes.val[id.val]? := by
  cases node : query.engine.plan.arena.nodes.val[id.val]? <;>
    simp [Query.node, engine.Engine.arena, rwlog_native_graph.plan.Plan.impl.arena,
      rwlog_native_graph.arena.Arena.impl.nodes, core.slice.Slice.get,
      alloc.vec.Vec.deref, Slice.from_val, node, core.option.OptionShared0T.copied]

/-- The actual symbol accessor reads the spelling held by the shared interner. -/
theorem Query.symbol_readout (query : Query) (id : Usize) :
    query.symbol id = .ok query.engine.plan.arena.symbols.val[id.val]? := by
  cases spelling : query.engine.plan.arena.symbols.val[id.val]? <;>
    simp [Query.symbol, engine.Engine.arena, rwlog_native_graph.plan.Plan.impl.arena,
      rwlog_native_graph.arena.Arena.symbol, core.slice.Slice.get,
      alloc.vec.Vec.deref, Slice.from_val, spelling, _root_.native_storage.SharedName.spelling]

end rwlog_engine
