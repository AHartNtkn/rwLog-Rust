import RwlogEngine.Funs

open Aeneas Aeneas.Std Result

noncomputable section

namespace rwlog_engine

private abbrev nativeStorage :=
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

private theorem returnedBind {A B : Type} {call : Result A} {next : A → Result B} {out : B}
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

end rwlog_engine
