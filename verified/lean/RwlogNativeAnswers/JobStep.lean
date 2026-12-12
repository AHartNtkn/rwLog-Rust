import RwlogNativeAnswers.Funs

open Aeneas Aeneas.Std

namespace rwlog_native_answers

/-- The live template service leaves the shared arena unchanged and either retains
    its actual next phase or transfers its exact failure. -/
theorem AnswerJob.template_result (arena : rwlog_native_graph.arena.Arena) (template : Template)
    (result : core.result.Result Phase AnswerError)
    (called : Template.step template arena = .ok result) :
    AnswerJob.step ⟨.Template template⟩ arena = .ok ((match result with
      | .Ok phase => .Ok (.Pending ⟨phase⟩)
      | .Err error => .Err error), arena) := by
  cases result <;> simp [AnswerJob.step, called, core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
       core.convert.FromSame.from]

/-- The live selection service retains the next phase emitted by the same native
    cursor that consumes join and projection inputs. -/
theorem AnswerJob.select_result (arena : rwlog_native_graph.arena.Arena) (select : Select)
    (result : core.result.Result Phase AnswerError)
    (called : Select.step select = .ok result) :
    AnswerJob.step ⟨.Select select⟩ arena = .ok ((match result with
      | .Ok phase => .Ok (.Pending ⟨phase⟩)
      | .Err error => .Err error), arena) := by
  cases result <;> simp [AnswerJob.step, called, core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
       core.convert.FromSame.from]

/-- The emitted `AnswerJob::step` calls the concrete native arena solver. It keeps
    its post-step arena on pending, ready (including contradiction), and error. -/
theorem AnswerJob.solve_result (arena after : rwlog_native_graph.arena.Arena) {working result}
    (called : solve.step
      rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer
      arena working = .ok (result, after)) :
    AnswerJob.step ⟨.Solve working⟩ arena = .ok ((match result with
      | .Ok (.Pending phase) => .Ok (.Pending ⟨.Solve phase⟩)
      | .Ok (.Ready row) => .Ok (.Ready row)
      | .Err error => .Err error), after) := by
  cases result with
  | Err error => simp [AnswerJob.step, called, core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
       core.convert.FromSame.from]
  | Ok step => cases step <;> simp [AnswerJob.step, called, core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
       core.convert.FromSame.from]

/-- A native matcher that has exhausted its alternatives returns the exact
    no-solution observation from the enclosing live answer step. -/
theorem AnswerJob.match_impossible (arena after : rwlog_native_graph.arena.Arena)
    {matching next}
    (called :
      rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.match_step
        arena matching 1#usize = .ok (.Ok .Impossible, after, next)) :
    AnswerJob.step ⟨.Solve (.Match matching)⟩ arena = .ok (.Ok (.Ready none), after) := by
  have solved : solve.step
      rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer
      arena (.Match matching) = .ok (.Ok (.Ready none), after) := by
    simp [solve.step, called, core.result.Result.Insts.CoreOpsTry.branch]
  exact AnswerJob.solve_result arena after solved

/-- A finished native readback transports its exact row and final arena to the
    enclosing live answer step. -/
theorem AnswerJob.read_ready (arena after : rwlog_native_graph.arena.Arena)
    {readback next} (row : Answer)
    (called :
      rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.read_step
        arena readback = .ok (.Ok (some row), after, next)) :
    AnswerJob.step ⟨.Solve (.Read readback)⟩ arena = .ok (.Ok (.Ready (some row)), after) := by
  have solved : solve.step
      rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer
      arena (.Read readback) = .ok (.Ok (.Ready (some row)), after) := by
    simp [solve.step, called, core.result.Result.Insts.CoreOpsTry.branch]
  exact AnswerJob.solve_result arena after solved

theorem AnswerJob.matcher_no_solution (arena : rwlog_native_graph.arena.Arena)
    (terms : Terms) {matching next nodes credits}
    (readNodes : rwlog_native_graph.arena.Arena.impl.nodes arena = .ok nodes)
    (called : rwlog_term.unify.Unification.resume
      rwlog_term.unify.NativeMemo.Insts.Rwlog_termUnifyOccursMemo matching nodes 1#usize =
        .ok (.NoSolution, next, credits)) :
    AnswerJob.step ⟨.Solve (.Match (terms, matching))⟩ arena =
      .ok (.Ok (.Ready none), arena) := by
  have dispatched :
      rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.match_step
        arena (terms, matching) 1#usize = .ok (.Ok .Impossible, arena, (terms, next)) := by
    simp [rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.match_step,
      readNodes, called]
  exact AnswerJob.match_impossible arena arena dispatched

theorem AnswerJob.readback_ready (arena after : rwlog_native_graph.arena.Arena)
    (readback next : Readback) (row : Answer)
    (called : Readback.step readback arena = .ok (.Ok (some row), next, after)) :
    AnswerJob.step ⟨.Solve (.Read readback)⟩ arena = .ok (.Ok (.Ready (some row)), after) := by
  have dispatched :
      rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.read_step
        arena readback = .ok (.Ok (some row), after, next) := by
    simp [rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.read_step,
      called]
  exact AnswerJob.read_ready arena after row dispatched


end rwlog_native_answers
