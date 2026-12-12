import RwlogNativeAnswers.Funs

open Aeneas Aeneas.Std

namespace rwlog_native_answers

/-- Every ordinary row-service result returns the active arena and retains the
    scratch arena for the next pulse. This includes a Rust `Err` outcome. -/
theorem Readback.swap_result (before : Readback) (arena : rwlog_native_graph.arena.Arena)
    (after : OutputRow) (cursor : readback.RowCursor)
    (result : core.result.Result (Option Answer) AnswerError)
    (called : readback.service_row rwlog_term.view.View.Insts.CoreMarkerCopy
      OutputRow.Insts.Rwlog_answersReadbackRowSinkViewAnswer
      { before.output with reifier :=
        { before.output.reifier with store := { before.output.reifier.store with arena } } }
      (alloc.vec.Vec.deref before.terms.columns)
      (alloc.vec.Vec.deref before.terms.constraints) before.cursor =
      .ok (result, after, cursor)) :
    Readback.step before arena = .ok (result,
      { before with cursor, output := { after with reifier := { after.reifier with store :=
        { after.reifier.store with arena := before.output.reifier.store.arena } } } },
      after.reifier.store.arena) := by
  simp [Readback.step, called]


end rwlog_native_answers
