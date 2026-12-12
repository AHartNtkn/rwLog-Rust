import RwLogVerified.NativeReadbackMap
import RwLogVerified.Runtime.Term.Views

/-! Equation readback uses the native row cursor and its actual output vector. -/

namespace RwLogVerified.NativeReadbackColumns

open Aeneas Aeneas.Std Result rwlog_native_answers

abbrev View := rwlog_native_answers.rwlog_term.view.View

noncomputable abbrev sink := OutputRow.Insts.Rwlog_answersReadbackRowSinkViewAnswer

inductive Selected (columns : List (Usize × View)) (before : readback.RowCursor) : Option (readback.RowItem View) → Prop where
  | end (done : columns[before.column.val]? = none) : Selected columns before none
  | column (slot : Usize) (root : View) (after : Usize)
      (read : columns[before.column.val]? = some (slot, root)) (tick : after.val = before.column.val + 1) :
      Selected columns before (some ⟨root, .Column slot, { before with column := after }⟩)

/-- With no constraints, the actual row service selects exactly the current
column, or returns exhausted at the end of the input list. -/
theorem next_column (terms : Terms) (before : readback.RowCursor) (noGuards : terms.constraints.val = []) :
    readback.next_root rwlog_native_answers.rwlog_term.view.View.Insts.CoreMarkerCopy terms.columns.deref terms.constraints.deref before ⦃ out =>
      Selected terms.columns.val before out ⦄ := by
  simp only [readback.next_root, Runtime.Term.slice_get_list, alloc.vec.Vec.deref, Slice.from_val, bind_ok]
  cases stored : terms.columns.val[before.column.val]? with
  | none =>
    simp [noGuards]
    exact .end stored
  | some item =>
    obtain ⟨slot, root⟩ := item
    have inside := (List.getElem?_eq_some_iff.mp stored).1
    step with Usize.add_spec (x := before.column) (y := 1#usize) (by scalar_tac) as ⟨after, advanced⟩
    exact .column slot root after stored advanced

private theorem reserve_keeps {T : Type} (stack : alloc.vec.Vec T) :
    CheckedReserve.Insts.Rwlog_answersAssembleReserve.reserve stack ⦃ outcome => outcome.2 = stack ⦄ := by
  obtain ⟨status, reserved⟩ := StdStorage.reserve_payload .vector T stack stack.val.length 1#usize
  cases status <;> simp [CheckedReserve.Insts.Rwlog_answersAssembleReserve.reserve, alloc.vec.Vec.try_reserve,
    reserved, core.result.Result.is_ok, WP.spec_ok]

private theorem pushed {T : Type} (stack : alloc.vec.Vec T) (entry : T) :
    assemble.push CheckedReserve.Insts.Rwlog_answersAssembleReserve stack entry ⦃ outcome =>
      match outcome.1 with
      | .Err _ => True
      | .Ok _ => outcome.2.val = stack.val ++ [entry] ⦄ := by
  unfold assemble.push
  dsimp only
  split
  · exact (WP.spec_ok _).mpr trivial
  · rename_i notMax
    step with reserve_keeps stack as ⟨paid, buffer, unchanged⟩
    subst buffer
    split
    · have fits : stack.val.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec stack entry fits as ⟨updated, append⟩
      exact append
    · exact (WP.spec_ok _).mpr trivial

structure ColumnWritten (before after : OutputRow) (slot term : Usize) : Prop where
  fields : after.row.columns.val = before.row.columns.val ++ [(slot, term)]
  constraints : after.row.constraints = before.row.constraints
  reifier : after.reifier = before.reifier
  seen : after.seen = before.seen
  width : after.row.visible_width.val = before.reifier.store.variables.length

/-- Writing one column leaves the active reifier untouched and appends the
exact handle it just returned. -/
theorem write_column (row : OutputRow) (slot term : Usize)
    (capacity : row.reifier.store.variables.length ≤ Usize.max) :
    sink.column row slot term ⦃ outcome =>
      match outcome.1 with
      | .Err _ => True
      | .Ok _ => ColumnWritten row outcome.2 slot term ⦄ := by
  change OutputRow.Insts.Rwlog_answersReadbackRowSinkViewAnswer.column row slot term ⦃ _ ⦄
  unfold OutputRow.Insts.Rwlog_answersReadbackRowSinkViewAnswer.column
  unfold std.collections.hash.map.HashMap.len
  split
  · rename_i fits
    rw [bind_ok]
    unfold assemble.write_column
    simp only [Aeneas.Std.bind_assoc]
    refine WP.spec_bind (pushed row.row.columns (slot, term)) ?_
    rintro ⟨result, columns⟩ receipt
    cases result with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
    | Ok _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      exact ⟨receipt, rfl, rfl, rfl, Usize.ofNatCore_val_eq _⟩
  · rename_i impossible
    exact (impossible capacity).elim

end RwLogVerified.NativeReadbackColumns
