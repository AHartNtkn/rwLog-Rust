import RwLogVerified.NativeReadbackColumns
import RwLogVerified.NativeJoinAssembly

/-! The actual readback guard writer retains one occurrence per output
handle. Its seen set and delivered guard vector refer to the same terms. -/

namespace RwLogVerified.NativeGuardWrite

open Aeneas Aeneas.Std Result rwlog_native_answers
open NativeReadbackColumns (sink)

private theorem unique_exact (term : Usize) (items : List Usize) :
    StdStorage.insertUnique core.cmp.EqUsize term items ⦃ out =>
      if term ∈ items then out = (false, items) else out = (true, items ++ [term]) ⦄ := by
  induction items with
  | nil => simp [StdStorage.insertUnique]
  | cons head rest ih =>
    by_cases same : term = head
    · subst head
      simp [StdStorage.insertUnique]
    · simp [StdStorage.insertUnique, same]
      refine WP.spec_bind ih ?_
      rintro ⟨fresh, updated⟩ checked
      by_cases already : term ∈ rest
      · rw [ite_eq_left already] at checked
        have fields := Prod.mk.inj checked
        obtain ⟨rfl, rfl⟩ := fields
        simp [already]
      · rw [ite_eq_right already] at checked
        have fields := Prod.mk.inj checked
        obtain ⟨rfl, rfl⟩ := fields
        simp [already]

private theorem mark_exact (items : List Usize) (term : Usize) :
    mark core.cmp.EqUsize Usize.Insts.CoreHashHash items term ⦃ out =>
      match out.1 with
      | .Err _ => True
      | .Ok fresh =>
        if term ∈ items then (fresh, out.2) = (false, items)
        else (fresh, out.2) = (true, items ++ [term]) ⦄ := by
  obtain ⟨status, reserved⟩ := StdStorage.reserve_payload .hashSet Usize items items.length 1#usize
  unfold mark
  change (Aeneas.Std.bind (StdStorage.reserve .hashSet Usize items items.length 1#usize) _) ⦃ _ ⦄
  rw [reserved, bind_ok]
  cases status with
  | Err _ => simp [core.result.Result.map_err, mark.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorAnswerError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok _ =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, std.collections.hash.set.HashSet.insert]
    refine WP.spec_bind (unique_exact term items) ?_
    rintro ⟨fresh, after⟩ profile
    simpa using profile

def Indexed (row : OutputRow) : Prop := row.seen = row.row.constraints.val

structure Written (before after : OutputRow) (term : Usize) : Prop where
  indexed : Indexed after
  columns : after.row.columns = before.row.columns
  visible : after.row.visible_width = before.row.visible_width
  reifier : after.reifier = before.reifier
  constraints : after.row.constraints.val =
    before.row.constraints.val ++ if term ∈ before.row.constraints.val then [] else [term]

theorem write_constraint (row : OutputRow) (term : Usize) (indexed : Indexed row) :
    sink.constraint row term ⦃ out =>
      match out.1 with
      | .Err _ => True
      | .Ok _ => Written row out.2 term ⦄ := by
  change OutputRow.Insts.Rwlog_answersReadbackRowSinkViewAnswer.constraint row term ⦃ _ ⦄
  unfold OutputRow.Insts.Rwlog_answersReadbackRowSinkViewAnswer.constraint assemble.write_constraint
  simp only [Aeneas.Std.bind_assoc]
  refine WP.spec_bind (mark_exact row.seen term) ?_
  rintro ⟨status, stored⟩ exactInsert
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok fresh =>
    change (if term ∈ row.seen then (fresh, stored) = (false, row.seen)
      else (fresh, stored) = (true, row.seen ++ [term])) at exactInsert
    have same : row.seen = row.row.constraints.val := indexed
    by_cases occurred : term ∈ row.row.constraints.val
    · rw [same, ite_eq_left occurred] at exactInsert
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactInsert
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      exact ⟨rfl, rfl, rfl, rfl, by simp [occurred]⟩
    · rw [same, ite_eq_right occurred] at exactInsert
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj exactInsert
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      refine WP.spec_bind (NativeJoinAssembly.push_exact row.row.constraints term) ?_
      rintro ⟨written, constraints⟩ fields
      cases written with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
      | Ok _ =>
        change constraints.val = row.row.constraints.val ++ [term] at fields
        simp
        exact ⟨fields.symm, rfl, rfl, rfl, by simpa [occurred] using fields⟩

end RwLogVerified.NativeGuardWrite
