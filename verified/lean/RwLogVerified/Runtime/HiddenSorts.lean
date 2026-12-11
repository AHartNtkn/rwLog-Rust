import RwlogSorts.Funs
import RwLogVerified.Runtime.Term.Views
import RwLogAnswers.SortProjection

/-! A ground-state witness decides one conjunction of unary sort guards. -/

namespace RwLogVerified.Runtime.HiddenSorts

open Aeneas Aeneas.Std Result rwlog_sorts
open RwLogVerified.Runtime.Term (deref_list slice_get_list)

def bitAt (members : Slice (alloc.vec.Vec Bool)) (columns : Slice Usize)
    (state test : Nat) : Option Bool := do
  let column ← columns.val[test]?
  let row ← members.val[column.val]?
  row.val[state]?

def Accepts (members : Slice (alloc.vec.Vec Bool)) (columns : Slice Usize) (state : Nat) : Prop :=
  ∀ test < columns.val.length, bitAt members columns state test = some true

def Layout (members : Slice (alloc.vec.Vec Bool)) (columns : Slice Usize) (width : Nat) : Prop :=
  ∀ test < columns.val.length, ∀ state < width, ∃ column row bit,
    columns.val[test]? = some column ∧ members.val[column.val]? = some row ∧
      row.val[state]? = some bit

structure CursorAt (members : Slice (alloc.vec.Vec Bool)) (columns : Slice Usize)
    (width state test : Nat) : Prop where
  stateBound : state ≤ width
  testBound : state < width → test < columns.val.length
  rejected : ∀ earlier < state, ¬ Accepts members columns earlier
  accepted : ∀ earlier < test, bitAt members columns state earlier = some true

def Observation (members : Slice (alloc.vec.Vec Bool)) (columns : Slice Usize)
    (width state test : Nat) : guard.HiddenGroupStep → Prop
  | .Invalid => False
  | .Empty => ∀ candidate < width, ¬ Accepts members columns candidate
  | .Witness => state < width ∧ Accepts members columns state
  | .Continue next cursor => CursorAt members columns width next.val cursor.val ∧
      (next.val = state + 1 ∧ cursor.val = 0 ∨
        next.val = state ∧ cursor.val = test + 1)

theorem step_spec (members : Slice (alloc.vec.Vec Bool)) (columns : Slice Usize)
    (width state test : Usize) (layout : Layout members columns width.val)
    (cursor : CursorAt members columns width.val state.val test.val) :
    guard.hidden_group_step members columns width state test
      ⦃ out => Observation members columns width.val state.val test.val out ⦄ := by
  unfold guard.hidden_group_step
  split
  · rename_i past
    apply (WP.spec_ok _).mpr
    intro candidate inside
    apply cursor.rejected candidate
    scalar_tac
  · rename_i notPast
    have inside : state.val < width.val := by scalar_tac
    have index := cursor.testBound inside
    obtain ⟨column, row, bit, atColumn, atRow, atBit⟩ := layout test.val index state.val inside
    simp only [slice_get_list, bind_ok, atColumn, atRow, deref_list, atBit]
    cases bit with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      step with Usize.add_spec (x := state) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      simp only [Observation]
      have increment : next.val = state.val + 1 := hn
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, .inl ⟨increment, rfl⟩⟩
      · intro more
        have nonempty := index
        scalar_tac
      · intro earlier prior accepted
        by_cases old : earlier < state.val
        · exact cursor.rejected earlier old accepted
        · have same : earlier = state.val := by omega
          subst earlier
          have acceptedBit := accepted test.val index
          simp [bitAt, atColumn, atRow, atBit] at acceptedBit
      · intro earlier before
        scalar_tac
    | true =>
      simp only [ite_true]
      step with Usize.add_spec (x := test) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      have increment : next.val = test.val + 1 := hn
      have accepted : ∀ earlier < next.val, bitAt members columns state.val earlier = some true := by
        intro earlier prior
        by_cases old : earlier < test.val
        · exact cursor.accepted earlier old
        · have same : earlier = test.val := by omega
          subst earlier
          simp [bitAt, atColumn, atRow, atBit]
      split
      · rename_i last
        apply (WP.spec_ok _).mpr
        refine ⟨inside, ?_⟩
        intro earlier prior
        apply accepted
        scalar_tac
      · rename_i more
        apply (WP.spec_ok _).mpr
        refine ⟨⟨by omega, ?_, cursor.rejected, accepted⟩, .inr ⟨rfl, increment⟩⟩
        intro stateInside
        scalar_tac

theorem finished_exact (members : Slice (alloc.vec.Vec Bool)) (columns : Slice Usize)
    (width state test : Nat) (run : RwLog.GTerm → Nat) (admits : Nat → RwLog.GTerm → Prop)
    (bounded : ∀ value, run value < width)
    (reachable : ∀ candidate < width, ∃ value, run value = candidate)
    (reads : ∀ index < columns.val.length, ∀ value,
      bitAt members columns (run value) index = some true ↔ admits index value)
    (out : guard.HiddenGroupStep) (observed : Observation members columns width state test out) :
    match out with
    | .Witness => ∃ value, ∀ index < columns.val.length, admits index value
    | .Empty => ¬ ∃ value, ∀ index < columns.val.length, admits index value
    | _ => True := by
  cases out with
  | Continue => trivial
  | Invalid => trivial
  | Witness =>
    obtain ⟨inside, accepted⟩ := observed
    obtain ⟨value, atState⟩ := reachable state inside
    refine ⟨value, fun index bound => (reads index bound value).mp ?_⟩
    simpa only [atState] using accepted index bound
  | Empty =>
    rintro ⟨value, accepted⟩
    exact observed (run value) (bounded value) fun index bound =>
      (reads index bound value).mpr (accepted index bound)

end RwLogVerified.Runtime.HiddenSorts
