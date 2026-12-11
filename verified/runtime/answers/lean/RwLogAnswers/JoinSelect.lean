import RwLogAnswers.Columns
import RwLogAnswers.MatchFinite
import RwLogVerified.Runtime.Term.Views

/-! The native join cursor consumes an ordered column merge or one
remaining constraint from the immutable operands. -/

namespace RwLogAnswers.JoinSelect

open Aeneas Aeneas.Std Result rwlog_answers

abbrev Position := columns.JoinPosition

def Advanced (before after : Position) (l r c d : Nat) : Prop :=
  after.left_column.val = before.left_column.val + l ∧
  after.right_column.val = before.right_column.val + r ∧
  after.left_constraint.val = before.left_constraint.val + c ∧
  after.right_constraint.val = before.right_constraint.val + d

def InRange (left right leftConstraints rightConstraints : Nat) (position : Position) : Prop :=
  position.left_column.val ≤ left ∧ position.right_column.val ≤ right ∧
  position.left_constraint.val ≤ leftConstraints ∧ position.right_constraint.val ≤ rightConstraints

def remaining (left right leftConstraints rightConstraints : Nat) (position : Position) : Nat :=
  left - position.left_column.val + (right - position.right_column.val) +
    (leftConstraints - position.left_constraint.val) + (rightConstraints - position.right_constraint.val)

def ChoiceAt (left right : List NativeColumn) (leftConstraints rightConstraints : List Usize)
    (before after : Position) : columns.JoinAction → Prop :=
  let l := left[before.left_column.val]?
  let r := right[before.right_column.val]?
  let c := leftConstraints[before.left_constraint.val]?
  let d := rightConstraints[before.right_constraint.val]?
  fun action => match action with
  | .Left column => MergeAt l r (.Left column) ∧ Advanced before after 1 0 0 0
  | .Right column => MergeAt l r (.Right column) ∧ Advanced before after 0 1 0 0
  | .Shared column other => MergeAt l r (.Shared column other) ∧ Advanced before after 1 1 0 0
  | .LeftConstraint term => l = none ∧ r = none ∧ c = some term ∧ Advanced before after 0 0 1 0
  | .RightConstraint term => l = none ∧ r = none ∧ c = none ∧ d = some term ∧ Advanced before after 0 0 0 1
  | .Done => l = none ∧ r = none ∧ c = none ∧ d = none ∧ after = before

private theorem selectedLeft {l r : Option NativeColumn} {column : NativeColumn}
    (chosen : MergeAt l r (.Left column)) : l = some column := by
  cases l <;> cases r <;> simp [MergeAt] at chosen ⊢ <;> aesop

private theorem selectedRight {l r : Option NativeColumn} {column : NativeColumn}
    (chosen : MergeAt l r (.Right column)) : r = some column := by
  cases l <;> cases r <;> simp [MergeAt] at chosen ⊢ <;> aesop

private theorem selectedShared {l r : Option NativeColumn} {column : NativeColumn} {other : Usize}
    (chosen : MergeAt l r (.Shared column other)) : l = some column ∧ ∃ right, r = some right := by
  cases l <;> cases r <;> simp [MergeAt] at chosen ⊢; aesop

private theorem selectedEnd {l r : Option NativeColumn} (chosen : MergeAt l r .End) : l = none ∧ r = none := by
  cases l <;> cases r <;> simp_all [MergeAt]

private theorem merge_at_unique {left right : Option NativeColumn} {first second : columns.Merge}
    (p : MergeAt left right first) (q : MergeAt left right second) : first = second := by
  cases left <;> cases right <;> cases first <;> cases second <;> simp_all [MergeAt] <;> omega

def selectedMerge : columns.JoinAction → columns.Merge
  | .Left column => .Left column
  | .Right column => .Right column
  | .Shared column other => .Shared column other
  | .LeftConstraint _ | .RightConstraint _ | .Done => .End

/-- Each native positional selection retains the original exact merge
decision required by the scoped draft's zipper proof. -/
theorem selection_has_merge {left right : List NativeColumn} {c d : List Usize}
    {before after : Position} {action : columns.JoinAction}
    (known : ChoiceAt left right c d before after action) :
    columns.merge left[before.left_column.val]? right[before.right_column.val]? =
      .ok (selectedMerge action) := by
  have represents : MergeAt left[before.left_column.val]? right[before.right_column.val]?
      (selectedMerge action) := by
    cases action with
    | Left column | Right column | Shared column other => exact known.1
    | LeftConstraint term | RightConstraint term | Done =>
      obtain ⟨l, r, _⟩ := known
      simp [l, r, selectedMerge, MergeAt]
  obtain ⟨actual, executed, certified⟩ :=
    result_exact (merge_spec left[before.left_column.val]? right[before.right_column.val]?)
  rw [executed, merge_at_unique certified represents]

theorem read_at_spec {A : Type} (copy : core.marker.Copy A) (items : Slice A) (index : Usize) :
    columns.read_at copy items index ⦃ found => found = items.val[index.val]? ⦄ := by
  rw [columns.read_at]
  split
  · have inside : index.val < items.val.length := by scalar_tac
    step with Slice.index_usize_spec items index inside as ⟨value, selected⟩
    rw [List.getElem?_eq_getElem inside, selected]
  · exact (WP.spec_ok _).mpr (List.getElem?_eq_none (by scalar_tac)).symm

theorem select_join_spec (left right : Slice NativeColumn) (c d : Slice Usize) (before : Position) :
    columns.select_join left right c d before ⦃ action after =>
      ChoiceAt left.val right.val c.val d.val before after action ⦄ := by
  rw [columns.select_join]
  step with read_at_spec _ left before.left_column as ⟨lhs, l⟩
  step with read_at_spec _ right before.right_column as ⟨rhs, r⟩
  subst lhs rhs
  step with merge_spec left.val[before.left_column.val]? right.val[before.right_column.val]?
    as ⟨choice, known⟩
  cases choice with
  | Left column =>
    have inside := (List.getElem?_eq_some_iff.mp (selectedLeft known)).1
    step with Usize.add_spec (x := before.left_column) (y := 1#usize) (by scalar_tac) as ⟨l, advanced⟩
    exact ⟨known, by simp [Advanced, advanced]⟩
  | Right column =>
    have inside := (List.getElem?_eq_some_iff.mp (selectedRight known)).1
    step with Usize.add_spec (x := before.right_column) (y := 1#usize) (by scalar_tac) as ⟨r, advanced⟩
    exact ⟨known, by simp [Advanced, advanced]⟩
  | Shared column other =>
    obtain ⟨l, next, r⟩ := selectedShared known
    have withinL := (List.getElem?_eq_some_iff.mp l).1
    have withinR := (List.getElem?_eq_some_iff.mp r).1
    step with Usize.add_spec (x := before.left_column) (y := 1#usize) (by scalar_tac) as ⟨liftL, advancedL⟩
    step with Usize.add_spec (x := before.right_column) (y := 1#usize) (by scalar_tac) as ⟨liftR, advancedR⟩
    exact ⟨known, by simp [Advanced, advancedL, advancedR]⟩
  | End =>
    obtain ⟨noLeft, noRight⟩ := selectedEnd known
    step with read_at_spec _ c before.left_constraint as ⟨found, read⟩
    subst found
    cases nextC : c.val[before.left_constraint.val]? with
    | some item =>
      have inside := (List.getElem?_eq_some_iff.mp nextC).1
      step with Usize.add_spec (x := before.left_constraint) (y := 1#usize) (by scalar_tac) as ⟨added, advanced⟩
      exact ⟨noLeft, noRight, nextC, by simp [Advanced, advanced]⟩
    | none =>
      step with read_at_spec _ d before.right_constraint as ⟨found, read⟩
      subst found
      cases nextD : d.val[before.right_constraint.val]? with
      | some item =>
        have inside := (List.getElem?_eq_some_iff.mp nextD).1
        step with Usize.add_spec (x := before.right_constraint) (y := 1#usize) (by scalar_tac) as ⟨added, advanced⟩
        exact ⟨noLeft, noRight, nextC, nextD, by simp [Advanced, advanced]⟩
      | none =>
        exact (WP.spec_ok _).mpr ⟨noLeft, noRight, nextC, nextD, rfl⟩

theorem choice_progress {left right : List NativeColumn} {c d : List Usize} {before after : Position}
    {action : columns.JoinAction} (bounded : InRange left.length right.length c.length d.length before)
    (chosen : ChoiceAt left right c d before after action) :
    InRange left.length right.length c.length d.length after ∧
      match action with
      | .Done => remaining left.length right.length c.length d.length before = 0
      | _ => remaining left.length right.length c.length d.length after <
          remaining left.length right.length c.length d.length before := by
  obtain ⟨pl, pr, pc, pd⟩ := bounded
  cases action with
  | Left column =>
    obtain ⟨selected, ml, mr, mc, md⟩ := chosen
    have inside := (List.getElem?_eq_some_iff.mp (selectedLeft selected)).1
    dsimp only [InRange, remaining]
    omega
  | Right column =>
    obtain ⟨selected, ml, mr, mc, md⟩ := chosen
    have inside := (List.getElem?_eq_some_iff.mp (selectedRight selected)).1
    dsimp only [InRange, remaining]
    omega
  | Shared column other =>
    obtain ⟨selected, ml, mr, mc, md⟩ := chosen
    obtain ⟨l, next, r⟩ := selectedShared selected
    have withinL := (List.getElem?_eq_some_iff.mp l).1
    have withinR := (List.getElem?_eq_some_iff.mp r).1
    dsimp only [InRange, remaining]
    omega
  | LeftConstraint term =>
    obtain ⟨_, _, selected, ml, mr, mc, md⟩ := chosen
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    dsimp only [InRange, remaining]
    omega
  | RightConstraint term =>
    obtain ⟨_, _, _, selected, ml, mr, mc, md⟩ := chosen
    have inside := (List.getElem?_eq_some_iff.mp selected).1
    dsimp only [InRange, remaining]
    omega
  | Done =>
    obtain ⟨l, r, p, q, rfl⟩ := chosen
    have allL := List.getElem?_eq_none_iff.mp l
    have allR := List.getElem?_eq_none_iff.mp r
    have allC := List.getElem?_eq_none_iff.mp p
    have allD := List.getElem?_eq_none_iff.mp q
    dsimp only [InRange, remaining]
    omega

inductive Selected (left right : Slice NativeColumn) (c d : Slice Usize) :
    Position → Nat → Position → Prop where
  | start (position : Position) : Selected left right c d position 0 position
  | advance {start prior after : Position} {count : Nat} {action : columns.JoinAction} :
      Selected left right c d start count prior →
      columns.select_join left right c d prior = .ok (action, after) →
      action ≠ .Done → Selected left right c d start (count + 1) after

theorem Selected.prepend {left right : Slice NativeColumn} {c d : Slice Usize} {before next after : Position}
    {count : Nat} {action : columns.JoinAction}
    (first : columns.select_join left right c d before = .ok (action, next)) (live : action ≠ .Done)
    (trace : Selected left right c d next count after) : Selected left right c d before (count + 1) after := by
  induction trace with
  | start => exact .advance (.start before) first live
  | advance _ upcoming remains ih => exact ih.advance upcoming remains

theorem select_finishes (left right : Slice NativeColumn) (c d : Slice Usize) (position : Position)
    (bounded : InRange left.val.length right.val.length c.val.length d.val.length position) :
    ∃ count after, Selected left right c d position count after ∧
      columns.select_join left right c d after = .ok (.Done, after) ∧
      count ≤ remaining left.val.length right.val.length c.val.length d.val.length position := by
  obtain ⟨⟨action, next⟩, ran, chosen⟩ := result_exact (select_join_spec left right c d position)
  obtain ⟨nextBound, work⟩ := choice_progress bounded chosen
  by_cases finished : action = .Done
  · subst action
    obtain ⟨_, _, _, _, same⟩ := chosen
    subst next
    exact ⟨0, position, .start position, ran, Nat.zero_le _⟩
  · have smaller : remaining left.val.length right.val.length c.val.length d.val.length next <
        remaining left.val.length right.val.length c.val.length d.val.length position := by
      cases action <;> first | exact (finished rfl).elim | exact work
    obtain ⟨count, after, later, complete, bound⟩ := select_finishes left right c d next nextBound
    exact ⟨count + 1, after, later.prepend ran finished, complete, by omega⟩
termination_by remaining left.val.length right.val.length c.val.length d.val.length position
decreasing_by exact smaller

end RwLogAnswers.JoinSelect
