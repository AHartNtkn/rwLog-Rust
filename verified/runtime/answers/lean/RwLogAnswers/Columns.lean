import RwlogAnswers.Funs

/-! Refinement of the actual Rust public-column transitions. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_answers

abbrev NativeColumn := Usize × Usize

def MergeAt : Option NativeColumn → Option NativeColumn → columns.Merge → Prop
  | none, none, .End => True
  | some l, none, .Left chosen => chosen = l
  | none, some r, .Right chosen => chosen = r
  | some l, some r, .Left chosen => chosen = l ∧ l.1.val < r.1.val
  | some l, some r, .Right chosen => chosen = r ∧ r.1.val < l.1.val
  | some l, some r, .Shared chosen term =>
    chosen = l ∧ term = r.2 ∧ l.1.val = r.1.val
  | _, _, _ => False

theorem merge_spec (left right : Option NativeColumn) :
    columns.merge left right ⦃ selected => MergeAt left right selected ⦄ := by
  cases left with
  | none =>
    cases right with
    | none => exact (WP.spec_ok _).mpr trivial
    | some r => exact (WP.spec_ok _).mpr rfl
  | some left =>
    cases right with
    | none => exact (WP.spec_ok _).mpr rfl
    | some right =>
      rcases left with ⟨l, lt⟩
      rcases right with ⟨r, rt⟩
      change (if l < r then ok (.Left (l, lt)) else
        if l = r then ok (.Shared (l, lt) rt) else ok (.Right (r, rt))) ⦃ selected =>
          MergeAt (some (l, lt)) (some (r, rt)) selected ⦄
      split
      · exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac⟩
      · split
        · exact (WP.spec_ok _).mpr ⟨rfl, rfl, by scalar_tac⟩
        · exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac⟩

def projectedSlot (slot count : Nat) : Option Nat :=
  if count ≤ slot then some (slot - count) else none

theorem hide_spec (slot count : Usize) :
    columns.hide slot count ⦃ target => target.map UScalar.val = projectedSlot slot.val count.val ⦄ := by
  rw [columns.hide]
  apply (WP.spec_ok _).mpr
  have result := Usize.checked_sub_bv_spec slot count
  cases h : Usize.checked_sub slot count with
  | none =>
    rw [h] at result
    simp [projectedSlot, Nat.not_le_of_gt result]
  | some n =>
    rw [h] at result
    simp [projectedSlot, result.1, result.2.1]

def routing (slot left right : Nat) : Option Nat :=
  if slot = 0 then some left else if slot = 1 then some right else none

theorem transport_spec (slot left right : Usize) :
    columns.transport slot left right ⦃ target => target.map UScalar.val = routing slot.val left.val right.val ⦄ := by
  rw [columns.transport]
  generalize slot.val = k
  rcases k with _ | _ | k <;> exact (WP.spec_ok _).mpr rfl

end RwLogAnswers
