import RwLogVerified.FailureServiceModel
import RwLogVerified.FailureConflict

/-!
# Checked optional branch skipping in one table entry

The scanner tests only the two captured public atoms before taking the
covered branch. Other rows continue to the ordinary private-key check.
-/

open Aeneas Aeneas.Std Result RwLog rwlog_core alloc.vec

set_option maxRecDepth 2048

namespace RwLogVerified.FailureService

open RwLog.Optimized.FailureReplay
open FailureSession (Pins pins)
open FailureReplay (EntryAt SlotsAt)

def Permits (entries : List (Entry 2 U32)) (grade : Nat) (exclude : Option Pins) : Prop :=
  ∀ mask, exclude = some mask → Admissible entries grade (pins mask)

def Covered (exclude : Option Pins) (pair : Pair) : Prop :=
  ∃ mask, exclude = some mask ∧ Mask.Accepts (pins mask) (valuesOf pair)

def Free (exclude : Option Pins) : Prop :=
  ∃ mask, exclude = some mask ∧ pins mask 0 = none ∧ pins mask 1 = none

theorem Free.unknown {exclude : Option Pins} (h : Free exclude) :
    ∃ mask, exclude = some mask ∧ ∀ v, Mask.Accepts (pins mask) v := by
  obtain ⟨mask, he, hL, hR⟩ := h
  refine ⟨mask, he, ?_⟩
  intro v i atom hpin
  fin_cases i
  · change pins mask 0 = some atom at hpin
    rw [hL] at hpin
    contradiction
  · change pins mask 1 = some atom at hpin
    rw [hR] at hpin
    contradiction

def AcceptsValue (premise : Option U32) (value : U32) : Prop :=
  ∀ atom, premise = some atom → value = atom

private theorem accepts_pair (mask : Pins) (left right : U32) :
    Mask.Accepts (pins mask) (valuesOf (left, right)) ↔
      AcceptsValue (pins mask 0) left ∧ AcceptsValue (pins mask 1) right := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨hl, hr⟩ i
    fin_cases i
    · exact hl
    · exact hr

private theorem covers_value_spec (premise : Option U32) (value : U32) :
    failure_service.covers_value premise value ⦃ out => out = true ↔ AcceptsValue premise value ⦄ := by
  cases premise <;> simp [failure_service.covers_value, AcceptsValue, eq_comm]

private theorem pin_input_spec (mask : Pins) :
    Array.index_usize mask 0#usize ⦃ out => out = pins mask 0 ⦄ :=
  Array.index_usize_spec mask 0#usize (by have := mask.property; scalar_tac)

private theorem pin_output_spec (mask : Pins) :
    Array.index_usize mask 1#usize ⦃ out => out = pins mask 1 ⦄ :=
  Array.index_usize_spec mask 1#usize (by have := mask.property; scalar_tac)

private theorem covered_spec (exclude : Option Pins) (left right : U32) :
    failure_service.covered exclude left right ⦃ out => out = true ↔ Covered exclude (left, right) ⦄ := by
  unfold failure_service.covered
  cases exclude with
  | none => simp [WP.spec_ok, Covered]
  | some mask =>
    step with pin_input_spec mask as ⟨input, hi⟩
    step with pin_output_spec mask as ⟨output, ho⟩
    step with covers_value_spec input left as ⟨bit, hb⟩
    cases bit with
    | false =>
      simp only [Bool.false_eq_true, false_iff] at hb
      have hnot : ¬ AcceptsValue (pins mask 0) left := hi ▸ hb
      simp [WP.spec_ok, Covered, accepts_pair, hnot]
    | true =>
      simp only [ite_true]
      refine WP.spec_mono (covers_value_spec output right) ?_
      intro value h
      have hyes : AcceptsValue (pins mask 0) left := hi ▸ hb.mp rfl
      simpa [Covered, accepts_pair, hyes, ← ho] using h

theorem unconditional_spec (exclude : Option Pins) :
    failure_service.unconditional exclude ⦃ out => out = true ↔ Free exclude ⦄ := by
  unfold failure_service.unconditional
  cases exclude with
  | none => simp [WP.spec_ok, Free]
  | some mask =>
    step with pin_input_spec mask as ⟨input, hi⟩
    step with pin_output_spec mask as ⟨output, ho⟩
    rw [hi, ho]
    cases h : pins mask 0 <;> simp [Free, h]

private theorem vec_slot_spec {α : Type} {n : Nat} (vec : Vec α) (values : Fin n → α)
    (h : SlotsAt vec.deref values) (i : Usize) (hi : i.val < n) :
    vec.index_usize i ⦃ out => out = values ⟨i.val, hi⟩ ⦄ := by
  have hlen : vec.val.length = n := by simpa [Vec.deref] using h.length
  have hbound : i.val < vec.val.length := hlen.symm ▸ hi
  refine WP.spec_mono (Vec.index_usize_spec vec i hbound) ?_
  intro out he
  rw [he]
  simpa only [Vec.deref, Slice.from_val] using h.value ⟨i.val, hi⟩

def RowAt (grade : Usize) (exclude : Option Pins) (row : Entry 2 U32) : failure_service.Row → Prop
  | .Empty => rowAnswer grade.val row = none
  | .Covered => rowAnswer grade.val row = none ∧ ∃ pair, Covered exclude pair
  | .Pair pair => rowAnswer grade.val row = some pair
  | .Unsupported => False

/-- The native projected row refines exactly the ordinary local result.
A covered row certifies that its candidate assignment is excluded. -/
theorem read_row_spec (raw : failure_replay.Entry) (row : Entry 2 U32) (hview : EntryAt raw row)
    (grade : Usize) (exclude : Option Pins) {entries : List (Entry 2 U32)} (hm : row ∈ entries)
    (hshape : Atomic row) (hskip : Permits entries grade.val exclude) :
    failure_service.read_row raw grade exclude ⦃ RowAt grade exclude row ⦄ := by
  cases hshape with
  | marker =>
    cases hview
    exact (WP.spec_ok _).mpr rfl
  | candidate x a b y =>
    cases hview with
    | @candidate cand view hc =>
      unfold failure_service.read_row
      dsimp only
      split
      · rename_i hg
        simp [WP.spec_ok, RowAt, rowAnswer_atomic, show grade.val < 2 by scalar_tac]
      · rename_i hg
        have hgrade : ¬ grade.val < 2 := by scalar_tac
        have hbl : cand.left.bindings.len = 2#usize := by
          have h : cand.left.bindings.val.length = 2 := by simpa [Vec.deref, atomic] using hc.left.bindings.length
          scalar_tac
        have hbr : cand.right.bindings.len = 2#usize := by
          have h : cand.right.bindings.val.length = 2 := by simpa [Vec.deref, atomic] using hc.right.bindings.length
          scalar_tac
        have hjl : cand.left.join_values.len = 1#usize := by
          have h : cand.left.join_values.val.length = 1 := by simpa [Vec.deref, atomic] using hc.left.joinValues.length
          scalar_tac
        have hjr : cand.right.join_values.len = 1#usize := by
          have h : cand.right.join_values.val.length = 1 := by simpa [Vec.deref, atomic] using hc.right.joinValues.length
          scalar_tac
        simp only [hbl, hbr, bne_self_eq_false, Bool.false_eq_true, ite_false]
        step with vec_slot_spec cand.left.bindings _ hc.left.bindings 0#usize (by decide)
          as ⟨left, hl⟩
        have hx : left = some x := hl
        rw [hx]
        step with vec_slot_spec cand.right.bindings _ hc.right.bindings 1#usize (by decide)
          as ⟨right, hr⟩
        have hy : right = some y := hr
        rw [hy]
        step with covered_spec exclude x y as ⟨bit, hbit⟩
        cases bit with
        | true =>
          have hcovered := hbit.mp rfl
          obtain ⟨mask, he, haccept⟩ := hcovered
          have hno := excluded_row_empty (hskip mask he) hm (.candidate x a b y) haccept
          have hp : rowAnswer grade.val (.candidate (atomic x a b y)) = none := by
            rw [rowAnswer_atomic, ite_eq_right hgrade]
            split
            · have hh : rowAnswer grade.val (.candidate (atomic x a b y)) = some (x, y) := by
                rw [rowAnswer_atomic, ite_eq_right hgrade, ite_eq_left ‹a = b›]
              exact (hno hh).elim
            · rfl
          exact (WP.spec_ok _).mpr ⟨hp, (x, y), mask, he, haccept⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, hjl, hjr, bne_self_eq_false]
          step with vec_slot_spec cand.left.join_values _ hc.left.joinValues 0#usize (by simp [atomic])
            as ⟨leftKey, hleft⟩
          step with vec_slot_spec cand.right.join_values _ hc.right.joinValues 0#usize (by simp [atomic])
            as ⟨rightKey, hright⟩
          have hka : leftKey = a := hleft
          have hkb : rightKey = b := hright
          rw [hka, hkb]
          split <;> simp_all [RowAt, WP.spec_ok, rowAnswer_atomic]

end RwLogVerified.FailureService
