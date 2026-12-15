import RwLogVerified.ClosureIndex

/-! Bounds and logical meaning of the extracted closure table reads. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver
open alloc.vec (Vec)

private theorem returned {α : Type} {op : Result α} {P : α → Prop} (spec : WP.spec op P) :
    ∃ a, op = .ok a ∧ P a := by
  induction op using Result.cases with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp spec⟩
  | vis _ _ | div => simp at spec

theorem row_bound {i x w n : Nat} (node : i < n) (column : x < w) :
    i * w + x < n * w := by
  calc
    i * w + x < i * w + w := Nat.add_lt_add_left column _
    _ = (i + 1) * w := (Nat.succ_mul _ _).symm
    _ ≤ n * w := Nat.mul_le_mul_right _ node

/-- No intermediate address computation can overflow for an in-range bit. -/
theorem address_exact {w i x y : Usize} (positive : 0 < w.val)
    (inside : key w.val i x y < Usize.max) :
    ∃ a b c k : Usize, i * w = Result.ok a ∧ a + x = Result.ok b ∧ b * w = Result.ok c ∧
      c + y = Result.ok k ∧ k.val = key w.val i x y := by
  rw [← UScalar.max_USize_eq] at inside
  have small := Nat.le_mul_of_pos_right (i.val * w.val + x.val) positive
  unfold key at inside
  obtain ⟨a, ra, ha⟩ := returned (UScalar.mul_spec (x := i) (y := w) (by omega))
  obtain ⟨b, rb, hb⟩ := returned (UScalar.add_spec (x := a) (y := x) (by omega))
  rw [ha] at hb
  obtain ⟨c, rc, hc⟩ := returned (UScalar.mul_spec (x := b) (y := w) (by rw [hb]; omega))
  rw [hb] at hc
  obtain ⟨d, rd, hd⟩ := returned (UScalar.add_spec (x := c) (y := y) (by omega))
  rw [hc] at hd
  exact ⟨a, b, c, d, ra, rb, rc, rd, hd⟩

private theorem index_exact {bits : Vec Bool} {w i x y : Usize}
    (positive : 0 < w.val) (inside : key w.val i x y < bits.val.length) :
    ∃ hit, Std.bind (i * w) (fun a =>
      Std.bind (a + x) (fun b =>
      Std.bind (b * w) (fun c =>
      Std.bind (c + y) (fun d =>
      Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) bits d)))) = .ok hit ∧
        (hit = true ↔ bits.val[key w.val i x y]? = some true) := by
  obtain ⟨a, b, c, d, ra, rb, rc, rd, hd⟩ := address_exact positive (inside.trans_le (Vec.len_ineq bits))
  have bound : d.val < bits.val.length := by rw [hd]; exact inside
  obtain ⟨hit, read, atBit⟩ := returned (Vec.index_usize_spec bits d bound)
  refine ⟨hit, ?_, ?_⟩
  · simp only [ra, rb, rc, rd, bind_ok]
    exact read
  · rw [← hd, List.getElem?_eq_getElem bound, atBit, Option.some.injEq]

theorem has_exact {store : closure.Store} {w : Usize} {n : Nat}
    (size : store.bits.val.length = n * w.val * w.val) (i x y : Usize) :
    ∃ hit, store.has w i x y = .ok hit ∧ (hit = true ↔ present w.val store i x y) := by
  unfold closure.Store.has present
  by_cases hx : x ≥ w
  · exact ⟨false, by rw [ite_eq_left hx], by simp [(not_lt_of_ge ((UScalar.le_equiv _ _).mp hx))]⟩
  by_cases hy : y ≥ w
  · exact ⟨false, by rw [ite_eq_right hx, ite_eq_left hy], by simp [not_lt_of_ge ((UScalar.le_equiv _ _).mp hy)]⟩
  have xIn := (UScalar.lt_equiv _ _).mp (lt_of_not_ge hx)
  have yIn := (UScalar.lt_equiv _ _).mp (lt_of_not_ge hy)
  have positive : 0 < w.val := Nat.zero_lt_of_lt xIn
  have nonzero : w ≠ 0#usize := by scalar_tac
  obtain ⟨a, divA, ha⟩ := UScalar.div_spec store.bits.len (y := w) positive.ne'
  obtain ⟨b, divB, hb⟩ := UScalar.div_spec a (y := w) positive.ne'
  rw [ha, Vec.len_val, Vec.length, size, Nat.mul_div_cancel _ positive, Nat.mul_div_cancel _ positive] at hb
  simp only [ite_eq_right hx, ite_eq_right hy, ite_eq_right nonzero, divA, divB, bind_ok, xIn, yIn, true_and]
  split
  next out =>
    have outside : n ≤ i.val := hb ▸ (UScalar.le_equiv _ _).mp out
    have missing : store.bits.val.length ≤ key w.val i x y := by
      rw [size, key]
      exact le_trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ outside).trans
        (Nat.le_add_right _ _))) (Nat.le_add_right _ _)
    exact ⟨false, rfl, by simp [List.getElem?_eq_none missing]⟩
  next entered =>
    have node : i.val < n := hb ▸ (UScalar.lt_equiv _ _).mp (lt_of_not_ge entered)
    exact index_exact positive (by rw [size]; exact row_bound (row_bound node xIn) yIn)

private def Matches (op : Result Bool) (p : Prop) := ∃ hit, op = .ok hit ∧ (hit = true ↔ p)

private theorem matches_ok (b : Bool) (p : Prop) : Matches (.ok b) p ↔ (b = true ↔ p) := by
  unfold Matches
  exact ⟨fun ⟨_, eq, h⟩ => Result.ok_injective eq ▸ h, fun h => ⟨_, rfl, h⟩⟩

theorem marked_exact (flags : Vec Bool) (i : Usize) :
    ∃ hit, closure.marked flags.deref i = .ok hit ∧ (hit = true ↔ flags.val[i.val]? = some true) := by
  simp only [closure.marked, StorageRead.read_vec, bind_ok]
  cases flags.val[i.val]? <;> simp

theorem admissible_exact (input : machine.Input) (record : RelationalSource.Record) :
    ∃ yes, closure.admissible input.term_ground.deref record = .ok yes ∧ (yes = true ↔ admissible input record) := by
  obtain ⟨op, a, b, first, last⟩ := record
  obtain ⟨l, lr, lhs⟩ := marked_exact input.term_ground a
  obtain ⟨r, rr, rhs⟩ := marked_exact input.term_ground b
  change Matches (closure.admissible input.term_ground.deref _) (admissible input _)
  by_cases code : op = 1#u8
  · subst op
    by_cases same : first = last <;> cases l <;>
      simp [closure.admissible, admissible, lr, rr, ← lhs, ← rhs, same, matches_ok]
  · have ne : op.val ≠ 1 := fun eq => code (UScalar.eq_of_val_eq eq)
    simp [closure.admissible, admissible, ne, code, matches_ok]

end RwLogVerified.Closure
