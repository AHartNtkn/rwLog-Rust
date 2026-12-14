import RwLogVerified.ClosureTick

/-! Decoding the mixed-radix scan cursor of the finite closure table. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std rwlog_certificate rwlog_driver closure

private theorem split_digit {n w : Usize} {limit : Nat}
    (positive : 0 < w.val) (within : n.val < limit * w.val) :
    ∃ q r : Usize, n / w = Result.ok q ∧ n % w = Result.ok r ∧
      q.val < limit ∧ r.val < w.val ∧ n.val = q.val * w.val + r.val := by
  obtain ⟨q, divide, quotient⟩ := Gate.result_witness (Usize.div_spec n (y := w) positive.ne')
  obtain ⟨r, modulo, remainder⟩ := Gate.result_witness (Usize.rem_spec n (y := w) positive.ne')
  refine ⟨q, r, divide, modulo, ?_, ?_, ?_⟩
  · rw [quotient]
    exact (Nat.div_lt_iff_lt_mul positive).mpr within
  · rw [remainder]
    exact Nat.mod_lt _ positive
  · rw [quotient, remainder, Nat.mul_comm, Nat.div_add_mod]

/-- The three remainders are valid term slots. The remaining quotient
selects an instruction, and the intermediate key addresses exactly its pair. -/
theorem decode_cursor {input : machine.Input} {s : Tables} {w : Usize}
    (fits : Fits input) (bounds : Bounds input s) (widthAt : w.val = width input) :
    ∃ (k ix i x y m : Usize),
      s.next / w = Result.ok k ∧ k / w = Result.ok ix ∧ ix / w = Result.ok i ∧
      ix % w = Result.ok x ∧ k % w = Result.ok y ∧ s.next % w = Result.ok m ∧
      k.val = key (width input) i x y ∧ At input s i x y m := by
  have positive : 0 < w.val := by rw [widthAt]; exact Nat.succ_pos _
  have within := bounds.cursor fits
  rw [period, capacity, ← widthAt] at within
  obtain ⟨k, m, divK, modM, keyBound, middle, slot⟩ := split_digit positive within
  obtain ⟨ix, y, divIX, modY, ixBound, right, pair⟩ := split_digit positive keyBound
  obtain ⟨i, x, divI, modX, node, left, first⟩ := split_digit positive ixBound
  have address : k.val = key (width input) i x y := by rw [key, ← widthAt, ← first, ← pair]
  refine ⟨k, ix, i, x, y, m, divK, divIX, divI, modX, modY, modM, address, node, ?_, ?_, ?_, ?_⟩
  · rwa [← widthAt]
  · rwa [← widthAt]
  · rwa [← widthAt]
  · rw [position, ← address, ← widthAt, ← slot]

end RwLogVerified.Closure
