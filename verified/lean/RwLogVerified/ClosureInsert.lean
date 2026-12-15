import RwLogVerified.ClosureIndex

/-! Distinct producer keys have distinct cell addresses. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std Result rwlog_driver

private theorem digit_injective {w i x j y : Nat} (hx : x < w) (hy : y < w)
    (eq : i * w + x = j * w + y) : i = j ∧ x = y := by
  have digit := congrArg (· % w) eq
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at digit
  subst y
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel eq), rfl⟩

theorem key_injective {w : Nat} {i x y p a c : Usize}
    (hx : x.val < w) (hy : y.val < w) (ha : a.val < w) (hc : c.val < w)
    (eq : key w i x y = key w p a c) : i = p ∧ x = a ∧ y = c := by
  obtain ⟨prefixEq, lastEq⟩ := digit_injective hy hc eq
  obtain ⟨nodeEq, firstEq⟩ := digit_injective hx ha prefixEq
  exact ⟨UScalar.eq_of_val_eq nodeEq, UScalar.eq_of_val_eq firstEq, UScalar.eq_of_val_eq lastEq⟩

end RwLogVerified.Closure
