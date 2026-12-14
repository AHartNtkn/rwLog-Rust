import RwLogVerified.ClosureIndex

/-! A successful insertion adds exactly one new tuple to the finite closure. -/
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

theorem insert_exact {store : closure.Store} {w : Nat} {i x y k : Usize}
    (hx : x.val < w) (hy : y.val < w) (address : k.val = key w i x y)
    (room : k.val < store.bits.val.length) :
    ∃ b next, store.insert k = .ok (b,next) ∧
      ((b = false ∧ next = store ∧ present w store i x y) ∨
       (b = true ∧ next.bits.val.length = store.bits.val.length ∧
        next.bits.val.count true = store.bits.val.count true + 1 ∧
        ∀ p a c, present w next p a c ↔ present w store p a c ∨ (p = i ∧ a = x ∧ c = y))) := by
  cases seen : store.bits.val[k.val] with
  | true =>
    refine ⟨false, store, ?_, .inl ⟨rfl, rfl, hx, hy, ?_⟩⟩
    · simp [closure.Store.insert, alloc.vec.Vec.index_usize, List.getElem?_eq_getElem room, seen]
    · rw [← address, List.getElem?_eq_getElem room, seen]
  | false =>
    refine ⟨true, ⟨store.bits.set k true⟩, ?_, .inr ⟨rfl, ?_, ?_, ?_⟩⟩
    · simp [closure.Store.insert, alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize,
        List.getElem?_eq_getElem room, seen]
    · simp
    · simp only [alloc.vec.Vec.set_val_eq, List.count_set room, seen]
      simp
    · intro p a c
      simp only [present, alloc.vec.Vec.set_val_eq, List.getElem?_set, room, ite_true]
      by_cases same : k.val = key w p a c
      · constructor
        · rintro ⟨ha, hc, _⟩
          exact .inr (key_injective ha hc hx hy (same.symm.trans address))
        · rintro (⟨ha, hc, _⟩ | ⟨rfl, rfl, rfl⟩)
          · exact ⟨ha, hc, by simp [same]⟩
          · exact ⟨hx, hy, by simp [same]⟩
      · simp only [same, ite_false]
        exact ⟨Or.inl, by
          rintro (stored | ⟨rfl, rfl, rfl⟩)
          · exact stored
          · exact (same address).elim⟩

end RwLogVerified.Closure
