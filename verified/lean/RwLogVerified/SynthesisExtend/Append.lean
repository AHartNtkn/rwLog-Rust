import RwLogVerified.SynthesisResume

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisExtend

/-- The finishing copy walks just the newly evaluated values. Each iteration
reads one suffix coordinate and appends it to the existing prefix. -/
theorem append_values_spec (earlier : Vec U128) (additional : Slice U128)
    (hroom : earlier.val.length + additional.val.length ≤ Usize.max) :
    synthesis_extend.append_values earlier additional ⦃ out =>
      out.val = earlier.val ++ additional.val ⦄ := by
  unfold synthesis_extend.append_values synthesis_extend.append_values_loop
  apply loop.spec_decr_nat (fun (acc : Vec U128 × Usize) => additional.val.length - acc.2.val)
    (fun (acc : Vec U128 × Usize) =>
      acc.1.val ++ additional.val.drop acc.2.val = earlier.val ++ additional.val)
  · rintro ⟨acc, position⟩ hacc
    unfold synthesis_extend.append_values_loop.body
    dsimp only at hacc ⊢
    split
    · have hi : position.val < additional.val.length := by scalar_tac
      have hl := congrArg List.length hacc
      simp only [List.length_append, List.length_drop] at hl
      have hpush : acc.val.length < Usize.max := by omega
      have hlen : additional.val.length ≤ Usize.max := additional.property
      step with Slice.index_usize_spec additional position hi as ⟨value, hvalue⟩
      step with Vec.push_spec acc value hpush as ⟨appended, happended⟩
      step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      refine ⟨?_, by omega⟩
      rw [happended, hnext, hvalue, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi]
      exact hacc
    · have hi : additional.val.length ≤ position.val := by scalar_tac
      rw [WP.spec_ok]
      simpa only [List.drop_eq_nil_of_le hi, List.append_nil] using hacc
  · rfl

end RwLogVerified.SynthesisExtend
