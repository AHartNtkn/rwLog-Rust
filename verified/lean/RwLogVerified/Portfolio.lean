import RwLogVerified.Store
import RwLog.Optimized.Portfolio

/-! The extracted selector implements every representable dyadic slot,
including the largest machine word. -/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core RwLog.Optimized.Portfolio

private theorem select_bounds (slot : Nat) :
    (select slot).1 + 1 = (select slot).2 ∧ (select slot).2 ≤ slot + 1 := by
  induction slot using Nat.strong_induction_on with
  | h slot ih =>
    by_cases he : slot % 2 = 0
    · rw [show slot = 2 * (slot / 2) by omega, select_even]
      exact ⟨rfl, Nat.le_add_left 1 _⟩
    · obtain ⟨howner, hchecks⟩ := ih (slot / 2) (by omega)
      rw [show slot = 2 * (slot / 2) + 1 by omega, select_odd]
      exact ⟨by simp [← howner], by dsimp only; omega⟩

theorem portfolio_select_spec (slot : Usize) :
    portfolio.select slot ⦃ result => (result.1.val, result.2.val) = select slot.val ⦄ := by
  generalize hslot : slot.val = n
  induction n using Nat.strong_induction_on generalizing slot with
  | h n ih =>
    rw [portfolio.select]
    step as ⟨rem, hrem⟩
    split
    · rename_i hzero
      rw [WP.spec_ok, ← hslot]
      have he : slot.val % 2 = 0 := by scalar_tac
      conv_rhs => rw [show slot.val = 2 * (slot.val / 2) by omega, select_even]
      rfl
    · rename_i hnonzero
      have he : slot.val % 2 ≠ 0 := by scalar_tac
      step with Usize.div_spec slot (y := 2#usize) (by scalar_tac) as ⟨half, hhalf⟩
      have hhalfLt : half.val < n := by scalar_tac
      step with ih half.val hhalfLt half rfl as ⟨policy, checks, hresult⟩
      have hb := select_bounds half.val
      rw [← hresult] at hb
      have hmax := usize_max_ge
      have hr : checks.val + 1 ≤ Usize.max := by scalar_tac
      have hp : policy.val + 1 ≤ Usize.max := by scalar_tac
      step with Usize.add_spec (x := policy) (y := 1#usize) (by scalar_tac) as ⟨owner, howner⟩
      step with Usize.add_spec (x := checks) (y := 1#usize) (by scalar_tac) as ⟨work, hwork⟩
      rw [← hslot]
      have hodd : slot.val = 2 * half.val + 1 := by scalar_tac
      conv_rhs => rw [hodd, select_odd, ← hresult]
      exact Prod.ext howner hwork

theorem portfolio_reserved_spec (slot : Usize) (policy visit : Nat)
    (h : slot.val = reserved policy visit) :
    portfolio.select slot ⦃ result => result.1.val = policy ∧ result.2.val = policy + 1 ⦄ := by
  refine WP.spec_mono (portfolio_select_spec slot) ?_
  intro result heq
  rw [h, select_reserved] at heq
  exact Prod.mk.inj heq

end RwLogVerified
