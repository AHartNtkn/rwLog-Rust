import RwLogVerified.SynthesisPoint
import RwLogVerified.SynthesisIndex.Entry

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog

namespace RwLogVerified.SynthesisWitness

open SynthesisIndex (Token)

def tokenCost : Token → Nat
  | .Atom .Zero | .Atom .Argument => 1
  | .Atom (.Environment slot) => 4 + slot.val
  | .Add => 3

def cost (tokens : List Token) : Nat :=
  (tokens.map tokenCost).sum

@[simp] theorem cost_nil : cost [] = 0 := rfl

@[simp] theorem cost_cons (token : Token) (tokens : List Token) :
    cost (token :: tokens) = tokenCost token + cost tokens := rfl

@[simp] theorem cost_append (a b : List Token) :
    cost (a ++ b) = cost a + cost b := by simp [cost]

theorem usize_fits_u128 (n : Usize) : n.val ≤ UScalar.max .U128 := by
  have h := usize_le_u64
  scalar_tac

theorem room_spec (arena : store.Store) (allowance : Usize) :
    synthesis_witness.room arena allowance ⦃ room => room = true ↔ Room arena allowance.val ⦄ := by
  simpa only [synthesis_witness.room, synthesis_witness.MAX_TICKS, synthesis_point.room,
    synthesis_point.MAX_TICKS] using SynthesisPoint.room_spec arena allowance

theorem token_cost_spec (token : Token) :
    synthesis_witness.token_cost token ⦃ amount => amount.val = tokenCost token ⦄ := by
  unfold synthesis_witness.token_cost
  cases token with
  | Add => exact (WP.spec_ok _).mpr rfl
  | Atom raw =>
    cases raw with
    | Zero => exact (WP.spec_ok _).mpr rfl
    | Argument => exact (WP.spec_ok _).mpr rfl
    | Environment slot =>
      step with UScalar.cast_inBounds_spec .U128 slot (usize_fits_u128 slot) as ⟨value, hvalue⟩
      have hwide : slot.val ≤ U64.max := by
        have := usize_le_u64
        scalar_tac
      step with U128.add_spec (x := 4#u128) (y := value) (by scalar_tac) as ⟨amount, hamount⟩
      simpa only [tokenCost, hvalue] using hamount

private theorem reserve_loop_spec (fuel : Usize) (tokens : Slice Token) :
    synthesis_witness.reserve_loop fuel tokens 0#usize ⦃ out =>
      out = true ↔ cost tokens.val ≤ fuel.val ⦄ := by
  unfold synthesis_witness.reserve_loop
  apply loop.spec_decr_nat (fun (state : Usize × Usize) => tokens.val.length - state.2.val)
    (fun (state : Usize × Usize) => (cost (tokens.val.drop state.2.val) ≤ state.1.val ↔ cost tokens.val ≤ fuel.val))
  · rintro ⟨remaining, position⟩ hinv
    unfold synthesis_witness.reserve_loop.body
    dsimp only at hinv ⊢
    split
    · have hi : position.val < tokens.val.length := by scalar_tac
      step with Slice.index_usize_spec tokens position hi as ⟨token, htoken⟩
      step with token_cost_spec token as ⟨needed, hneeded⟩
      step with UScalar.cast_inBounds_spec .U128 remaining (usize_fits_u128 remaining) as ⟨wide, hwide⟩
      have hc : cost (tokens.val.drop position.val) =
          needed.val + cost (tokens.val.drop (position.val + 1)) := by
        rw [List.drop_eq_getElem_cons hi, cost_cons, hneeded, htoken]
      split
      · have hno : ¬cost (tokens.val.drop position.val) ≤ remaining.val := by scalar_tac
        rw [WP.spec_ok]
        simp only [Bool.false_eq_true, false_iff]
        exact fun hall => hno (hinv.mpr hall)
      · have hfit : needed.val ≤ UScalar.max .Usize := by scalar_tac
        step with UScalar.cast_inBounds_spec .Usize needed hfit as ⟨spent, hspent⟩
        step with Usize.sub_spec (x := remaining) (y := spent) (by scalar_tac) as ⟨less, hless, _⟩
        have hlen : tokens.val.length ≤ Usize.max := tokens.property
        step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        refine ⟨?_, by omega⟩
        rw [← hinv, hc]
        scalar_tac
    · have hi : tokens.val.length ≤ position.val := by scalar_tac
      rw [WP.spec_ok]
      simp only [true_iff]
      exact hinv.mp (by rw [List.drop_eq_nil_of_le hi, cost_nil]; exact Nat.zero_le _)
  · rfl

theorem reserve_spec (fuel : Usize) (tokens : Slice Token) :
    synthesis_witness.reserve fuel tokens ⦃ out => out = true ↔ cost tokens.val ≤ fuel.val ⦄ := by
  exact reserve_loop_spec fuel tokens

end RwLogVerified.SynthesisWitness
