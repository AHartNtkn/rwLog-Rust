import RwlogCore.Funs
import RwLogVerified.CanonicalMap.Limits

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog

namespace RwLogVerified.SynthesisPoint

open RwLogVerified.CanonicalMap (maxTicks)

def environmentCost (environment : List U128) : Nat :=
  (environment.map fun n => n.val + 1).sum

def totalCost (argument result : U128) (environment : List U128) : Nat :=
  11 + argument.val + result.val + environmentCost environment

theorem max_ticks_spec : synthesis_point.MAX_TICKS ⦃ out => out.val = maxTicks ⦄ := by
  simpa only [synthesis_point.MAX_TICKS, canonical_map.MAX_TICKS] using CanonicalMap.max_ticks_spec

private theorem room_iff (arena : store.Store) (fuel : Nat) :
    Room arena fuel ↔ arena.ticks.val + fuel ≤ maxTicks := by
  have := usize_max_ge
  unfold Room maxTicks
  omega

private theorem usize_fits_u64 (n : Usize) : n.val ≤ UScalar.max .U64 := by
  have h := usize_le_u64
  scalar_tac

private theorem usize_fits_u128 (n : Usize) : n.val ≤ UScalar.max .U128 := by
  have h := usize_le_u64
  scalar_tac

theorem room_spec (arena : store.Store) (allowance : Usize) :
    synthesis_point.room arena allowance ⦃ room => room = true ↔ Room arena allowance.val ⦄ := by
  unfold synthesis_point.room
  rw [store.Store.impl.ticks]
  simp only [bind_ok]
  step with max_ticks_spec as ⟨cap, hcap⟩
  split
  · rename_i hlarge
    rw [WP.spec_ok, room_iff]
    simp only [Bool.false_eq_true, false_iff]
    scalar_tac
  · rename_i hsmall
    step with UScalar.cast_inBounds_spec .U64 allowance (usize_fits_u64 allowance) as ⟨fuel, hf⟩
    step with U64.sub_spec (x := cap) (y := arena.ticks) (by scalar_tac) as ⟨available, ha⟩
    rw [room_iff]
    scalar_tac

def TakeCheck (fuel : Usize) (needed : U128) (b : Bool) (rest : Usize) : Prop :=
  (b = true ↔ needed.val ≤ fuel.val) ∧ (b = true → rest.val + needed.val = fuel.val)

theorem take_spec (fuel : Usize) (needed : U128) :
    synthesis_point.take fuel needed ⦃ b rest => TakeCheck fuel needed b rest ⦄ := by
  unfold synthesis_point.take
  step with UScalar.cast_inBounds_spec .U128 fuel (usize_fits_u128 fuel) as ⟨wide, hw⟩
  split
  · rename_i hgt
    rw [WP.spec_ok]
    refine ⟨?_, by simp⟩
    simp only [Bool.false_eq_true, false_iff]
    scalar_tac
  · rename_i hle
    have hfit : needed.val ≤ UScalar.max .Usize := by scalar_tac
    step with UScalar.cast_inBounds_spec .Usize needed hfit as ⟨amount, ha⟩
    step with Usize.sub_spec (x := fuel) (y := amount) (by scalar_tac) as ⟨rest, hr⟩
    have hs : rest.val + needed.val = fuel.val := by scalar_tac
    have hb : needed.val ≤ fuel.val := by scalar_tac
    exact ⟨⟨fun _ => hb, fun _ => rfl⟩, fun _ => hs⟩

private theorem reserve_loop_spec (fuel : Usize) (environment : Slice U128) :
    synthesis_point.reserve_loop fuel environment 0#usize ⦃ b =>
      b = true ↔ environmentCost environment.val ≤ fuel.val ⦄ := by
  unfold synthesis_point.reserve_loop
  apply loop.spec_decr_nat (fun (s : Usize × Usize) => environment.val.length - s.2.val)
    (fun s => s.2.val ≤ environment.val.length ∧
      (environmentCost (environment.val.drop s.2.val) ≤ s.1.val ↔ environmentCost environment.val ≤ fuel.val))
  · rintro ⟨remaining, position⟩ ⟨hpos, hcost⟩
    unfold synthesis_point.reserve_loop.body
    dsimp only at hpos hcost ⊢
    split
    · rename_i hlt
      have hi : position.val < environment.val.length := by scalar_tac
      step with Slice.index_usize_spec environment position hi as ⟨item, hitem⟩
      have hdrop : environmentCost (environment.val.drop position.val) =
          item.val + 1 + environmentCost (environment.val.drop (position.val + 1)) := by
        rw [List.drop_eq_getElem_cons hi, ← hitem]
        rfl
      step with take_spec remaining item as ⟨b, left, hc⟩
      split
      · rename_i ht
        have hvalue := hc.2 ht
        step with take_spec left 1#u128 as ⟨b', rest, hc'⟩
        split
        · rename_i ht'
          have hunit : rest.val + 1 = left.val := by simpa using hc'.2 ht'
          step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
          have hnext : next.val = position.val + 1 := by scalar_tac
          have hnextBound : next.val ≤ environment.val.length := by omega
          have hdecr : environment.val.length - next.val < environment.val.length - position.val := by omega
          refine ⟨hnextBound, ?_, hdecr⟩
          rw [hnext, ← hcost, hdrop]
          omega
        · rename_i hf
          have hsmall : left.val < 1 := by
            have h := fun h => hf (hc'.1.mpr h)
            scalar_tac
          rw [WP.spec_ok]
          change false = true ↔ _
          simp only [Bool.false_eq_true, false_iff]
          rw [← hcost, hdrop]
          omega
      · rename_i hf
        have hsmall : remaining.val < item.val := Nat.lt_of_not_ge (fun h => hf (hc.1.mpr h))
        rw [WP.spec_ok]
        change false = true ↔ _
        simp only [Bool.false_eq_true, false_iff]
        rw [← hcost, hdrop]
        omega
    · rename_i hge
      have hend : position.val = environment.val.length := by scalar_tac
      rw [WP.spec_ok]
      change true = true ↔ _
      rw [← hcost, hend, List.drop_length]
      simp [environmentCost]
  · exact ⟨by simp, by simp⟩

theorem reserve_spec (fuel : Usize) (argument : U128) (environment : Slice U128) (result : U128) :
    synthesis_point.reserve fuel argument environment result ⦃ b =>
      b = true ↔ totalCost argument result environment.val ≤ fuel.val ⦄ := by
  unfold synthesis_point.reserve
  step with UScalar.cast_inBounds_spec .U128 synthesis_point.FIXED_TICKS (usize_fits_u128 _) as ⟨fixed, hfixed⟩
  have hf : fixed.val = 11 := by rw [hfixed, synthesis_point.FIXED_TICKS]; rfl
  step with take_spec fuel fixed as ⟨b, afterFixed, hfixed⟩
  split
  · rename_i ht
    have h₁ := hfixed.2 ht
    step with take_spec afterFixed argument as ⟨ba, afterArg, harg⟩
    split
    · rename_i hta
      have h₂ := harg.2 hta
      step with take_spec afterArg result as ⟨br, afterResult, hresult⟩
      split
      · rename_i htr
        have h₃ := hresult.2 htr
        step with reserve_loop_spec afterResult environment as ⟨bfinal, hfinal⟩
        rw [hfinal]
        unfold totalCost
        omega
      · rename_i hfr
        have he : afterArg.val < result.val := Nat.lt_of_not_ge (fun h => hfr (hresult.1.mpr h))
        rw [WP.spec_ok]
        simp only [Bool.false_eq_true, false_iff, totalCost]
        omega
    · rename_i hfa
      have he : afterFixed.val < argument.val := Nat.lt_of_not_ge (fun h => hfa (harg.1.mpr h))
      rw [WP.spec_ok]
      simp only [Bool.false_eq_true, false_iff, totalCost]
      omega
  · rename_i hff
    have he : fuel.val < fixed.val := Nat.lt_of_not_ge (fun h => hff (hfixed.1.mpr h))
    rw [WP.spec_ok]
    simp only [Bool.false_eq_true, false_iff, totalCost]
    omega

end RwLogVerified.SynthesisPoint
