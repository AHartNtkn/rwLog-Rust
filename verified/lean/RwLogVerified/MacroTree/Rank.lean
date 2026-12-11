import RwLogVerified.MacroTree.Layout
import RwLogVerified.MacroTree.Valuation

/-! Exact indexed parameter readout of the extracted summary evaluator. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec

namespace RwLogVerified.MacroTree

open Valuation (rank rank_append rank_lt)

def prefixRank (base : Nat) (digits : List Usize) (index : Nat) : Nat :=
  rank base ((digits.take index).map UScalar.val)

theorem prefix_rank_succ (base : Nat) (digits : List Usize) (index : Nat) (hi : index < digits.length) :
    prefixRank base digits (index + 1) = prefixRank base digits index + digits[index].val * base ^ index := by
  unfold prefixRank
  rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton, rank_append,
    List.length_map, List.length_take, Nat.min_eq_left (by omega)]

theorem prefix_rank_bound {parameters states width capacity : Nat} {layout : macro_tree.Layout}
    (h : LayoutAt parameters states width capacity layout) (digits : List Usize) (index : Nat)
    (len : index ≤ parameters) (bounded : ∀ digit ∈ digits.take index, digit.val < width) :
    prefixRank width digits index < layout.valuations.val := by
  rw [h.valuation_count]
  refine (rank_lt ((digits.take index).map UScalar.val) ?_).trans_le ?_
  · intro digit hm
    obtain ⟨value, hv, rfl⟩ := List.mem_map.mp hm
    exact bounded value hv
  · rw [List.length_map, List.length_take]
    exact Nat.pow_le_pow_right h.width_pos ((Nat.min_le_left ..).trans len)

private def InitialAt (base : Nat) (digits : List Usize) (state : Usize × Usize) : Prop :=
  state.2.val ≤ digits.length ∧ state.1.val = prefixRank base digits state.2.val ∧
    ∀ digit ∈ digits.take state.2.val, digit.val < base

private def InitialDone (width : Nat) (digits : List Usize) (state : Usize × Usize) : Prop :=
  InitialAt width digits state ∧
    ∀ remaining : state.2.val < digits.length, width ≤ (digits[state.2.val]'remaining).val

private theorem initial_loop_spec {parameters states width capacity : Nat} (layout : macro_tree.Layout)
    (h : LayoutAt parameters states width capacity layout) (digits : Slice Usize)
    (len : digits.val.length = parameters) (total rank index : Usize)
    (hw : total.val = width) (inv : InitialAt width digits.val (rank, index)) :
    macro_tree.initial_rank_loop layout.powers total digits rank index ⦃ next stop =>
      InitialDone width digits.val (next, stop) ⦄ := by
  unfold macro_tree.initial_rank_loop
  apply loop.spec_decr_nat (fun state : Usize × Usize => digits.val.length - state.2.val)
    (InitialAt width digits.val)
  · rintro ⟨current, slot⟩ good
    unfold macro_tree.initial_rank_loop.body
    dsimp only
    split
    · have hi : slot.val < digits.val.length := by scalar_tac
      step with Slice.index_usize_spec digits slot hi as ⟨digit, hdigit⟩
      split
      · rw [WP.spec_ok]
        refine ⟨good, fun _ => ?_⟩
        rw [← hdigit, ← hw]
        scalar_tac
      · have hd : digit.val < width := by scalar_tac
        have hp : slot.val < layout.powers.val.length := by
          rw [h.parameter_count, ← len]
          exact hi
        step with Vec.index_usize_spec layout.powers slot hp as ⟨power, hpower⟩
        have powerEq : power.val = width ^ slot.val := by
          rw [hpower]
          exact h.powers.lookup _ hp
        have prefixNext : prefixRank width digits.val (slot.val + 1) = current.val + digit.val * power.val := by
          rw [prefix_rank_succ width digits.val slot.val hi, good.2.1, hdigit, powerEq]
        have validNext : ∀ d ∈ digits.val.take (slot.val + 1), d.val < width := by
          rw [List.take_succ_eq_append_getElem hi, ← hdigit]
          intro d hd'
          rcases List.mem_append.mp hd' with left | right
          · exact good.2.2 _ left
          · obtain rfl : d = digit := List.mem_singleton.mp right
            exact hd
        have nextBound := prefix_rank_bound h digits.val (slot.val + 1) (by omega) validNext
        have multSafe : digit.val * power.val ≤ Usize.max := by
          rw [prefixNext] at nextBound
          have := layout.valuations.hBounds
          scalar_tac
        step with Usize.mul_spec (x := digit) (y := power) multSafe as ⟨term, hterm⟩
        have plusSafe : current.val + term.val ≤ Usize.max := by
          rw [hterm, ← prefixNext]
          scalar_tac
        step with Usize.add_spec (x := current) (y := term) plusSafe as ⟨sum, hsum⟩
        step with Usize.add_spec (x := slot) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have nextEq : next.val = slot.val + 1 := by scalar_tac
        have sumEq : sum.val = prefixRank width digits.val next.val := by
          rw [nextEq, prefixNext, hsum, hterm]
        refine ⟨⟨?_, sumEq, by simpa only [nextEq] using validNext⟩, ?_⟩
        · change next.val ≤ digits.val.length
          omega
        · have smaller : digits.val.length - next.val < digits.val.length - slot.val := by omega
          exact smaller
    · exact (WP.spec_ok _).mpr ⟨good, fun _ => by scalar_tac⟩
  · exact inv

/-- A returned ordinal is the exact mixed-radix encoding of the supplied state vector. -/
theorem initial_rank_spec {parameters states width capacity : Nat} (layout : macro_tree.Layout)
    (h : LayoutAt parameters states width capacity layout) (digits : Slice Usize) (fuel : Usize) :
    macro_tree.initial_rank layout digits fuel ⦃ result left =>
      left.val ≤ fuel.val ∧ match result with
      | .Err _ => True
      | .Ok ordinal => digits.val.length = parameters ∧ (∀ digit ∈ digits.val, digit.val < width) ∧
          ordinal.val = rank width (digits.val.map UScalar.val) ∧ ordinal.val < layout.valuations.val ∧
          left.val + parameters = fuel.val ⦄ := by
  unfold macro_tree.initial_rank
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨Nat.le_refl _, trivial⟩
  · have len : digits.val.length = parameters := by have := h.parameter_count; scalar_tac
    step with spend_spec fuel digits.len as ⟨paid, left, hpaid, hleft⟩
    have bound : left.val ≤ fuel.val := by split at hleft <;> omega
    split
    · have initial : InitialAt width digits.val (0#usize, 0#usize) := by simp [InitialAt, prefixRank, rank]
      step with initial_loop_spec layout h digits len layout.width 0#usize 0#usize h.width_eq initial
        as ⟨ordinal, index, hchecked⟩
      split
      · have done : index.val = digits.val.length := by scalar_tac
        obtain ⟨hindex, _⟩ := hchecked
        obtain ⟨_, hrank, hdigits⟩ := hindex
        have bounded : ∀ digit ∈ digits.val, digit.val < width := by simpa only [done, List.take_length] using hdigits
        have hval : ordinal.val = rank width (digits.val.map UScalar.val) := by
          simpa only [prefixRank, done, List.take_length] using hrank
        have hbound : ordinal.val < layout.valuations.val := by
          have hr : rank width (digits.val.map UScalar.val) < width ^ (digits.val.map UScalar.val).length := by
            apply rank_lt
            intro digit hm
            obtain ⟨value, hmem, heq⟩ : ∃ value : Usize, value ∈ digits.val ∧ value.val = digit :=
              List.mem_map.mp hm
            exact heq ▸ bounded value hmem
          simpa only [List.length_map, len, ← hval, ← h.valuation_count] using hr
        have consumed : left.val + parameters = fuel.val := by scalar_tac
        exact (WP.spec_ok _).mpr ⟨bound, len, bounded, hval, hbound, consumed⟩
      · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩
    · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩

def argumentDigits (arguments values : List Usize) : List Usize :=
  arguments.map (fun index => values.getD index.val 0#usize)

theorem arguments_rank_spec {parameters states width capacity : Nat} (layout : macro_tree.Layout)
    (h : LayoutAt parameters states width capacity layout) (arguments values : Slice Usize)
    (hcount : arguments.val.length = parameters)
    (hrefs : ∀ index ∈ arguments.val, index.val < values.val.length)
    (hstates : ∀ value ∈ values.val, value.val < width) :
    macro_tree.arguments_rank arguments values layout ⦃ ordinal =>
      ordinal.val = rank width ((argumentDigits arguments.val values.val).map UScalar.val) ∧
        ordinal.val < layout.valuations.val ⦄ := by
  unfold macro_tree.arguments_rank macro_tree.arguments_rank_loop
  let digits := argumentDigits arguments.val values.val
  have len : digits.length = arguments.val.length := by simp [digits, argumentDigits]
  have valid : ∀ d ∈ digits, d.val < width := by
    intro d mem
    obtain ⟨reference, href, rfl⟩ := List.mem_map.mp mem
    have hi := hrefs reference href
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact hstates _ (List.getElem_mem hi)
  let invariant (state : Usize × Usize) : Prop :=
    state.2.val ≤ arguments.val.length ∧ state.1.val = prefixRank width digits state.2.val
  apply loop.spec_decr_nat (fun state : Usize × Usize => arguments.val.length - state.2.val) invariant
  · rintro ⟨current, index⟩ ⟨bound, rankHere⟩
    unfold macro_tree.arguments_rank_loop.body
    dsimp only
    split
    · have hi : index.val < arguments.val.length := by scalar_tac
      step with Slice.index_usize_spec arguments index hi as ⟨reference, href⟩
      have hread : reference.val < values.val.length := hrefs _ (href ▸ List.getElem_mem hi)
      step with Slice.index_usize_spec values reference hread as ⟨digit, hdigit⟩
      have hp : index.val < layout.powers.val.length := by
        rw [h.parameter_count, ← hcount]
        exact hi
      step with Vec.index_usize_spec layout.powers index hp as ⟨power, hpower⟩
      have powerEq : power.val = width ^ index.val := by
        rw [hpower]
        exact h.powers.lookup _ hp
      have hd : index.val < digits.length := len.symm ▸ hi
      have digitEq : digits[index.val]'hd = digit := by
        simp only [digits, argumentDigits, List.getElem_map, ← href, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hread, Option.getD_some, hdigit]
      have rankNext : prefixRank width digits (index.val + 1) = current.val + digit.val * power.val := by
        rw [prefix_rank_succ width digits index.val hd, rankHere, digitEq, powerEq]
      have nextBound := prefix_rank_bound h digits (index.val + 1) (by omega)
        (fun d hd => valid d (List.mem_of_mem_take hd))
      have mulFits : digit.val * power.val ≤ Usize.max := by
        rw [rankNext] at nextBound
        scalar_tac
      step with Usize.mul_spec (x := digit) (y := power) mulFits as ⟨term, hterm⟩
      have plusFits : current.val + term.val ≤ Usize.max := by
        rw [hterm, ← rankNext]
        scalar_tac
      step with Usize.add_spec (x := current) (y := term) plusFits as ⟨sum, hsum⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
      have nextEq : next.val = index.val + 1 := by scalar_tac
      have sumEq : sum.val = prefixRank width digits next.val := by rw [hsum, hterm, nextEq, rankNext]
      have countLe : next.val ≤ arguments.val.length := by omega
      have shorter : arguments.val.length - next.val < arguments.val.length - index.val := by omega
      exact ⟨⟨countLe, sumEq⟩, shorter⟩
    · have endAt : index.val = digits.length := by scalar_tac
      have exactRank : current.val = rank width (digits.map UScalar.val) := by
        simpa only [prefixRank, endAt, List.take_length] using rankHere
      have rankBound := prefix_rank_bound h digits index.val (by omega)
        (fun d hd => valid d (List.mem_of_mem_take hd))
      exact (WP.spec_ok _).mpr ⟨exactRank, rankHere ▸ rankBound⟩
  · exact ⟨by scalar_tac, by simp [prefixRank, rank]⟩

end RwLogVerified.MacroTree
