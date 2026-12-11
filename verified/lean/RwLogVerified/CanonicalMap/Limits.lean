import RwLogVerified.CanonicalMap.Core

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog

namespace RwLogVerified.CanonicalMap

def maxRows : Nat := core.num.Isize.MAX.val.toNat / (4 * (System.Platform.numBits / 8))
def maxTicks : Nat := (Usize.max - 100) / 40

theorem max_rows_lt : maxRows < Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [maxRows, core.num.Isize.MAX, Isize.max, Isize.numBits,
      IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]

private theorem word_bytes_spec : canonical_map.WORD_BYTES ⦃ out =>
    out.val = System.Platform.numBits / 8 ⦄ := by
  unfold canonical_map.WORD_BYTES
  have hb : core.num.Usize.BITS.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Usize.BITS, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq,
        UScalar.max_USize_eq, h]
  step with UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS hb as ⟨bits, hcast⟩
  step with Usize.div_spec bits (y := 8#usize) (by decide) as ⟨bytes, hbytes⟩
  simpa only [hcast, UScalarTy.Usize_numBits_eq] using hbytes

theorem max_rows_spec : canonical_map.MAX_ROWS ⦃ out => out.val = maxRows ⦄ := by
  unfold canonical_map.MAX_ROWS
  have hs : 0 ≤ core.num.Isize.MAX.val ∧ core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
        IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX hs as ⟨signedMax, hsigned⟩
  step with word_bytes_spec as ⟨bytes, hbytes⟩
  have hmul : (4#usize).val * bytes.val ≤ Usize.max := by
    rw [hbytes]
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with Usize.mul_spec (x := 4#usize) (y := bytes) hmul as ⟨block, hblock⟩
  have hb : block.val = 4 * (System.Platform.numBits / 8) := by rw [hblock, hbytes]
  have hn : block.val ≠ 0 := by rw [hb]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with Usize.div_spec signedMax (y := block) hn as ⟨slots, hslots⟩
  have hsign : signedMax.val = core.num.Isize.MAX.val.toNat := by
    simpa [core.num.Isize.MAX] using congrArg Int.toNat hsigned
  rw [hslots, hsign, hb, maxRows]

private theorem usize_fits_u64 (n : Usize) : n.val ≤ UScalar.max .U64 := by
  have h := usize_le_u64
  scalar_tac

theorem max_ticks_spec : canonical_map.MAX_TICKS ⦃ out => out.val = maxTicks ⦄ := by
  unfold canonical_map.MAX_TICKS
  have hmax : (100#usize).val ≤ core.num.Usize.MAX.val := by have := usize_max_ge; scalar_tac
  step with Usize.sub_spec (x := core.num.Usize.MAX) (y := 100#usize) hmax as ⟨margin, hm⟩
  step with Usize.div_spec margin (y := 40#usize) (by decide) as ⟨limit, hlim⟩
  have hcast : (UScalar.cast .U64 limit).val = limit.val := by
    simp only [UScalar.cast_val_eq]
    have hfit := usize_fits_u64 limit
    change limit.val % (2^64) = limit.val
    rw [UScalar.max_UScalarTy_U64_eq, U64.max_eq] at hfit
    exact Nat.mod_eq_of_lt (by omega)
  rw [hcast, hlim, hm]
  rfl

def LimitsAt (s : store.Store) (limits : canonical_map.Limits) : Prop :=
  limits.rows.val ≤ maxRows ∧ limits.depth.val ≤ 128 ∧ Room s limits.ticks.val

def DistinctTags (symbols : canonical_map.Symbols) : Prop :=
  symbols.nil ≠ symbols.cons ∧ symbols.nil ≠ symbols.pair ∧ symbols.cons ≠ symbols.pair

def TagRanks (ranks : Slice U32) (symbols : canonical_map.Symbols) : Prop :=
  symbols.nil.val < ranks.val.length ∧ symbols.cons.val < ranks.val.length ∧
    symbols.pair.val < ranks.val.length

theorem SymbolsAt.distinct {nm : Option Nat → Sym} {symbols : canonical_map.Symbols}
    (h : SymbolsAt nm symbols) : DistinctTags symbols := by
  obtain ⟨hn, hc, hp⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro he
    rw [he, hc] at hn
    contradiction
  · intro he
    rw [he, hp] at hn
    contradiction
  · intro he
    rw [he, hp] at hc
    contradiction

def CheckOutcome (s : store.Store) (ranks : Slice U32) (symbols : canonical_map.Symbols)
    (limits : canonical_map.Limits) : core.result.Result Unit canonical_map.Error → Prop
  | .Ok _ => LimitsAt s limits ∧ DistinctTags symbols ∧ TagRanks ranks symbols
  | .Err .CapacityLimit => ¬LimitsAt s limits
  | .Err .Malformed => LimitsAt s limits ∧ ¬DistinctTags symbols
  | .Err .UnmappedSymbol => LimitsAt s limits ∧ DistinctTags symbols ∧ ¬TagRanks ranks symbols

private theorem room_iff (s : store.Store) (fuel : Nat) :
    Room s fuel ↔ s.ticks.val + fuel ≤ maxTicks := by
  unfold Room maxTicks
  have h := usize_max_ge
  omega

def LimitsOutcome (s : store.Store) (limits : canonical_map.Limits) :
    core.result.Result Unit canonical_map.Error → Prop
  | .Ok _ => LimitsAt s limits
  | .Err .CapacityLimit => ¬LimitsAt s limits
  | .Err _ => False

theorem check_limits_spec (s : store.Store) (limits : canonical_map.Limits) :
    canonical_map.check_limits s limits ⦃ LimitsOutcome s limits ⦄ := by
  unfold canonical_map.check_limits
  rw [store.Store.impl.ticks]
  simp only [bind_ok]
  step with max_rows_spec as ⟨rows, hrows⟩
  split
  · rename_i hgt
    rw [WP.spec_ok]
    intro h
    have hr := h.1
    scalar_tac
  · rename_i hrange
    have hrows' : limits.rows.val ≤ maxRows := by scalar_tac
    split
    · rename_i hdepth
      rw [WP.spec_ok]
      intro h
      have hd := h.2.1
      rw [canonical_map.MAX_DEPTH] at hdepth
      scalar_tac
    · rename_i hdepth
      have hd : limits.depth.val ≤ 128 := by rw [canonical_map.MAX_DEPTH] at hdepth; scalar_tac
      step with max_ticks_spec as ⟨maxFuel, hfuel⟩
      split
      · rename_i hhigh
        rw [WP.spec_ok]
        intro h
        have hroom := (room_iff _ _).1 h.2.2
        scalar_tac
      · rename_i hlow
        step with UScalar.cast_inBounds_spec .U64 limits.ticks (usize_fits_u64 _) as ⟨fuel, hf⟩
        step with U64.sub_spec (x := maxFuel) (y := s.ticks) (by scalar_tac) as ⟨value, hvalue⟩
        split
        · rename_i hhigh
          rw [WP.spec_ok]
          intro h
          have hroom := (room_iff _ _).1 h.2.2
          scalar_tac
        · rename_i hok
          have hroom : Room s limits.ticks.val := (room_iff _ _).2 (by scalar_tac)
          exact (WP.spec_ok _).mpr ⟨hrows', hd, hroom⟩

theorem check_spec (s : store.Store) (ranks : Slice U32) (symbols : canonical_map.Symbols)
    (limits : canonical_map.Limits) :
    canonical_map.check s ranks symbols limits ⦃ out => CheckOutcome s ranks symbols limits out ⦄ := by
  unfold canonical_map.check
  step with check_limits_spec s limits as ⟨checked, hlimits⟩
  cases checked with
  | Err error =>
    cases error with
    | Malformed | UnmappedSymbol => exact False.elim hlimits
    | CapacityLimit =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, residual_same, bind_ok, WP.spec_ok]
      exact hlimits
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    split
    · rename_i h
      rw [WP.spec_ok]
      exact ⟨hlimits, fun hs => hs.1 h⟩
    · rename_i hnc
      split
      · rename_i h
        rw [WP.spec_ok]
        exact ⟨hlimits, fun hs => hs.2.1 h⟩
      · rename_i hnp
        split
        · rename_i h
          rw [WP.spec_ok]
          exact ⟨hlimits, fun hs => hs.2.2 h⟩
        · rename_i hcp
          have hs : DistinctTags symbols := ⟨hnc, hnp, hcp⟩
          step with rank_spec ranks symbols.nil as ⟨rankNil, hn⟩
          rw [hn]
          cases he : ranks.val[symbols.nil.val]? with
          | none =>
            simp only [residual_same, bind_ok, WP.spec_ok]
            refine ⟨hlimits, hs, fun h => ?_⟩
            rw [List.getElem?_eq_getElem h.1] at he
            contradiction
          | some rv =>
            simp only [bind_ok]
            step with rank_spec ranks symbols.cons as ⟨rankCons, hc⟩
            rw [hc]
            cases he' : ranks.val[symbols.cons.val]? with
            | none =>
              simp only [residual_same, bind_ok, WP.spec_ok]
              refine ⟨hlimits, hs, fun h => ?_⟩
              rw [List.getElem?_eq_getElem h.2.1] at he'
              contradiction
            | some _ =>
              simp only [bind_ok]
              step with rank_spec ranks symbols.pair as ⟨rankPair, hp⟩
              rw [hp]
              cases he'' : ranks.val[symbols.pair.val]? with
              | none =>
                simp only [residual_same, bind_ok, WP.spec_ok]
                refine ⟨hlimits, hs, fun h => ?_⟩
                rw [List.getElem?_eq_getElem h.2.2] at he''
                contradiction
              | some _ =>
                simp only [bind_ok, WP.spec_ok]
                exact ⟨hlimits, hs, (List.getElem?_eq_some_iff.1 he).1,
                  (List.getElem?_eq_some_iff.1 he').1, (List.getElem?_eq_some_iff.1 he'').1⟩

end RwLogVerified.CanonicalMap
