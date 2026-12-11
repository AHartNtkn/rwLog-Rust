import RwLog.Optimized.FiniteFactors
import RwlogCore.Funs

/-!
# Refinement for Boolean factors

The four byte-sized Rust domain descriptors denote the four subsets of
Boolean values. The Rust scans operate in coordinate order. The proofs
link the generated functions to the finite-factor model without enumerating
any intermediate product.
-/

open Aeneas Aeneas.Std Result
open rwlog_core alloc.vec

namespace RwLogVerified.FiniteFactors

open RwLog.Optimized.FiniteFactors

abbrev Model := RwLog.Optimized.FiniteFactors
abbrev Domain := finite_factors.BoolDomain

/-- Decode one Rust coordinate to its ordered list of allowed Booleans. -/
def decode : Domain → List Bool
  | .Empty => []
  | .OnlyFalse => [false]
  | .OnlyTrue => [true]
  | .Both => [false, true]

theorem contains_spec (domain : Domain) (value : Bool) :
    finite_factors.contains domain value ⦃ out => out = true ↔ value ∈ decode domain ⦄ := by
  cases domain <;> cases value <;> simp [finite_factors.contains, decode]

private theorem accepts_loop_spec (factors : Slice Domain) (values : Slice Bool) (start : Usize)
    (hlen : factors.val.length = values.val.length) (expected : Prop)
    (initial : Accepts ((factors.val.drop start.val).map decode) (values.val.drop start.val) ↔ expected) :
    finite_factors.accepts_loop factors values start ⦃ actual => actual = true ↔ expected ⦄ := by
  unfold finite_factors.accepts_loop
  apply loop.spec_decr_nat
    (fun i : Usize => factors.val.length - i.val)
    (fun i => Accepts ((factors.val.drop i.val).map decode) (values.val.drop i.val) ↔ expected)
  · intro index hrest
    unfold finite_factors.accepts_loop.body
    dsimp only
    split
    · have hi : index.val < factors.val.length := by scalar_tac
      have hv : index.val < values.val.length := by omega
      step with Slice.index_usize_spec factors index hi as ⟨domain, hd⟩
      step with Slice.index_usize_spec values index hv as ⟨bit, hb⟩
      step with contains_spec domain bit as ⟨present, hmem⟩
      rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hv, ← hd, ← hb] at hrest
      simp only [List.map_cons, cons_accepts_cons, ← hmem] at hrest
      cases present
      · simpa [WP.spec_ok] using hrest
      · simp only [ite_true]
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        have hnext : next.val = index.val + 1 := by scalar_tac
        exact ⟨by simpa [hnext] using hrest, by omega⟩
    · have hi : factors.val.length ≤ index.val := by scalar_tac
      have hv : values.val.length ≤ index.val := by omega
      simpa [WP.spec_ok, List.drop_eq_nil_of_le hi, List.drop_eq_nil_of_le hv] using hrest
  · exact initial

theorem accepts_spec (factors : Slice Domain) (values : Slice Bool) :
    finite_factors.accepts factors values ⦃ out => out = true ↔ Accepts (factors.val.map decode) values.val ⦄ := by
  unfold finite_factors.accepts
  dsimp only
  split
  · rename_i hne
    have hl : factors.val.length ≠ values.val.length := by scalar_tac
    have ha : ¬ Accepts (factors.val.map decode) values.val := fun accepted =>
      hl (by simpa using accepted.length_eq.symm)
    simp [WP.spec_ok, ha]
  · have hl : factors.val.length = values.val.length := by scalar_tac
    exact accepts_loop_spec factors values 0#usize hl _ (by simp)

def narrow (values : List Bool) : Option Bool → List Bool
  | none => values
  | some value => values.filter fun candidate => candidate = value

theorem restrict_factor_spec (domain : Domain) (filter : Option Bool) :
    finite_factors.restrict_factor domain filter ⦃ out =>
      decode out = narrow (decode domain) filter ⦄ := by
  cases domain <;> cases filter with
  | none => simp [finite_factors.restrict_factor, narrow]
  | some value => cases value <;> simp [finite_factors.restrict_factor,
      finite_factors.contains, decode, narrow]

private theorem restrict_zipWith (factors : Model Bool) (filters : List (Option Bool))
    (hlen : factors.length = filters.length) :
    (restrict factors filters).1 = List.zipWith narrow factors filters := by
  induction factors generalizing filters with
  | nil => cases filters <;> simp_all [restrict]
  | cons factor rest ih =>
    cases filters with
    | nil => simp at hlen
    | cons filter filters =>
      have hlen' : rest.length = filters.length := by simpa using hlen
      cases filter <;> simp [restrict, narrow, ← ih filters hlen']

private theorem unrestricted_loop_spec (count : Usize) (initial : Vec Domain) (index : Usize)
    (hbound : index.val ≤ count.val) (hprefix : initial.val = List.replicate index.val .Both) :
    finite_factors.unrestricted_loop count initial index ⦃ out =>
      out.val = List.replicate count.val .Both ⦄ := by
  unfold finite_factors.unrestricted_loop
  apply loop.spec_decr_nat
    (fun state : Vec Domain × Usize => count.val - state.2.val)
    (fun state => state.2.val ≤ count.val ∧ state.1.val = List.replicate state.2.val .Both)
  · rintro ⟨seen, nextIndex⟩ ⟨hbound, hprefix⟩
    unfold finite_factors.unrestricted_loop.body
    dsimp only at hbound hprefix ⊢
    split
    · rename_i hlt
      have hlt' : nextIndex.val < count.val := hlt
      have hlen : seen.val.length < Usize.max := by
        simpa [hprefix] using (show nextIndex.val < Usize.max by scalar_tac)
      step with Vec.push_spec seen .Both hlen as ⟨more, hmore⟩
      step with Usize.add_spec (x := nextIndex) (y := 1#usize) (by scalar_tac)
        as ⟨after, hafter⟩
      have hi : after.val = nextIndex.val + 1 := by scalar_tac
      refine ⟨by omega, ?_, by omega⟩
      rw [hmore, hprefix, hi, List.replicate_add]
      rfl
    · rename_i hge
      rw [WP.spec_ok]
      have he : nextIndex.val = count.val := by scalar_tac
      simpa only [he] using hprefix
  · exact ⟨hbound, hprefix⟩

/-- The extracted constructor produces one full Boolean factor per coordinate. -/
theorem unrestricted_spec (count : Usize) :
    finite_factors.unrestricted count ⦃ out =>
      out.val.map decode = booleanProduct count.val ⦄ := by
  unfold finite_factors.unrestricted
  refine WP.spec_mono (unrestricted_loop_spec count (Vec.new Domain) 0#usize (by simp) ?_) ?_
  · rfl
  · intro out h
    simp [h, decode, booleanProduct]

private theorem restrict_loop_spec (factors : Slice Domain) (filters : Slice (Option Bool))
    (hlen : factors.val.length = filters.val.length) (initial : Vec Domain) (index : Usize)
    (hbound : index.val ≤ factors.val.length) (hsize : initial.val.length = index.val)
    (wanted : Model Bool)
    (hprefix : initial.val.map decode ++
      List.zipWith narrow ((factors.val.drop index.val).map decode) (filters.val.drop index.val) =
        wanted) :
    finite_factors.restrict_loop factors filters initial index ⦃ out =>
      out.val.map decode = wanted ⦄ := by
  unfold finite_factors.restrict_loop
  apply loop.spec_decr_nat
    (fun state : Vec Domain × Usize => factors.val.length - state.2.val)
    (fun state => state.2.val ≤ factors.val.length ∧ state.1.val.length = state.2.val ∧
      state.1.val.map decode ++
        List.zipWith narrow ((factors.val.drop state.2.val).map decode)
          (filters.val.drop state.2.val) = wanted)
  · rintro ⟨seen, nextIndex⟩ ⟨hbound, hsize, hprefix⟩
    unfold finite_factors.restrict_loop.body
    dsimp only
    split
    · rename_i hlt
      have hb : nextIndex.val < factors.val.length := by scalar_tac
      have hfilter : nextIndex.val < filters.val.length := by omega
      step with Slice.index_usize_spec factors nextIndex hb as ⟨domain, hd⟩
      step with Slice.index_usize_spec filters nextIndex hfilter as ⟨filter, hf⟩
      step with restrict_factor_spec domain filter as ⟨narrowed, hn⟩
      have hspace : seen.val.length < Usize.max := by scalar_tac
      step with Vec.push_spec seen narrowed hspace as ⟨next, hnext⟩
      step with Usize.add_spec (x := nextIndex) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
      have hi : after.val = nextIndex.val + 1 := by scalar_tac
      refine ⟨by omega, by simp [hnext, hsize, hi], ?_, by omega⟩
      rw [List.drop_eq_getElem_cons hb, List.drop_eq_getElem_cons hfilter] at hprefix
      simpa only [hnext, hi, hn, hd, hf, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append, List.zipWith_cons_cons] using hprefix
    · rename_i hge
      have he : nextIndex.val = factors.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa [he] using hprefix
  · exact ⟨hbound, hsize, hprefix⟩

/-- The extracted restriction rejects unequal arities and returns the
product denoted by the mathematical per-coordinate restriction otherwise. -/
theorem restrict_spec (factors : Slice Domain) (filters : Slice (Option Bool)) :
    finite_factors.restrict factors filters ⦃ out =>
      out.map (fun v => v.val.map decode) =
        if factors.val.length = filters.val.length
        then some ((restrict (factors.val.map decode) filters.val).1) else none ⦄ := by
  unfold finite_factors.restrict
  dsimp only
  split
  · rename_i hne
    have hd : factors.val.length ≠ filters.val.length := by scalar_tac
    simp [hd]
  · rename_i he
    have hlen : factors.val.length = filters.val.length := by scalar_tac
    have hmap : (factors.val.map decode).length = filters.val.length := by simpa using hlen
    have hz : (0#usize).val = 0 := rfl
    let wanted := List.zipWith narrow (factors.val.map decode) filters.val
    have hinitial : (Vec.new Domain).val.map decode ++
        List.zipWith narrow ((factors.val.drop (0#usize).val).map decode)
          (filters.val.drop (0#usize).val) = wanted := by
      simp [wanted, hz]
    step with restrict_loop_spec factors filters hlen (Vec.new Domain) 0#usize
      (by scalar_tac) (by simp) wanted hinitial as ⟨out, h⟩
    simp [hlen, h, restrict_zipWith _ _ hmap]

private theorem is_empty_loop_spec (factors : Slice Domain) (index : Usize)
    (wanted : Bool) (hrest : (!isSat ((factors.val.drop index.val).map decode)) = wanted) :
    finite_factors.is_empty_loop factors index ⦃ out => out = wanted ⦄ := by
  unfold finite_factors.is_empty_loop
  apply loop.spec_decr_nat
    (fun i : Usize => factors.val.length - i.val)
    (fun i => (!isSat ((factors.val.drop i.val).map decode)) = wanted)
  · intro nextIndex hrest
    unfold finite_factors.is_empty_loop.body
    dsimp only
    split
    · rename_i hlt
      have hb : nextIndex.val < factors.val.length := by scalar_tac
      step with Slice.index_usize_spec factors nextIndex hb as ⟨domain, hd⟩
      rw [List.drop_eq_getElem_cons hb, ← hd] at hrest
      cases domain
      · rw [WP.spec_ok]
        simpa [isSat, decode] using hrest
      all_goals
        step with Usize.add_spec (x := nextIndex) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
        have hi : after.val = nextIndex.val + 1 := by scalar_tac
        exact ⟨by simpa [hi, isSat, decode] using hrest, by omega⟩
    · rename_i hge
      have hb : factors.val.length ≤ nextIndex.val := by scalar_tac
      rw [WP.spec_ok]
      simpa [List.drop_eq_nil_of_le hb, isSat] using hrest
  · exact hrest

/-- The extracted emptiness check agrees with the finite model even at zero
arity, where the empty list of factors denotes one empty tuple. -/
theorem is_empty_spec (factors : Slice Domain) :
    finite_factors.is_empty factors ⦃ out => out = !isSat (factors.val.map decode) ⦄ := by
  unfold finite_factors.is_empty
  exact is_empty_loop_spec factors 0#usize _ rfl

/-- A singleton product must have exactly one allowed value in every factor. -/
private def singletonValues : List Domain → Option (List Bool)
  | [] => some []
  | .Empty :: _ | .Both :: _ => none
  | .OnlyFalse :: rest => (singletonValues rest).map (List.cons false)
  | .OnlyTrue :: rest => (singletonValues rest).map (List.cons true)

private theorem map_cons_eq_singleton (bit : Bool) (choices : List (List Bool)) (values : List Bool) :
    choices.map (List.cons bit) = [values] ↔ ∃ rest, choices = [rest] ∧ bit :: rest = values := by
  cases choices with
  | nil => simp
  | cons head tail =>
    simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff]
    constructor
    · rintro ⟨hhead, htail⟩
      exact ⟨head, ⟨rfl, htail⟩, hhead⟩
    · rintro ⟨rest, ⟨rfl, rfl⟩, h⟩
      exact ⟨h, rfl⟩

private theorem singletonValues_exact (factors : List Domain) (values : List Bool) :
    singletonValues factors = some values ↔ enumerate (factors.map decode) = [values] := by
  induction factors generalizing values with
  | nil => simp [singletonValues, enumerate]
  | cons domain rest ih =>
    cases domain with
    | Empty => simp [singletonValues, decode, enumerate]
    | OnlyFalse =>
      simp only [singletonValues, List.map_cons, decode, enumerate, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, map_cons_eq_singleton, Option.map_eq_some_iff]
      exact exists_congr (fun tail => and_congr (ih tail) Iff.rfl)
    | OnlyTrue =>
      simp only [singletonValues, List.map_cons, decode, enumerate, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, map_cons_eq_singleton, Option.map_eq_some_iff]
      exact exists_congr (fun tail => and_congr (ih tail) Iff.rfl)
    | Both =>
      constructor
      · simp [singletonValues]
      · intro he
        have hlen := congrArg List.length he
        simp [decode, enumerate] at hlen
        omega

private theorem singleton_loop_spec (factors : Slice Domain) (initial : Vec Bool)
    (index : Usize) (hbound : index.val ≤ factors.val.length) (hsize : initial.val.length = index.val)
    (wanted : Option (List Bool))
    (hprefix : (singletonValues (factors.val.drop index.val)).map (fun rest => initial.val ++ rest) =
      wanted) :
    finite_factors.singleton_loop factors initial index ⦃ out =>
      out.map (fun v => v.val) = wanted ⦄ := by
  unfold finite_factors.singleton_loop
  apply loop.spec_decr_nat
    (fun state : Vec Bool × Usize => factors.val.length - state.2.val)
    (fun state => state.2.val ≤ factors.val.length ∧ state.1.val.length = state.2.val ∧
      (singletonValues (factors.val.drop state.2.val)).map (fun rest => state.1.val ++ rest) = wanted)
  · rintro ⟨seen, nextIndex⟩ ⟨hbound, hsize, hprefix⟩
    unfold finite_factors.singleton_loop.body
    dsimp only at hbound hsize hprefix ⊢
    split
    · rename_i hlt
      have hb : nextIndex.val < factors.val.length := by scalar_tac
      have hspace : seen.val.length < Usize.max := by scalar_tac
      step with Slice.index_usize_spec factors nextIndex hb as ⟨domain, hd⟩
      rw [List.drop_eq_getElem_cons hb, ← hd] at hprefix
      cases domain with
      | Empty =>
        simp only [WP.spec_ok]
        simpa [singletonValues] using hprefix
      | OnlyFalse =>
        step with Vec.push_spec seen false hspace as ⟨next, hnext⟩
        step with Usize.add_spec (x := nextIndex) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
        have hi : after.val = nextIndex.val + 1 := by scalar_tac
        refine ⟨by omega, by simp [hnext, hsize, hi], ?_, by omega⟩
        simpa [hnext, hi, singletonValues, Option.map_map, Function.comp_def, List.append_assoc]
          using hprefix
      | OnlyTrue =>
        step with Vec.push_spec seen true hspace as ⟨next, hnext⟩
        step with Usize.add_spec (x := nextIndex) (y := 1#usize) (by scalar_tac) as ⟨after, hafter⟩
        have hi : after.val = nextIndex.val + 1 := by scalar_tac
        refine ⟨by omega, by simp [hnext, hsize, hi], ?_, by omega⟩
        simpa [hnext, hi, singletonValues, Option.map_map, Function.comp_def, List.append_assoc]
          using hprefix
      | Both =>
        simp only [WP.spec_ok]
        simpa [singletonValues] using hprefix
    · rename_i hge
      have he : nextIndex.val = factors.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa [he, singletonValues] using hprefix
  · exact ⟨hbound, hsize, hprefix⟩

/-- The extracted scan returns a tuple precisely when the product's
enumeration consists of that tuple alone. -/
theorem singleton_spec (factors : Slice Domain) :
    finite_factors.singleton factors ⦃ out =>
      ∀ values, out.map (fun v => v.val) = some values ↔
        enumerate (factors.val.map decode) = [values] ⦄ := by
  unfold finite_factors.singleton
  refine WP.spec_mono (singleton_loop_spec factors (Vec.new Bool) 0#usize (by scalar_tac)
    (by simp) (singletonValues factors.val) ?_) ?_
  · simp
  · intro out h values
    rw [h, singletonValues_exact]

/-- Restricting all coordinates of a full Boolean product leaves only the
selected value at each coordinate, before any enumeration. -/
theorem restrict_all_spec (factors : Slice Domain) (filters : Slice (Option Bool))
    (values : List Bool)
    (hf : factors.val.map decode = booleanProduct values.length)
    (hg : filters.val = values.map some) :
    finite_factors.restrict factors filters ⦃ out =>
      out.map (fun v => v.val.map decode) = some (values.map List.singleton) ⦄ := by
  have hn := congrArg List.length hf
  simp [booleanProduct] at hn
  refine WP.spec_mono (restrict_spec factors filters) ?_
  intro out h
  simpa [hf, hg, hn, booleanProduct_restrict_all] using h

/-- The fully restricted Boolean product returns its selected tuple directly. -/
theorem singleton_of_fixed_spec (factors : Slice Domain) (values : List Bool)
    (hf : factors.val.map decode = values.map List.singleton) :
    finite_factors.singleton factors ⦃ out => out.map (fun v => v.val) = some values ⦄ := by
  refine WP.spec_mono (singleton_spec factors) ?_
  intro out h
  apply (h values).2
  rw [hf]
  have he := booleanProduct_restrict_singleton values
  simpa only [booleanProduct_restrict_all] using he

end RwLogVerified.FiniteFactors
