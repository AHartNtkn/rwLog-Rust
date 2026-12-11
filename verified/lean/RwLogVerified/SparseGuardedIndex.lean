import RwLogVerified.GuardedClosure
import RwLog.Optimized.SparseJoin

/-! A native endpoint row is exactly the insertion indices for that key in
the completed prefix. Inserting a pivot changes just one row in each index. -/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core
open RwLogVerified.FiniteClosure

namespace RwLogVerified.SparseGuarded

open RwLog.Optimized.SparseJoin (Side indices mem_indices indices_snoc indices_length)

structure IndexAt (vertices : Nat) (side : Side) (facts : List Fact) (rows : List (Vec Usize)) : Prop where
  size : rows.length = vertices
  exactRow : ∀ key : Usize, key.val < vertices →
    (rowAt rows key.val).map UScalar.val = indices side facts key

theorem IndexAt.lookup {vertices : Nat} {side : Side} {facts : List Fact} {rows : List (Vec Usize)}
    (h : IndexAt vertices side facts rows) {key index : Usize} (hk : key.val < vertices)
    (hi : index ∈ rowAt rows key.val) :
    ∃ pair, facts[index.val]? = some pair ∧ side.key pair = key := by
  apply (mem_indices side facts key index.val).mp
  rw [← h.exactRow key hk]
  exact List.mem_map.mpr ⟨index, hi, rfl⟩

theorem IndexAt.contains {vertices : Nat} {side : Side} {facts : List Fact} {rows : List (Vec Usize)}
    (h : IndexAt vertices side facts rows) {key : Usize} (hk : key.val < vertices) {i : Nat} {pair : Fact}
    (hi : facts[i]? = some pair) (hKey : side.key pair = key) :
    ∃ index ∈ rowAt rows key.val, index.val = i := by
  have hAt := (mem_indices side facts key i).mpr ⟨pair, hi, hKey⟩
  rw [← h.exactRow key hk] at hAt
  exact List.mem_map.mp hAt

theorem IndexAt.distinct {vertices : Nat} {side : Side} {facts : List Fact} {rows : List (Vec Usize)}
    (h : IndexAt vertices side facts rows) {key : Usize} (hk : key.val < vertices) :
    (rowAt rows key.val).Nodup := by
  have he := h.exactRow key hk
  exact List.Nodup.of_map UScalar.val (he.symm ▸ RwLog.Optimized.SparseJoin.indices_nodup side facts key)

theorem IndexAt.row_length {vertices : Nat} {side : Side} {facts : List Fact} {rows : List (Vec Usize)}
    (h : IndexAt vertices side facts rows) {key : Usize} (hk : key.val < vertices) :
    (rowAt rows key.val).length = (indices side facts key).length := by
  rw [← h.exactRow key hk, List.length_map]

theorem IndexAt.capacity {vertices : Nat} {side : Side} {facts : List Fact} {rows : List (Vec Usize)}
    (h : IndexAt vertices side facts rows) (hFacts : facts.Nodup)
    (hBound : ∀ pair ∈ facts, Within vertices pair) {key : Usize} (hk : key.val < vertices) :
    (rowAt rows key.val).length ≤ vertices := by
  let matching := facts.filter (fun p => decide (side.key p = key))
  have hm : matching.Nodup := hFacts.filter _
  let image := matching.toFinset.image (fun p => (side.other p).val)
  have hInj : Set.InjOn (fun p : Fact => (side.other p).val) matching.toFinset := by
    intro a ha b hb he
    have ka : side.key a = key := by
      have hm : a ∈ matching := List.mem_toFinset.mp ha
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    have kb : side.key b = key := by
      have hm : b ∈ matching := List.mem_toFinset.mp hb
      exact of_decide_eq_true (List.mem_filter.mp hm).2
    exact side.pair_eq (ka.trans kb.symm) (UScalar.eq_of_val_eq he)
  have hInside : image ⊆ Finset.range vertices := by
    intro i hi
    obtain ⟨pair, hp, rfl⟩ := Finset.mem_image.mp hi
    have hx : pair ∈ facts := List.mem_of_mem_filter (List.mem_toFinset.mp hp)
    have hRange := hBound pair hx
    apply Finset.mem_range.mpr
    cases side with
    | start => exact hRange.2
    | finish => exact hRange.1
  calc
    (rowAt rows key.val).length = matching.length := (h.row_length hk).trans (indices_length side facts key)
    _ = matching.toFinset.card := (List.toFinset_card_of_nodup hm).symm
    _ = image.card := (Finset.card_image_of_injOn hInj).symm
    _ ≤ vertices := by simpa using Finset.card_le_card hInside

private theorem empty_rows_loop_spec (vertices : Usize) (rows : Vec (Vec Usize))
    (hSize : rows.val.length ≤ vertices.val) (hRows : ∀ row ∈ rows.val, row.val = []) :
    guarded_closure.sparse.empty_rows_loop vertices rows ⦃ out =>
      out.val.length = vertices.val ∧ ∀ row ∈ out.val, row.val = [] ⦄ := by
  unfold guarded_closure.sparse.empty_rows_loop
  apply loop.spec_decr_nat (fun state : Vec (Vec Usize) => vertices.val - state.val.length)
    (fun state => state.val.length ≤ vertices.val ∧ ∀ row ∈ state.val, row.val = [])
  · intro state ⟨hCard, hEmpty⟩
    unfold guarded_closure.sparse.empty_rows_loop.body
    dsimp only
    split
    · have hlt : state.val.length < vertices.val := by scalar_tac
      step with Vec.push_spec state (Vec.with_capacity Usize vertices) (by scalar_tac) as ⟨next, hn⟩
      have hLen : next.val.length = state.val.length + 1 := by simp [hn]
      refine ⟨by omega, ?_, by omega⟩
      intro row hm
      rw [hn, List.mem_append, List.mem_singleton] at hm
      exact hm.elim (hEmpty row) (fun he => he ▸ rfl)
    · have he : state.val.length = vertices.val := by scalar_tac
      exact (WP.spec_ok _).2 ⟨he, hEmpty⟩
  · exact ⟨hSize, hRows⟩

theorem empty_rows_spec (vertices : Usize) (side : Side) :
    guarded_closure.sparse.empty_rows vertices ⦃ out => IndexAt vertices.val side [] out.val ⦄ := by
  unfold guarded_closure.sparse.empty_rows
  refine WP.spec_mono (empty_rows_loop_spec vertices _ (by simp [Vec.with_capacity]) (by simp [Vec.with_capacity])) ?_
  intro out ⟨hSize, hEmpty⟩
  refine ⟨hSize, fun key hk => ?_⟩
  have hi : key.val < out.val.length := hSize.symm ▸ hk
  have he := hEmpty out.val[key.val] (List.getElem_mem hi)
  simp [rowAt_get hi, he, indices]

theorem insert_index_spec (rows : Vec (Vec Usize)) (side : Side) (facts : List Fact)
    (pair : Fact) (index : Usize) (vertices : Nat) (h : IndexAt vertices side facts rows.val)
    (hk : (side.key pair).val < vertices) (hOrdinal : index.val = facts.length)
    (hSpace : (rowAt rows.val (side.key pair).val).length < Usize.max) :
    guarded_closure.sparse.insert_index rows (side.key pair) index ⦃ out =>
      IndexAt vertices side (facts ++ [pair]) out.val ⦄ := by
  unfold guarded_closure.sparse.insert_index
  let key := side.key pair
  have hi : key.val < rows.val.length := by rwa [h.size]
  step with Vec.index_mut_usize_spec rows key hi as ⟨matched, put, hm, hPut⟩
  have he : matched.val = rowAt rows.val key.val := by rw [rowAt_get hi, hm]
  step with Vec.push_spec matched index (he.symm ▸ hSpace) as ⟨added, ha⟩
  have hSet : (put added).val = rows.val.set key.val added := by rw [hPut, Vec.set_val_eq]
  refine ⟨by rw [hSet, List.length_set, h.size], fun other ho => ?_⟩
  by_cases same : other = key
  · subst other
    have hRow : rowAt (put added).val key.val = added.val := by
      simp only [rowAt, hSet, List.getElem?_set_self hi, Option.map_some, Option.getD_some]
    rw [hRow, ha, he, List.map_append, List.map_cons, List.map_nil, hOrdinal, h.exactRow key hk,
      indices_snoc, ite_eq_left (rfl : side.key pair = key)]
  · have hv : other.val ≠ key.val := fun eq => same (UScalar.eq_of_val_eq eq)
    have hRow : rowAt (put added).val other.val = rowAt rows.val other.val := by
      simp only [rowAt, hSet, List.getElem?_set_ne hv.symm]
    rw [hRow, h.exactRow other ho, indices_snoc]
    exact (ite_eq_right (fun eq => same eq.symm)).symm

end RwLogVerified.SparseGuarded
