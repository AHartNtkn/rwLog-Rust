import RwLogVerified.DirectReference.Leaf

/-! Native leaf assembly appends one typed row, fills only its directional
cache slot, and contributes one closed product to the current round. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate RwLog

abbrev LeafSlots := Option Usize × Option Usize

structure LeafStored (before : machine.Reference) (visit : machine.Visit) (outer : List machine.Frame)
    (old : LeafSlots) (payload : machine.Row) (after : machine.Reference) : Prop where
  rows : after.rows.val = before.rows.val ++ [payload]
  cache : after.cached_leaves.val = before.cached_leaves.val.set visit.instruction.val
    (recordedLeaf visit.converse old before.rows.len)
  frames : after.frames.val = outer
  products : after.products.val = before.products.val ++ [.Closed before.rows.len]
  values : after.values.val = before.values.val ++ [⟨before.products.len, after.products.len⟩]
  stable : after = { before with rows := after.rows, cached_leaves := after.cached_leaves, frames := after.frames, products := after.products, values := after.values }

private theorem leaf_cache_index (before : machine.Reference) (visit : machine.Visit) (old : LeafSlots)
    (cached : before.cached_leaves.val[visit.instruction.val]? = some old) :
    before.cached_leaves.index_usize visit.instruction = .ok old := by
  unfold alloc.vec.Vec.index_usize
  rw [show before.cached_leaves[visit.instruction.val]? = some old from cached]

/-- Starting from the actual callback state, leaf publication stores the
reader's exact payload and updates only the chosen cache orientation. -/
theorem append_leaf_spec (before : machine.Reference) (visit : machine.Visit) (outer : List machine.Frame)
    (old : LeafSlots) (payload : machine.Row)
    (top : before.frames.val = outer ++ [.Visit visit])
    (cached : before.cached_leaves.val[visit.instruction.val]? = some old)
    (rowRoom : before.rows.val.length < Usize.max) (productRoom : before.products.val.length < Usize.max)
    (valueRoom : before.values.val.length < Usize.max) :
    before.append_row (.Leaf visit) payload ⦃ event after => event = .Pending ∧ LeafStored before visit outer old payload after ⦄ := by
  unfold machine.Reference.append_row
  step with alloc.vec.Vec.push_spec before.rows payload rowRoom as ⟨rows, stored⟩
  rw [leaf_cache_index before visit old cached, bind_ok]
  obtain ⟨forward, backward⟩ := old
  have inside := (List.getElem?_eq_some_iff.mp cached).1
  cases facing : visit.converse <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, bind_ok] <;>
    step with alloc.vec.Vec.index_mut_usize_spec before.cached_leaves visit.instruction inside as ⟨key, back, observed, update⟩
  all_goals
    rw [update]
    let changed := before.cached_leaves.set visit.instruction (recordedLeaf visit.converse (forward, backward) before.rows.len)
    have singletonAt := singleton_spec { before with rows, cached_leaves := changed } (.Closed before.rows.len)
      outer (.Visit visit) top productRoom valueRoom
    simp [changed, recordedLeaf, facing] at singletonAt
    apply WP.spec_mono singletonAt
    rintro ⟨event, after⟩ ⟨pending, frames, products, values, shape⟩
    refine ⟨pending, ?_, ?_, frames, products, values, ?_⟩
    · rw [shape]
      exact stored
    · rw [shape]
      simp [recordedLeaf, facing, alloc.vec.Vec.set]
    · rw [shape]

/-- The directed cache entry is filled and the other orientation is
preserved, even when that orientation had already been read. -/
theorem LeafStored.selected {before after : machine.Reference} {visit : machine.Visit}
    {outer : List machine.Frame} {old : LeafSlots} {payload : machine.Row}
    (found : before.cached_leaves.val[visit.instruction.val]? = some old)
    (stored : LeafStored before visit outer old payload after) :
    after.cached_leaves.val[visit.instruction.val]? = some (recordedLeaf visit.converse old before.rows.len) := by
  rw [stored.cache, List.getElem?_set_self]
  exact (List.getElem?_eq_some_iff.mp found).1

theorem LeafStored.unselected {before after : machine.Reference} {visit : machine.Visit}
    {outer : List machine.Frame} {old : LeafSlots} {payload : machine.Row}
    (stored : LeafStored before visit outer old payload after) (other : Nat)
    (apart : other ≠ visit.instruction.val) :
    after.cached_leaves.val[other]? = before.cached_leaves.val[other]? := by
  rw [stored.cache, List.getElem?_set_ne apart.symm]

/-- A closed product contributes exactly the pinned singleton span list. -/
theorem singleton_leaf_range {row : Usize → Span → Prop} {before after : machine.Reference} {id : Usize}
    {span : Span} (read : row id span) (products : after.products.val = before.products.val ++ [.Closed id]) :
    RangeAt row after ⟨before.products.len, after.products.len⟩ [[.span span]] := by
  have length : after.products.len.val = before.products.len.val + 1 := by
    change after.products.val.length = before.products.val.length + 1
    simp [products]
  refine ⟨by simp [length], le_rfl, ?_⟩
  have selected : rangeProducts after ⟨before.products.len, after.products.len⟩ = [.Closed id] := by
    simp [rangeProducts, window, products]
  rw [selected]
  exact .cons (.closed read) .nil

end RwLogVerified.DirectReference
