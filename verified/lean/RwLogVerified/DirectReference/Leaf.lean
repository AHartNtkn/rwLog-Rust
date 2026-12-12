import RwLogVerified.DirectReference.Normalization
import RwLogVerified.DirectReference.ReadDriver

/-! The actual protected span visit and cache update. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate

private abbrev LeafCache := Option Usize × Option Usize

def selectedLeaf (converse : Bool) (cache : LeafCache) : Option Usize :=
  if converse then cache.2 else cache.1

def recordedLeaf (converse : Bool) (cache : LeafCache) (id : Usize) : LeafCache :=
  if converse then (cache.1, some id) else (some id, cache.2)

def leafLeft (converse : Bool) (left right : Usize) : rwlog_term.view.View :=
  ⟨if converse then right else left, 0#usize⟩

def leafRight (converse : Bool) (left right : Usize) : rwlog_term.view.View :=
  ⟨if converse then left else right, 0#usize⟩

/-- An uncached typed span starts the real source reader with its oriented
endpoints and exact contiguous source guards. -/
theorem step_leaf_boot (before : machine.Reference) (visit : machine.Visit)
    (outer : List machine.Frame) (top : before.frames.val = outer ++ [.Visit visit])
    (phase : before.phase = .Normalize) (left right : Usize) (guards : source.Window)
    (instruction : before.input.instructions.val[visit.instruction.val]? =
      some (.Span left right guards))
    (cache : LeafCache) (cacheRead : before.cached_leaves.val[visit.instruction.val]? = some cache)
    (absent : selectedLeaf visit.converse cache = none)
    (ordered : guards.first.val ≤ guards.end.val)
    (bounded : guards.end.val ≤ before.input.guards.val.length) :
    before.step ⦃ event after => event = .Pending ∧
      ∃ reader, readback.Readback.new .Source (leafLeft visit.converse left right)
        (leafRight visit.converse left right) ⟨guards.first, guards.end, 0#usize⟩
        ⟨0#usize, 0#usize, 0#usize⟩ before.guards.len = .ok reader ∧
        after = { before with phase := .Reading reader (.Leaf visit) } ⦄ := by
  apply step_top_pending_spec before outer (.Visit visit) top phase
  change before.visit visit ⦃ _ => _ ⦄
  simp only [machine.Reference.visit, get_vec, instruction, bind_ok]
  unfold machine.Reference.span
  obtain ⟨forward, backward⟩ := cache
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  have cached : before.cached_leaves[visit.instruction.val]? = some (forward, backward) := cacheRead
  rw [cached, bind_ok]
  have fixedOrder : ¬ guards.first > guards.end := by scalar_tac
  have fixedEnd : ¬ guards.end > before.input.guards.len := by scalar_tac
  cases h : visit.converse <;>
    simp [selectedLeaf, h] at absent <;>
    simp [absent, fixedOrder, fixedEnd, machine.port, readback.GuardRange.empty,
      readback.Readback.new, readback.Reifier.new, leafLeft, leafRight]

/-- A cached oriented span emits exactly one closed product. -/
theorem step_leaf_cached (before : machine.Reference) (visit : machine.Visit)
    (outer : List machine.Frame) (top : before.frames.val = outer ++ [.Visit visit])
    (phase : before.phase = .Normalize) (left right : Usize) (guards : source.Window)
    (instruction : before.input.instructions.val[visit.instruction.val]? =
      some (.Span left right guards))
    (cache : LeafCache) (cacheRead : before.cached_leaves.val[visit.instruction.val]? = some cache)
    (id : Usize) (present : selectedLeaf visit.converse cache = some id)
    (productRoom : before.products.val.length < Usize.max)
    (valueRoom : before.values.val.length < Usize.max) :
    before.step ⦃ event after => event = .Pending ∧ after.frames.val = outer ∧
      after.products.val = before.products.val ++ [.Closed id] ∧
      after.values.val = before.values.val ++ [⟨before.products.len, after.products.len⟩] ∧
      after = { before with frames := after.frames, products := after.products, values := after.values } ⦄ := by
  apply step_top_pending_spec before outer (.Visit visit) top phase
  change before.visit visit ⦃ _ => _ ⦄
  simp only [machine.Reference.visit, get_vec, instruction, bind_ok]
  unfold machine.Reference.span
  obtain ⟨forward, backward⟩ := cache
  rw [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize]
  have cached : before.cached_leaves[visit.instruction.val]? = some (forward, backward) := cacheRead
  rw [cached, bind_ok]
  cases h : visit.converse <;>
    simp [selectedLeaf, h] at present <;>
    simpa [h, present] using
      singleton_spec before (.Closed id) outer (.Visit visit) top productRoom valueRoom

end RwLogVerified.DirectReference
