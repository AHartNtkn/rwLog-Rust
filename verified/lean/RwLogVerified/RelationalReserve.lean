import RwLogVerified.RelationalIndex
import RwLogVerified.RelationalQueue
import RwLogVerified.RelationalRegion

/-! Source region interning for the actual planner index and frontier. -/

namespace RwLogVerified.RelationalReserve

open Aeneas Aeneas.Std Result rwlog_relational
open RelationalRegion (NativePlanner regionIndex workFifo)

abbrev WorkCopy := planner.Work.Insts.CoreMarkerCopy

/-- The live source request is the instruction in the first queued visit. -/
theorem request_exact {state : NativePlanner} {pending : List planner.Work}
    (queued : RelationalQueue.At state.frontier pending) :
    planner.Planner.request regionIndex workFifo state =
      .ok (pending.head?.map (·.source)) := by
  have front := RelationalQueue.first_value_spec WorkCopy queued
  cases pending <;>
    simp [planner.Planner.request, queue.Queue.Insts.Rwlog_relationalQueueFifo.front,
      front]

/-- A source position whose region already exists consumes no new region
or frontier slot, including when a recursive call returns to it. -/
theorem reserve_existing {state : NativePlanner} {regions : Nat → Option Usize}
    (indexed : RelationalIndex.At state.regions_at regions)
    {source id : Usize} (known : regions source.val = some id) :
    planner.Planner.reserve regionIndex workFifo state source = .ok (id, state) := by
  have read := RelationalIndex.get_exact indexed source
  simp [planner.Planner.reserve, index.Radix.Insts.Rwlog_relationalIndexIndex.get,
    read, known]

/-- A newly reached source position extends the concrete index and enqueues
one visit with the two visible arguments of its source relation. -/
theorem reserve_fresh {state : NativePlanner} {regions : Nat → Option Usize}
    {pending : List planner.Work} (indexed : RelationalIndex.At state.regions_at regions)
    (queued : RelationalQueue.At state.frontier pending) {source : Usize}
    (unseen : regions source.val = none)
    (radixRoom : state.regions_at.nodes.val.length + RelationalIndex.keyWidth source.val ≤ Usize.max)
    (keyRoom : state.regions_at.keys.val < Usize.max)
    (regionRoom : state.regions.val.length < Usize.max)
    (queueRoom : state.frontier.free = none → state.frontier.slots.val.length < Usize.max) :
    planner.Planner.reserve regionIndex workFifo state source ⦃ id after =>
      ∃ region, id.val = state.regions.val.length ∧
        RelationalIndex.At after.regions_at (RelationalIndex.updated regions source.val id) ∧
        after.regions.val = state.regions.val ++ [region] ∧
        region.interface.val = [0#usize, 1#usize] ∧ region.factors.val = [] ∧
        region.incidence.val.map (·.val) = [[], []] ∧
        RelationalQueue.At after.frontier (pending ++ [⟨id, source, 0#usize, 1#usize⟩]) ⦄ := by
  let id := state.regions.len
  have idAt : id.val = state.regions.val.length := alloc.vec.Vec.len_val _
  have read := RelationalIndex.get_exact indexed source
  obtain ⟨keys, inserted, updated, _, _⟩ :=
    RelationalIndex.insert_exact indexed source id radixRoom (by simp [unseen]; omega)
  rw [unseen] at inserted
  simp only [planner.Planner.reserve,
    index.Radix.Insts.Rwlog_relationalIndexIndex.get, index.Radix.Insts.Rwlog_relationalIndexIndex.insert,
    queue.Queue.Insts.Rwlog_relationalQueueFifo.push, read, unseen, bind_ok]
  rw [show state.regions_at.insert_value source state.regions.len = .ok (none, keys) from inserted]
  simp only [bind_ok]
  step with RelationalRegion.binary as ⟨region, interface, factors, incidence⟩
  step with alloc.vec.Vec.push_spec state.regions region regionRoom as ⟨allRegions, listed⟩
  let visit : planner.Work := ⟨id, source, 0#usize, 1#usize⟩
  step with RelationalQueue.push_last_spec WorkCopy queued visit queueRoom as ⟨frontier, ordered, _⟩
  exact ⟨region, idAt, updated, listed, interface, factors, incidence, ordered⟩

/-- Startup creates one region and schedules its root source position
through the concrete default containers. -/
theorem new_spec (root : Usize) (room : 1 + RelationalIndex.keyWidth root.val ≤ Usize.max) :
    planner.PlannerRadixQueueWork.new root ⦃ state =>
      state.regions.val.length = 1 ∧
      RelationalIndex.At state.regions_at
        (RelationalIndex.updated (fun _ => none) root.val 0#usize) ∧
      RelationalQueue.At state.frontier [⟨0#usize, root, 0#usize, 1#usize⟩] ⦄ := by
  obtain ⟨radix, created, indexed, count⟩ := RelationalIndex.new_at
  have nodes : index.Radix.new ⦃ after => after.nodes.val.length = 1 ⦄ := by
    unfold index.Radix.new
    have empty : index.Node.vacant = .ok ⟨none, none, none⟩ := rfl
    simp only [empty, bind_ok]
    step with alloc.vec.Vec.push_spec (alloc.vec.Vec.new index.Node)
      (⟨none, none, none⟩ : index.Node) (by change 0 < Usize.max; scalar_tac) as
        ⟨cells, first⟩
    simp [first, alloc.vec.Vec.new]
  rw [created, WP.spec_ok] at nodes
  unfold planner.PlannerRadixQueueWork.new
  simp only [created, bind_ok]
  step with RelationalQueue.new_spec WorkCopy as ⟨frontier, empty, slots⟩
  unfold planner.Planner.with_storage
  let initial : NativePlanner := ⟨frontier, radix, alloc.vec.Vec.new planner.Region⟩
  have regionRoom : initial.regions.val.length < Usize.max := by
    change 0 < Usize.max
    scalar_tac
  have keyRoom : initial.regions_at.keys.val < Usize.max := by
    change radix.keys.val < Usize.max
    rw [count]
    scalar_tac
  have queueRoom : initial.frontier.free = none → initial.frontier.slots.val.length < Usize.max := by
    intro _
    change frontier.slots.val.length < Usize.max
    rw [slots]
    change 0 < Usize.max
    scalar_tac
  have radixRoom : initial.regions_at.nodes.val.length + RelationalIndex.keyWidth root.val ≤ Usize.max := by
    change radix.nodes.val.length + _ ≤ _
    rwa [nodes]
  step with reserve_fresh (state := initial) indexed empty (source := root)
    rfl radixRoom keyRoom regionRoom queueRoom as
    ⟨id, final, region, chosen, stored, regions, _, _, _, queued⟩
  have atRoot : id = 0#usize := UScalar.eq_of_val_eq (by simpa [initial, alloc.vec.Vec.new] using chosen)
  exact ⟨by simp [regions, alloc.vec.Vec.new], by simpa [atRoot] using stored,
    by simpa [atRoot] using queued⟩

end RwLogVerified.RelationalReserve
