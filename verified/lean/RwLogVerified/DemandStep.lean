import RwLogVerified.DemandReady
import RwLogVerified.DemandRun
import RwLogVerified.ClosureLookup

/-! Exact array, subscription and queue effects of the extracted demand engine. -/
namespace RwLogVerified.Closure
open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver demand closure
open alloc.vec (Vec)

theorem new_exact : ∃ s, Tables.new = .ok s ∧ Fresh s := by
  obtain ⟨jobs, pushed, stored⟩ := Gate.result_witness
    (Vec.push_spec (Vec.new Job) (.Roots 0#usize 0#usize) (by simp; scalar_tac))
  simp only [Tables.new, Store.new, pushed, bind_ok]
  exact ⟨_, rfl, rfl, rfl, stored, rfl, rfl⟩

private theorem read_at {α : Type} {cells : Vec α} {i : Usize} {cell : α}
    (read : cells.val[i.val]? = some cell) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice α) cells i = .ok cell := by
  rw [Vec.index_slice_index]
  simp [Vec.index_usize, read]

private theorem update_at {α : Type} {cells : Vec α} {i : Usize} {cell : α}
    (read : cells.val[i.val]? = some cell) :
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) cells i = .ok (cell, Vec.set cells i) := by
  simp only [Vec.index_mut_slice_index, Vec.index_mut_usize, ← Vec.index_slice_index, read_at read,
    bind_tc_eq, bind_ok]

private theorem unchanged {α : Type} {cells : List α} {i : Nat} {cell : α}
    (read : cells[i]? = some cell) : cells.set i cell = cells := by
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp read
  exact List.set_getElem_self bound

private theorem ask_at {slots : Vec Slot} {i : Usize} {slot : Slot}
    (read : slots.val[i.val]? = some slot) (ask : Bool) :
    (if ask then do
      let (old, write) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Slot) slots i
      ok (write {old with asked := true})
    else ok slots) ⦃ after =>
      after.val = slots.val.set i.val { slot with asked := slot.asked || ask } ⦄ := by
  cases ask
  · simpa using (unchanged read).symm
  · simp only [ite_true, update_at read, bind_ok]
    exact (WP.spec_ok _).mpr (by simp [Vec.set_val_eq])

private theorem emit_at {bits : Vec Bool} {i : Usize} {hit : Bool}
    (read : bits.val[i.val]? = some hit) (emit : Bool) :
    (if emit then do
      let (_, write) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) bits i
      ok (write true)
    else ok bits) ⦃ after => after.val = bits.val.set i.val (hit || emit) ⦄ := by
  cases emit
  · simpa using (unchanged read).symm
  · simp only [ite_true, update_at read, bind_ok]
    exact (WP.spec_ok _).mpr (by simp [Vec.set_val_eq])

private theorem subscribe_at {slots : Vec Slot} {i : Usize} {slot : Slot}
    (read : slots.val[i.val]? = some slot) (room : slot.listeners.val.length < Usize.max)
    (listen : Option Resume) :
    (match listen with
    | none => ok slots
    | some c => do
      let (old, write) ← Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Slot) slots i
      let listeners ← old.listeners.push c
      ok (write {old with listeners})) ⦃ after =>
        ∃ updated : Slot, updated.asked = slot.asked ∧
          updated.listeners.val = slot.listeners.val ++ listen.toList ∧
          after.val = slots.val.set i.val updated ⦄ := by
  cases listen with
  | none =>
    apply (WP.spec_ok _).mpr
    exact ⟨slot, rfl, by simp, (unchanged read).symm⟩
  | some c =>
    simp only [update_at read, bind_ok]
    step with Vec.push_spec slot.listeners c room as ⟨listeners, stored⟩
    exact ⟨{ slot with listeners }, rfl, stored, Vec.set_val_eq ..⟩

private theorem enqueue (jobs : Vec Job) (job : Option Job) (room : jobs.val.length < Usize.max) :
    (match job with
    | none => ok jobs
    | some a => jobs.push a) ⦃ after => after.val = jobs.val ++ job.toList ⦄ := by
  cases job with
  | none => simp
  | some a => exact Vec.push_spec jobs a room

private theorem dimensions {input : machine.Input} (fits : Fits input) :
    ∃ w a cells : Usize, input.terms.deref.len + 1#usize = Result.ok w ∧
      input.instructions.len * w = Result.ok a ∧ a * w = Result.ok cells ∧
      w.val = width input ∧ cells.val = capacity input := by
  have positive : 0 < width input := Nat.succ_pos _
  have cap : capacity input ≤ Usize.max := by
    have bound : capacity input ≤ period input := Nat.le_mul_of_pos_right _ positive
    have limit := fits.2
    omega
  have first : nodes input * width input ≤ Usize.max := (Nat.le_mul_of_pos_right _ positive).trans cap
  have widthRoom : width input ≤ Usize.max := (Nat.le_mul_of_pos_left _ fits.1).trans first
  have length : input.terms.deref.len.val + 1 = width input := by
    simp only [Slice.len_val, Slice.length, Vec.deref, Slice.from_val, width]
  obtain ⟨w, added, widthAt⟩ := Gate.result_witness
    (Usize.add_spec (x := input.terms.deref.len) (y := 1#usize) (length.trans_le widthRoom))
  have eq : w.val = width input := widthAt.trans length
  have count : input.instructions.len.val = nodes input := Vec.len_val _
  obtain ⟨a, mul, value⟩ := Gate.result_witness
    (Usize.mul_spec (x := input.instructions.len) (y := w) (by rw [count, eq]; exact first))
  rw [eq, count] at value
  obtain ⟨cells, total, size⟩ := Gate.result_witness
    (Usize.mul_spec (x := a) (y := w) (by rw [value, eq]; exact cap))
  rw [value, eq] at size
  exact ⟨w, a, cells, added, mul, total, eq, size⟩

/-- A charged slot appends one empty bucket or executes the next queued
job, atomically retaining the changed slot and the jobs it produced. -/
theorem step_total {S : Type} {reader : family.Source S} {extent : closure.Extent S}
    {source : S} {input : machine.Input} {s : Tables}
    (selected : Selected input) (bounds : Ready input s)
    (record : ∀ pos, reader.record source pos = .ok (recordAt input pos))
    (terms : reader.terms source = .ok input.terms.deref)
    (ground : reader.ground source = .ok input.term_ground.deref)
    (size : extent.nodes source = .ok input.instructions.len) :
    ∃ t, s.step reader extent source input.root = .ok t ∧ Tick input s t := by
  cases active : s.closed with
  | true => exact ⟨s, by simp [Tables.step, active], .idle active⟩
  | false =>
  obtain ⟨w, a, cells, addedW, mul, total, widthAt, cellAt⟩ := dimensions selected.1
  suffices valid : s.step reader extent source input.root ⦃ t => Tick input s t ⦄ from
    Gate.result_witness valid
  simp only [Tables.step, active, Bool.false_eq_true, ↓reduceIte, terms, size, bind_ok, addedW, mul, total]
  have len : s.store.bits.len.val = s.store.bits.val.length := Vec.len_val _
  split
  · rename_i growing
    have small : s.store.bits.val.length < capacity input := by rw [← len, ← cellAt]; exact growing
    have room : s.store.bits.val.length < Usize.max := by scalar_tac
    step with Vec.push_spec s.store.bits false room as ⟨bits, bitsAt⟩
    apply WP.spec_bind (Vec.push_spec s.slots blank (by rwa [bounds.aligned]))
    intro slots slotsAt
    rw [WP.spec_ok]
    exact .grow active small bitsAt slotsAt rfl rfl rfl
  · rename_i large
    have full : s.store.bits.val.length = capacity input := by
      refine le_antisymm bounds.size ?_
      rw [← len, ← cellAt]
      exact (UScalar.le_equiv _ _).mp (le_of_not_gt large)
    have ready := bounds.cursor active
    let j := s.jobs.val[s.next.val]
    have read : s.jobs.val[s.next.val]? = some j := List.getElem?_eq_getElem ready
    have inQueue : j ∈ pending s := by
      apply List.mem_iff_getElem?.mpr
      exact ⟨0, by simp [pending, read]⟩
    obtain ⟨valid, digit⟩ := bounds.task j inQueue
    have insideBits : index input j < s.store.bits.val.length := by
      rw [full]
      exact row_bound (row_bound valid.1 valid.2.1) valid.2.2
    have addressIn : key w.val (focus input j).1 (focus input j).2.1 (focus input j).2.2 < Usize.max := by
      rw [widthAt]
      exact insideBits.trans_le (Vec.len_ineq _)
    obtain ⟨_, _, _, k, ra, rb, rc, rd, addressAt⟩ :=
      address_exact (by rw [widthAt]; exact Nat.succ_pos _) addressIn
    rw [widthAt] at addressAt
    change k.val = index input j at addressAt
    rw [← addressAt] at insideBits
    have insideSlots : k.val < s.slots.val.length := by rwa [bounds.aligned]
    let slot := s.slots.val[k.val]
    let hit := s.store.bits.val[k.val]
    have slotAt : s.slots.val[k.val]? = some slot := List.getElem?_eq_getElem insideSlots
    have knownAt : s.store.bits.val[k.val]? = some hit := List.getElem?_eq_getElem insideBits
    obtain ⟨e, executed, event⟩ := run_exact selected.2.1 widthAt terms ground record valid digit slot hit
    rw [read_at read, bind_ok, target_exact, bind_ok]
    change WP.spec (Aeneas.Std.bind _ _) _
    unfold focus at ra rb rd
    rw [ra, bind_ok, rb, bind_ok, rc, bind_ok, rd, bind_ok, read_at slotAt, bind_ok,
      read_at knownAt, bind_ok, executed, bind_ok]
    apply WP.spec_bind (ask_at slotAt e.ask)
    intro marked markedAt
    apply WP.spec_bind (emit_at knownAt e.emit)
    intro bits wrote
    have markedRead : marked.val[k.val]? = some { slot with asked := slot.asked || e.ask } := by
      rw [markedAt, List.getElem?_set_self insideSlots]
    apply WP.spec_bind (subscribe_at markedRead (bounds.listeners slot (List.getElem_mem insideSlots)) e.listen)
    rintro slots ⟨updated, asked, listeners, stored⟩
    rw [markedAt, List.set_set] at stored
    have room := bounds.room
    apply WP.spec_bind (enqueue s.jobs e.first (by omega))
    intro middle first
    have space : middle.val.length < Usize.max := by
      rw [first, List.length_append]
      cases e.first <;> simp <;> omega
    apply WP.spec_bind (enqueue middle e.second space)
    intro jobs last
    rw [first, List.append_assoc] at last
    step with Usize.add_spec (x := s.next) (y := 1#usize) (by scalar_tac) as ⟨next, succ⟩
    refine .work active full read valid digit ?_ event
    rw [← addressAt]
    refine ⟨slotAt, knownAt, ⟨updated, asked, listeners, stored⟩, wrote, last, succ, ?_⟩
    change decide (next = jobs.len) = true ↔ next.val = jobs.val.length
    rw [decide_eq_true_eq]
    exact ⟨fun h => h ▸ Vec.len_val _, fun h => UScalar.eq_of_val_eq (h.trans (Vec.len_val _).symm)⟩

end RwLogVerified.Closure
