import RwLogVerified.DemandEvents
import RwLogVerified.DemandLeaf

/-! Exact effects of the extracted demand dispatcher, including cursor
arithmetic and the short cut for previously solved premises. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver
open rwlog_driver.demand (Job Slot)

private theorem increment {x : Usize} (room : x.val < Usize.max) :
    ∃ next : Usize, x + 1#usize = Result.ok next ∧ next.val = x.val + 1 :=
  Gate.result_witness (Usize.add_spec (x := x) (y := 1#usize) room)

private theorem increment_below {x w : Usize} (inside : x.val < w.val) :
    ∃ next : Usize, x + 1#usize = Result.ok next ∧ next.val = x.val + 1 :=
  increment (lt_of_lt_of_le inside (by scalar_tac))

theorem target_exact (input : machine.Input) (j : Job) :
    demand.target j input.root = .ok (focus input j) := by cases j <;> rfl

private theorem resume_exact (r : Resume) : demand.resume r = .ok (resume r) := by
  obtain ⟨h, k⟩ := r
  cases k <;> rfl

variable {S : Type} {reader : family.Source S} {s : S} {input : machine.Input} {w : Usize}

theorem join_exact (records : ∀ i, reader.record s i = .ok (recordAt input i)) (head a b : Key) :
    demand.join reader s head a b = .ok
      (if rightFirst input b.1 then demandRule head b (some a) else demandRule head a (some b)) := by
  obtain ⟨i,x,y⟩ := b
  cases stored : recordAt input i with
  | none => simp [demand.join, records, stored, rightFirst, demand.rule, demandRule]
  | some record =>
    obtain ⟨op,l,r,f,g⟩ := record
    simp [demand.join, records, stored, rightFirst, demand.rule, demandRule]
    split
    · simp +decide
    · rename_i other
      simp [show op ≠ 1#u8 from other]

private theorem expand_exact (widthAt : w.val = width input)
    (terms : reader.terms s = .ok input.terms.deref) (ground : reader.ground s = .ok input.term_ground.deref)
    (records : ∀ i, reader.record s i = .ok (recordAt input i))
    {k : Key} {m : Usize} {r : RelationalSource.Record} (read : recordAt input k.1 = some r)
    (digit : m.val < width input) (slot : Slot) (known : Bool) :
    ∃ e, demand.expand reader s w k m r = .ok e ∧ Event input slot known (.Expand k m) e := by
  obtain ⟨i,x,y⟩ := k
  obtain ⟨op,a,b,first,last⟩ := r
  obtain ⟨hit, leafAt⟩ := Demand.accepts_total input.terms.deref input.term_ground.deref a b x y
  obtain ⟨next, advanced, succ⟩ := increment_below (w := w) (widthAt.symm ▸ digit)
  let more := if next < w then some next else none
  have cursor : Digit (width input) m more := by
    unfold more
    split
    next before => exact ⟨succ, widthAt ▸ (UScalar.lt_equiv _ _).mp before⟩
    next final =>
      rw [UScalar.lt_equiv, widthAt] at final
      change m.val + 1 = width input
      omega
  refine ⟨_, ?_, .expand (leafHit := hit) read cursor (fun _ => leafAt)⟩
  simp [demand.expand, terms, ground, leafAt, advanced, join_exact records, demand.rule,
    demand.schedule, expansion, spawn, demandRule]
  split
  · cases hit <;> simp +decide
  · simp +decide
  · simp +decide
  · by_cases lt : next.val < w.val <;> simp +decide [more, lt]
  · simp +decide
  · simp +decide
  · rename_i h1 h2 h3 h4 h5 h6
    simp only [ite_eq_right (show op ≠ 1#u8 from h1), ite_eq_right (show op ≠ 2#u8 from h2),
      ite_eq_right (show op ≠ 3#u8 from h3), ite_eq_right (show op ≠ 4#u8 from h4),
      ite_eq_right (show op ≠ 5#u8 from h5), ite_eq_right (show op ≠ 6#u8 from h6)]

/-- Every successful dispatch follows the event rules. No separate cursor
bound is needed for waking a listener because the read precedes the increment. -/
theorem run_exact {j : Job} (eligible : Eligible input) (widthAt : w.val = width input)
    (terms : reader.terms s = .ok input.terms.deref) (ground : reader.ground s = .ok input.term_ground.deref)
    (records : ∀ i, reader.record s i = .ok (recordAt input i)) (valid : inside input (focus input j))
    (digit : ∀ k m, j = .Expand k m → m.val < width input) (slot : Slot) (known : Bool) :
    ∃ e, demand.run reader s w input.root j slot known = .ok e ∧ Event input slot known j e := by
  cases j with
  | Roots x y =>
    have hx : x.val < width input := valid.2.1
    have hy : y.val < width input := valid.2.2
    obtain ⟨b, ystep, byNext⟩ := increment_below (w := w) (widthAt.symm ▸ hy)
    simp only [demand.run, ystep, bind_ok]
    by_cases h : b < w
    · rw [ite_eq_left h, bind_ok]
      have bound : b.val < width input := widthAt ▸ (UScalar.lt_equiv _ _).mp h
      exact ⟨_, rfl, .roots (more := some (.Roots x b)) ⟨hx, bound, by omega⟩⟩
    rw [ite_eq_right h]
    rw [UScalar.lt_equiv, widthAt] at h
    have last : y.val + 1 = width input := by omega
    obtain ⟨a, xstep, axNext⟩ := increment_below (w := w) (widthAt.symm ▸ hx)
    rw [xstep, bind_ok]
    by_cases h : a < w
    · rw [ite_eq_left h, bind_ok]
      have bound : a.val < width input := widthAt ▸ (UScalar.lt_equiv _ _).mp h
      refine ⟨_, rfl, .roots (more := some (.Roots a 0#usize)) ⟨bound, Nat.succ_pos _, ?_⟩⟩
      rw [axNext, Nat.succ_mul, Nat.add_assoc (x.val * width input) y.val, last]
      rfl
    rw [ite_eq_right h, bind_ok]
    rw [UScalar.lt_equiv, widthAt] at h
    exact ⟨_, rfl, .roots (more := none) ⟨by omega, last⟩⟩
  | Expand k m =>
    obtain ⟨r, read, _⟩ := eligible k.1 valid.1
    have ready := expand_exact widthAt terms ground records (k := k) read (digit k m rfl) slot known
    obtain ⟨i,x,y⟩ := k
    change recordAt input i = some r at read
    simpa [demand.run, records, read] using ready
  | Need k c =>
    refine ⟨_, ?_, .need k c⟩
    cases known <;> cases asked : slot.asked <;> cases c <;>
      simp [demand.run, asked, resume_exact]
  | Emit k =>
    refine ⟨_, ?_, .emit k⟩
    cases known <;> rfl
  | Wake k i =>
    simp only [demand.run, StorageRead.read_vec, bind_ok]
    cases found : slot.listeners.val[i.val]? with
    | none => exact ⟨_, rfl, .endWake found⟩
    | some r =>
      have room := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).choose slot.listeners.property
      obtain ⟨next, advanced, succ⟩ := increment room
      exact ⟨_, by simp only [resume_exact, advanced, bind_ok]; rfl, .wake found succ⟩

end RwLogVerified.Closure
