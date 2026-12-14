import RwLogVerified.ClosureTick

/-! Space and work bounds of the extracted saturation loop. Growing the store
charges one slot per cell. Every non-final sweep installs at least one new
fact, so at most one sweep per cell plus a final unchanged sweep is needed. -/
namespace RwLogVerified.Closure
open Aeneas Aeneas.Std rwlog_certificate rwlog_driver closure

def limit (input : machine.Input) : Nat := capacity input + (capacity input + 1) * period input

/-- Reserve the first insertion in the current sweep to pay for its restart. -/
def rank (input : machine.Input) (s : Tables) : Nat :=
  s.store.bits.val.length +
  (s.store.bits.val.count true - s.changed.toNat) * period input + s.next.val

def ValidChange (s : Tables) : Prop :=
  s.changed = true → 0 < s.store.bits.val.count true

variable {input : machine.Input} {s t : Tables}

private theorem period_pos (fits : Fits input) : 0 < period input := by
  have w : 0 < width input := Nat.succ_pos _
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos fits.1 w) w) w

theorem init_bounds (init : Tables.new = .ok s) : Bounds input s := by
  simp only [Tables.new, Store.new, bind_ok] at init
  cases Result.ok_injective init
  constructor
  · simp [alloc.vec.Vec.new]
  · simp [alloc.vec.Vec.new]
  · intro fits
    exact period_pos fits

theorem init_rank (init : Tables.new = .ok s) : rank input s = 0 := by
  simp only [Tables.new, Store.new, bind_ok] at init
  cases Result.ok_injective init
  simp [rank, alloc.vec.Vec.new]

theorem init_change (init : Tables.new = .ok s) : ValidChange s := by
  simp only [Tables.new, Store.new, bind_ok] at init
  cases Result.ok_injective init
  simp [ValidChange]

private theorem visit_writes {a b : Store} {w : Nat} {i x y : Usize} {new : Bool} {hit : Prop}
    (write : Update w a b i x y new hit) :
    b.bits.val.length = a.bits.val.length ∧
      b.bits.val.count true = a.bits.val.count true + new.toNat := by
  rcases write with ⟨rfl, rfl, _⟩ | ⟨rfl, _, length, count, _⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨length, count⟩

theorem tick_bounds (bounds : Bounds input s) (tick : Tick input s t) : Bounds input t := by
  cases tick with
  | idle => exact bounds
  | reject => exact ⟨bounds.size, bounds.filling, bounds.cursor⟩
  | grow _ small _ pushed =>
    obtain ⟨zero, unchanged, empty⟩ := bounds.filling small
    constructor
    · simpa [pushed] using small
    · simp [pushed, zero, unchanged, empty]
    · exact bounds.cursor
  | visit fits full _ _ _ _ effect saved _ advance =>
    have size : t.store.bits.val.length = capacity input := by
      rw [saved, (visit_writes effect).1, full]
    refine ⟨size.le, fun h => (Nat.ne_of_lt h size).elim, ?_⟩
    intro _
    rcases advance with ⟨less, inc, _⟩ | ⟨_, reset, _⟩
    · exact inc.symm ▸ less
    · rw [reset]
      exact period_pos fits

theorem tick_change (_bounds : Bounds input s) (tick : Tick input s t) (valid : ValidChange s) : ValidChange t := by
  cases tick with
  | idle | reject => exact valid
  | grow _ _ _ pushed => simpa [ValidChange, pushed] using valid
  | visit _ _ _ _ _ _ effect saved _ advance =>
    intro changed
    rw [saved, (visit_writes effect).2]
    rcases advance with ⟨_, _, flag, _⟩ | ⟨_, _, flag, _⟩
    · rcases Bool.or_eq_true_iff.mp (flag.symm.trans changed) with previous | fresh
      · exact Nat.lt_of_lt_of_le (valid previous) (Nat.le_add_right _ _)
      · simp [fresh]
    · simp [flag] at changed

theorem rank_lt (fits : Fits input) (bounds : Bounds input s)
    (_active : s.closed = false ∧ s.declined = false) : rank input s < limit input := by
  have count : s.store.bits.val.count true ≤ capacity input :=
    (List.count_le_length ..).trans bounds.size
  have mul := Nat.mul_le_mul_right (period input)
    ((Nat.sub_le (s.store.bits.val.count true) s.changed.toNat).trans count)
  have size := bounds.size
  have cursor := bounds.cursor fits
  unfold rank limit
  rw [Nat.succ_mul]
  omega

theorem tick_rank (bounds : Bounds input s) (tick : Tick input s t)
    (active : s.closed = false ∧ s.declined = false)
    (next : t.closed = false ∧ t.declined = false) (valid : ValidChange s) :
    rank input s < rank input t := by
  cases tick with
  | idle done => simp [active.1, active.2] at done
  | reject => cases next.2
  | grow _ small _ pushed =>
    obtain ⟨zero, unchanged, empty⟩ := bounds.filling small
    simp [rank, pushed, zero, unchanged, empty]
  | @visit i x y m r store new _ fits full _ _ _ _ effect saved _ advance =>
    obtain ⟨length, count⟩ := visit_writes effect
    unfold rank
    rw [saved, length, count]
    rcases advance with ⟨_, inc, flag, _⟩ | ⟨last, reset, flag, terminal⟩
    · have le : s.store.bits.val.count true - s.changed.toNat ≤
          s.store.bits.val.count true + new.toNat - t.changed.toNat := by
        rw [flag]
        cases s.changed <;> cases new <;> simp
      have mul := Nat.mul_le_mul_right (period input) le
      omega
    · have increase : s.store.bits.val.count true - s.changed.toNat + 1 ≤
          s.store.bits.val.count true + new.toNat - t.changed.toNat := by
        rw [flag]
        have changed : s.changed = true ∨ new = true := by
          cases old : s.changed <;> simp [old, next.1] at terminal ⊢
          assumption
        rcases changed with old | added
        · have nonzero := valid old
          rw [old]
          simp only [Bool.toNat_true, Bool.toNat_false]
          omega
        · simp [added]
      have mul := Nat.mul_le_mul_right (period input) increase
      rw [Nat.succ_mul] at mul
      omega

end RwLogVerified.Closure
