import RwLogVerified.ClosureTick
import RwLogVerified.ClosureInsert
import RwLogVerified.ClosureArithmetic
import RwLogVerified.ClosureLookup

/-! Totality and the exact store effect of one extracted closure step. -/
namespace RwLogVerified.Closure

open Aeneas Aeneas.Std Result rwlog_certificate rwlog_driver closure
open alloc.vec (Vec)

private theorem returned {α : Type} {m : Result α} {p : α → Prop} (checked : WP.spec m p) :
    ∃ value, m = .ok value ∧ p value := by
  induction m using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp checked⟩
  | vis effect resume => simp at checked
  | div => simp at checked

private theorem max_value : core.num.Usize.MAX.val = Usize.max :=
  UScalar.ofNatCore_val_eq _

private theorem left_bound {n w : Nat} (pos : 0 < w) : n ≤ n * w :=
  Nat.le_mul_of_pos_right _ pos

private theorem width_room {input : machine.Input} (fits : Fits input) :
    width input ≤ period input := by
  have pos : 0 < width input := Nat.succ_pos _
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos fits.1 pos) pos)

private theorem effect_exact {input : machine.Input} {s : Tables} {i x y m k : Usize}
    {event : Bool} {hit : Prop} (fits : Fits input) (bounds : Bounds input s)
    (full : s.store.bits.val.length = capacity input)
    (here : At input s i x y m) (address : k.val = key (width input) i x y)
    (fired : event = true ↔ hit) :
    ∃ store new, (if event then do
      let (fresh, next) ← s.store.insert k
      let changed ← if fresh then ok true else ok s.changed
      ok (next, changed)
    else ok (s.store, s.changed)) = .ok (store, s.changed || new) ∧
      Update (width input) s.store store i x y new hit := by
  cases event with
  | false =>
    exact ⟨s.store, false, by simp, .inl ⟨rfl, rfl, fun h => by cases fired.mpr h⟩⟩
  | true =>
    have room : k.val < s.store.bits.val.length := by
      have earlier := bounds.cursor fits
      rw [here.pos, position, ← address, period, ← full] at earlier
      exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) earlier)
    obtain ⟨fresh, next, insert, effect⟩ := insert_exact here.left here.right address room
    rcases effect with ⟨rfl, rfl, stored⟩ | ⟨rfl, changed⟩
    · exact ⟨s.store, false, by simp [insert], .inl ⟨rfl, rfl, fun _ => stored⟩⟩
    · exact ⟨next, true, by simp [insert], .inr ⟨rfl, fired.mp rfl, changed⟩⟩

theorem checks {input : machine.Input} {w n : Usize}
    (widthAt : w.val = width input) (count : n.val = nodes input) :
    ∃ a b c : Usize, core.num.Usize.MAX / w = Result.ok a ∧ a / w = Result.ok b ∧ b / w = Result.ok c ∧
      (¬ n > c ↔ period input ≤ Usize.max) := by
  have pos : 0 < w.val := by rw [widthAt]; exact Nat.succ_pos _
  obtain ⟨a, ra, ha⟩ := returned (Usize.div_spec core.num.Usize.MAX pos.ne')
  obtain ⟨b, rb, hb⟩ := returned (Usize.div_spec a pos.ne')
  obtain ⟨c, rc, hc⟩ := returned (Usize.div_spec b pos.ne')
  refine ⟨a, b, c, ra, rb, rc, ?_⟩
  change ¬ c < n ↔ _
  rw [UScalar.lt_equiv, Nat.not_lt, hc, hb, ha, max_value, Nat.le_div_iff_mul_le pos,
    Nat.le_div_iff_mul_le pos, Nat.le_div_iff_mul_le pos, count, widthAt]
  rfl

private theorem products {input : machine.Input} {w n : Usize}
    (widthAt : w.val = width input) (count : n.val = nodes input) (fits : Fits input) :
    ∃ a cells total : Usize, n * w = Result.ok a ∧ a * w = Result.ok cells ∧ cells * w = Result.ok total ∧
      cells.val = capacity input ∧ total.val = period input := by
  have pos : 0 < width input := Nat.succ_pos _
  have cap : capacity input ≤ Usize.max := (left_bound pos).trans fits.2
  have small : nodes input * width input ≤ Usize.max := (left_bound pos).trans cap
  obtain ⟨a, ra, ha⟩ := returned (Usize.mul_spec (x := n) (y := w) (by rw [count, widthAt]; exact small))
  obtain ⟨cells, rb, hb⟩ := returned (Usize.mul_spec (x := a) (y := w)
    (by rw [ha, count, widthAt]; exact cap))
  rw [ha, count, widthAt] at hb
  change cells.val = capacity input at hb
  obtain ⟨total, rc, hc⟩ := returned (Usize.mul_spec (x := cells) (y := w)
    (by rw [hb, widthAt]; exact fits.2))
  rw [hb, widthAt] at hc
  exact ⟨a, cells, total, ra, rb, rc, hb, hc⟩

/-- Each execution either stutters at a terminal state, rejects an ineligible
input, grows the bit store, or visits one tuple of the closure schedule. -/
theorem step_total {S : Type} {reader : family.Source S} {extent : closure.Extent S}
    {source : S} {input : machine.Input} {s : closure.Tables} (bounds : Bounds input s)
    (record : ∀ pos, reader.record source pos = .ok (recordAt input pos))
    (terms : reader.terms source = .ok input.terms.deref)
    (ground : reader.ground source = .ok input.term_ground.deref)
    (size : extent.nodes source = .ok input.instructions.len) :
    ∃ t, s.step reader extent source = .ok t ∧ Tick input s t := by
  cases closed : s.closed with
  | true => exact ⟨s, by simp [Tables.step, closed], .idle (.inl closed)⟩
  | false =>
  cases declined : s.declined with
  | true => exact ⟨s, by simp [Tables.step, closed, declined], .idle (.inr declined)⟩
  | false =>
  have active : ¬ s.closed = true := by simp [closed]
  have enabled : ¬ s.declined = true := by simp [declined]
  simp only [Tables.step, ite_eq_right active, ite_eq_right enabled, size, terms, bind_ok]
  have count : input.instructions.len.val = nodes input := Vec.len_val _
  have length : input.terms.deref.len.val = input.terms.val.length := by
    simp only [Slice.len_val, Slice.length, Vec.deref, Slice.from_val]
  by_cases zero : input.instructions.len = 0#usize
  · rw [ite_eq_left zero]
    refine ⟨_, rfl, .reject fun good => ?_⟩
    have nonempty := good.1.1
    rw [zero] at count
    simp at count
    omega
  rw [ite_eq_right zero]
  have positive : 0 < nodes input := Nat.pos_of_ne_zero fun h =>
    zero (UScalar.eq_of_val_eq (by rw [count, h]; rfl))
  by_cases maxed : input.terms.deref.len = core.num.Usize.MAX
  · rw [ite_eq_left maxed]
    refine ⟨_, rfl, .reject fun good => ?_⟩
    have fits := (width_room good.1).trans good.1.2
    rw [maxed, max_value] at length
    unfold width at fits
    omega
  rw [ite_eq_right maxed]
  have room : input.terms.deref.len.val + (1#usize).val ≤ Usize.max := by
    have upper : input.terms.val.length ≤ Usize.max := input.terms.property
    have lt : input.terms.deref.len.val ≠ Usize.max :=
      fun eq => maxed (UScalar.eq_of_val_eq (eq.trans max_value.symm))
    simp only [show (1#usize).val = 1 from rfl]
    omega
  obtain ⟨w, added, widthAt⟩ := returned (Usize.add_spec room)
  rw [length] at widthAt
  change w.val = width input at widthAt
  obtain ⟨a, b, limit, ra, rb, rc, allowed⟩ := checks widthAt count
  simp only [added, ra, rb, rc, bind_ok]
  by_cases exceeds : input.instructions.len > limit
  · rw [ite_eq_left exceeds]
    exact ⟨_, rfl, .reject fun good => allowed.mpr good.1.2 exceeds⟩
  rw [ite_eq_right exceeds]
  have fits : Fits input := ⟨positive, allowed.mp exceeds⟩
  obtain ⟨row, cells, total, rowAt, cellsAt, totalAt, cap, len⟩ := products widthAt count fits
  simp only [rowAt, cellsAt, bind_ok]
  have current : s.store.bits.len.val = s.store.bits.val.length := Vec.len_val _
  by_cases small : s.store.bits.len < cells
  · rw [ite_eq_left small]
    rw [UScalar.lt_equiv, current, cap] at small
    have pos : 0 < width input := Nat.succ_pos _
    have space : s.store.bits.val.length < Usize.max :=
      small.trans_le ((left_bound pos).trans fits.2)
    obtain ⟨next, pushed, appended⟩ := returned (Vec.push_spec s.store.bits false space)
    simp only [pushed, bind_ok]
    exact ⟨_, rfl, .grow fits small ⟨closed, declined⟩ appended⟩
  rw [ite_eq_right small]
  rw [UScalar.lt_equiv, current, cap] at small
  have full := Nat.le_antisymm bounds.size (Nat.le_of_not_gt small)
  obtain ⟨k, ix, i, x, y, m, dk, dix, di, mx, my, mm, address, here⟩ :=
    decode_cursor fits bounds widthAt
  simp only [dk, dix, di, mx, my, mm, record, bind_ok]
  cases read : recordAt input i with
  | none =>
    refine ⟨_, rfl, .reject fun good => ?_⟩
    obtain ⟨_, found, _⟩ := good.2 i here.node
    rw [read] at found
    cases found
  | some r =>
  obtain ⟨yes, checked, correct⟩ := admissible_exact input r
  simp only [ground, checked, bind_ok]
  by_cases accepted : yes = true
  case neg =>
    rw [ite_eq_right accepted]
    refine ⟨_, rfl, .reject fun good => ?_⟩
    obtain ⟨_, found, valid⟩ := good.2 i here.node
    cases Option.some.inj (read.symm.trans found)
    exact accepted (correct.mpr valid)
  rw [ite_eq_left accepted]
  have layout : s.store.bits.val.length = nodes input * w.val * w.val := by
    rw [widthAt]
    exact full
  obtain ⟨hit, fired, exactHit⟩ := fires_exact layout r x y m
  rw [widthAt] at exactHit
  obtain ⟨store, fresh, update, effect⟩ := effect_exact fits bounds full here address exactHit
  have nextRoom : s.next.val + (1#usize).val ≤ Usize.max :=
    (bounds.cursor fits).trans_le fits.2
  obtain ⟨next, increment, nextAt⟩ := returned (Usize.add_spec nextRoom)
  change next.val = s.next.val + 1 at nextAt
  rw [fired, bind_ok, update, bind_ok]
  simp only [increment, totalAt, bind_ok]
  by_cases endOfPass : next = total
  · simp only [ite_eq_left endOfPass]
    have endAt : s.next.val + 1 = period input := by rw [← nextAt, endOfPass, len]
    refine ⟨_, rfl, .visit fits full ⟨closed, declined⟩ here read (correct.mp accepted)
      effect rfl declined (.inr ⟨endAt, rfl, rfl, ?_⟩)⟩
    simp
  simp only [ite_eq_right endOfPass]
  have earlier : s.next.val + 1 < period input := by
    have cursor := bounds.cursor fits
    have different : next.val ≠ total.val := fun eq => endOfPass (UScalar.eq_of_val_eq eq)
    omega
  exact ⟨_, rfl, .visit fits full ⟨closed, declined⟩ here read (correct.mp accepted)
    effect rfl declined (.inl ⟨earlier, nextAt, rfl, closed⟩)⟩

end RwLogVerified.Closure
