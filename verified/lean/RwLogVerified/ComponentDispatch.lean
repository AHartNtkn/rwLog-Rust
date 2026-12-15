import RwLogVerified.DemandSelect

/-! The extracted dispatch scan accepts exactly the eligible tapes with a back edge. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate rwlog_driver
open CombinedService (PlanTape)
open Closure
open alloc.vec (Vec)

private theorem flag (r : RelationalSource.Record) (i : Usize) (cycle : Bool) :
    ∃ new : Bool,
      (if r.1 = 6#u8 then if r.2.1 ≥ i then ok true else ok cycle else ok cycle) = ok new ∧
      (new = true ↔ cycle = true ∨ (r.1 = 6#u8 ∧ i ≤ r.2.1)) := by
  split_ifs <;> exact ⟨_, rfl, by simp_all⟩

private abbrev Progress := Vec Bool × Bool × Bool × Bool × Usize
private abbrev Summary := Vec Bool × Bool × Bool × Bool

private def Finished (input : machine.Input) (out : Summary) :=
  let (bits,cycle,ground,right) := out
  Scan input (nodes input) bits.val cycle ground right ∨ (cycle = false ∧ ¬ Eligible input)

private theorem scan_exact (s : PlanTape) :
    select.recursive_loop Factor.reader s s.admitted.protected.reference.input.instructions.len
      (Vec.new Bool) false true true 0#usize ⦃ Finished s.admitted.protected.reference.input ⦄ := by
  let input := s.admitted.protected.reference.input
  have count : input.instructions.len.val = nodes input := Vec.len_val _
  have record : ∀ pos, Factor.reader.record s pos = .ok (recordAt input pos) :=
    RelationalSource.plan_record_exact s.admitted.protected
  have groundAt : Factor.reader.ground s = .ok input.term_ground.deref := rfl
  unfold select.recursive_loop
  apply loop.spec_decr_nat (fun state : Progress => nodes input - state.2.2.2.2.val)
    (fun (bits,cycle,ground,right,i) => Scan input i.val bits.val cycle ground right)
  · rintro ⟨bits,cycle,ground,right,i⟩ prior
    dsimp only at prior ⊢
    unfold select.recursive_loop.body
    by_cases active : i < input.instructions.len
    case neg =>
      rw [ite_eq_right active]
      rw [UScalar.lt_equiv, count] at active
      have last := Nat.le_antisymm prior.bound (Nat.le_of_not_gt active)
      rw [last] at prior
      exact (WP.spec_ok _).mpr (.inl prior)
    rw [ite_eq_left active, record, bind_ok]
    rw [UScalar.lt_equiv, count] at active
    cases read : recordAt input i with
    | none =>
      apply (WP.spec_ok _).mpr
      refine .inr ⟨rfl, fun eligible => ?_⟩
      obtain ⟨_, found, _⟩ := eligible i active
      rw [read] at found
      cases found
    | some r =>
      obtain ⟨yes, checked, correct⟩ := supported_exact s r
      simp only [checked, bind_ok]
      by_cases accepted : yes = true
      case neg =>
        rw [ite_eq_right accepted]
        apply (WP.spec_ok _).mpr
        refine .inr ⟨rfl, fun eligible => ?_⟩
        obtain ⟨_, found, valid⟩ := eligible i active
        cases Option.some.inj (read.symm.trans found)
        exact accepted (correct.mpr valid)
      rw [ite_eq_left accepted]
      obtain ⟨new, update, eqCycle⟩ := flag r i cycle
      obtain ⟨g, admiss, exactGround⟩ := admissible_exact input r
      obtain ⟨b, rightAt, exactRight⟩ := right_exact s r
      obtain ⟨bit, bounded, rule⟩ := bounded_exact bits exactGround
      have room : i.val + (1#usize).val ≤ Usize.max := active.trans_le input.instructions.property
      obtain ⟨next, added, increment⟩ := Gate.result_witness (Usize.add_spec room)
      change next.val = i.val + 1 at increment
      have space : bits.val.length < Usize.max := by rw [prior.size]; exact room
      obtain ⟨extended, pushed, appended⟩ := Gate.result_witness (Vec.push_spec bits bit space)
      have extendedAt := prior.extend active read (correct.mp accepted) eqCycle
        (g := ground && g) (l := right && b) (by simp [exactGround]) (by simp [input, exactRight]) rule
      have stepG : (if ground then ok g else ok false) = ok (ground && g) := by cases ground <;> rfl
      have stepL : (if right then select.right_leaf Factor.reader s r else ok false) =
          ok (right && b) := by cases right <;> simp [rightAt]
      change WP.spec (do
        let edge ← if r.1 = 6#u8 then if r.2.1 ≥ i then ok true else ok cycle else ok cycle
        let marked ← Factor.reader.ground s
        let grounded ← closure.admissible marked r
        let all ← if ground then ok grounded else ok false
        let leaves ← if right then select.right_leaf Factor.reader s r else ok false
        let value ← select.bounded bits.deref r grounded
        let pushedBits ← bits.push value
        let cursor ← i + 1#usize
        ok (cont (pushedBits, edge, all, leaves, cursor) : ControlFlow Progress Summary)) _
      rw [update, bind_ok, groundAt, bind_ok, admiss, bind_ok, stepG, bind_ok,
        stepL, bind_ok, bounded, bind_ok, pushed, bind_ok, added, bind_ok]
      apply (WP.spec_ok _).mpr
      dsimp only
      exact ⟨by rw [increment, appended]; exact extendedAt, by omega⟩
  · exact Scan.empty input

private theorem checks {input : machine.Input} {w n : Usize}
    (widthAt : w.val = width input) (count : n.val = nodes input) :
    ∃ a b c limit : Usize, core.num.Usize.MAX / w = Result.ok a ∧ a / w = Result.ok b ∧
      b / w = Result.ok c ∧ c / 32#usize = Result.ok limit ∧
      (¬ n > limit ↔ 32 * period input ≤ Usize.max) := by
  have pos : 0 < w.val := by rw [widthAt]; exact Nat.succ_pos _
  obtain ⟨a, ra, ha⟩ := Gate.result_witness (Usize.div_spec core.num.Usize.MAX pos.ne')
  obtain ⟨b, rb, hb⟩ := Gate.result_witness (Usize.div_spec a pos.ne')
  obtain ⟨c, rc, hc⟩ := Gate.result_witness (Usize.div_spec b pos.ne')
  obtain ⟨limit, rd, hd⟩ := Gate.result_witness (Usize.div_spec c (y := 32#usize) (by decide))
  refine ⟨a, b, c, limit, ra, rb, rc, rd, ?_⟩
  change ¬ limit < n ↔ _
  have maxVal : core.num.Usize.MAX.val = Usize.max := UScalar.ofNatCore_val_eq _
  rw [UScalar.lt_equiv, Nat.not_lt, hd, hc, hb, ha, maxVal, show (32#usize).val = 32 from rfl,
    Nat.le_div_iff_mul_le (by decide : 0 < 32), Nat.le_div_iff_mul_le pos,
    Nat.le_div_iff_mul_le pos, Nat.le_div_iff_mul_le pos, count, widthAt, period, capacity,
    Nat.mul_comm (nodes input) 32, Nat.mul_assoc 32, Nat.mul_assoc 32, Nat.mul_assoc 32]

private theorem choose {input : machine.Input} {bits : Vec Bool} {cycle ground right : Bool}
    (finished : Finished input (bits, cycle, ground, right)) :
    ∃ chosen : Bool, (if cycle then
      if ground then ok true else if right then select.marked bits.deref input.root else ok false
      else ok false) = ok chosen ∧
      (chosen = true ↔ Eligible input ∧ BackEdge input ∧
        (AllGround input ∨ RightLeaves input ∧ Bounded input input.root)) := by
  rcases finished with scanned | ⟨rfl, rejected⟩
  · obtain ⟨bit, lookup, meaning⟩ := bit_exact bits input.root
    rw [← scanned.accept meaning]
    cases cycle <;> cases ground <;> cases right <;> simp [lookup]
  · exact ⟨false, rfl, by simp [rejected]⟩

theorem dispatch (s : PlanTape) :
    ∃ b, select.recursive Factor.reader extent s s.admitted.protected.reference.input.root = .ok b ∧
      (b = true ↔ Selected s.admitted.protected.reference.input) := by
  let input := s.admitted.protected.reference.input
  have size : extent.nodes s = .ok input.instructions.len := rfl
  have terms : Factor.reader.terms s = .ok input.terms.deref := rfl
  have count : input.instructions.len.val = nodes input := Vec.len_val _
  have length : input.terms.deref.len.val = input.terms.val.length := by
    simp only [Slice.len_val, Slice.length, Vec.deref, Slice.from_val]
  have maxVal : core.num.Usize.MAX.val = Usize.max := UScalar.ofNatCore_val_eq _
  simp only [select.recursive, size, terms, bind_ok]
  by_cases maxed : input.terms.deref.len = core.num.Usize.MAX
  · rw [ite_eq_left maxed]
    refine ⟨false, rfl, (by intro h; cases h), fun selected => ?_⟩
    have fit : Fits input := selected.1
    have pos : 0 < width input := Nat.succ_pos _
    have room : width input ≤ period input :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos fit.1 pos) pos)
    have upper := fit.2
    rw [maxed, maxVal] at length
    unfold width at room
    omega
  rw [ite_eq_right maxed]
  have room : input.terms.deref.len.val + (1#usize).val ≤ Usize.max := by
    have upper : input.terms.val.length ≤ Usize.max := input.terms.property
    have lt : input.terms.deref.len.val ≠ Usize.max :=
      fun eq => maxed (UScalar.eq_of_val_eq (eq.trans maxVal.symm))
    simp only [show (1#usize).val = 1 from rfl]
    omega
  obtain ⟨w, added, widthAt⟩ := Gate.result_witness (Usize.add_spec room)
  rw [length] at widthAt
  change w.val = width input at widthAt
  obtain ⟨a, b, c, limit, ra, rb, rc, rd, allowed⟩ := checks widthAt count
  simp only [added, ra, rb, rc, rd, bind_ok]
  by_cases exceeds : input.instructions.len > limit
  · rw [ite_eq_left exceeds]
    exact ⟨false, rfl, (by intro h; cases h),
      fun selected => (allowed.mpr selected.1.2 exceeds).elim⟩
  rw [ite_eq_right exceeds]
  obtain ⟨⟨bits, cycle, ground, right⟩, run, post⟩ := Gate.result_witness (scan_exact s)
  obtain ⟨chosen, out, exactChoice⟩ := choose post
  rw [run, bind_ok]
  refine ⟨chosen, out, ?_⟩
  rw [exactChoice]
  refine ⟨fun recurs => ⟨⟨?_, allowed.mp exceeds⟩, recurs⟩, fun selected => selected.2⟩
  obtain ⟨i, _, inside, _⟩ := recurs.2.1
  exact Nat.zero_lt_of_lt inside

end RwLogVerified.Component
