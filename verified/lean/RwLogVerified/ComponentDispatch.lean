import RwLogVerified.Component

/-! The extracted dispatch scan accepts exactly the eligible tapes with a back edge. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate rwlog_driver
open CombinedService (PlanTape)
open Closure
open alloc.vec (Vec)

private structure Scan (input : machine.Input) (stop : Nat) (cycle : Bool) : Prop where
  bound : stop ≤ nodes input
  valid : ∀ i : Usize, i.val < stop → ∃ r, recordAt input i = some r ∧ admissible input r
  seen : cycle = true ↔ ∃ (i : Usize) (r : RelationalSource.Record), i.val < stop ∧
      recordAt input i = some r ∧ r.1 = 6#u8 ∧ i ≤ r.2.1

private theorem Scan.extend {input : machine.Input} {i : Usize} {cycle new : Bool}
    {r : RelationalSource.Record} (prefixAt : Scan input i.val cycle) (inside : i.val < nodes input)
    (read : recordAt input i = some r) (admitted : admissible input r)
    (update : new = true ↔ cycle = true ∨ (r.1 = 6#u8 ∧ i ≤ r.2.1)) :
    Scan input (i.val + 1) new := by
  refine ⟨inside, ?_, ?_⟩
  · intro j before
    by_cases same : j = i
    · subst j
      exact ⟨r, read, admitted⟩
    have diff : j.val ≠ i.val := fun eq => same (UScalar.eq_of_val_eq eq)
    exact prefixAt.valid _ (by omega)
  rw [update, prefixAt.seen]
  constructor
  · rintro (⟨j,t,earlier,rest⟩ | edge)
    · exact ⟨j,t,Nat.lt_succ_of_lt earlier,rest⟩
    · exact ⟨i,r,Nat.lt_succ_self _,read,edge⟩
  · rintro ⟨j,t,before,stored,edge⟩
    by_cases same : j = i
    · subst j
      cases Option.some.inj (read.symm.trans stored)
      exact .inr edge
    have diff : j.val ≠ i.val := fun eq => same (UScalar.eq_of_val_eq eq)
    exact .inl ⟨j,t,by omega,stored,edge⟩

private theorem flag (r : RelationalSource.Record) (i : Usize) (cycle : Bool) :
    ∃ new : Bool,
      (if r.1 = 6#u8 then if r.2.1 ≥ i then ok true else ok cycle else ok cycle) = ok new ∧
      (new = true ↔ cycle = true ∨ (r.1 = 6#u8 ∧ i ≤ r.2.1)) := by
  split_ifs <;> exact ⟨_, rfl, by simp_all⟩

private theorem scan_exact (s : PlanTape) (input : machine.Input)
    (record : ∀ pos, Factor.reader.record s pos = .ok (recordAt input pos))
    (ground : Factor.reader.ground s = .ok input.term_ground.deref) :
    runtime.recursive_loop Factor.reader s input.instructions.len false 0#usize ⦃ b =>
      b = true ↔ Eligible input ∧ BackEdge input ⦄ := by
  have count : input.instructions.len.val = nodes input := Vec.len_val _
  unfold runtime.recursive_loop
  apply loop.spec_decr_nat (fun state : Bool × Usize => nodes input - state.2.val)
    (fun state => Scan input state.2.val state.1)
  · rintro ⟨cycle, i⟩ prefixAt
    dsimp only at prefixAt ⊢
    unfold runtime.recursive_loop.body
    by_cases active : i < input.instructions.len
    case neg =>
      rw [ite_eq_right active]
      rw [UScalar.lt_equiv, count] at active
      have last := Nat.le_antisymm prefixAt.bound (Nat.le_of_not_gt active)
      rw [last] at prefixAt
      apply (WP.spec_ok _).mpr
      exact ⟨fun seen => ⟨prefixAt.valid, prefixAt.seen.mp seen⟩,
        fun selected => prefixAt.seen.mpr selected.2⟩
    rw [ite_eq_left active, record, bind_ok]
    rw [UScalar.lt_equiv, count] at active
    cases read : recordAt input i with
    | none =>
      apply (WP.spec_ok _).mpr
      refine ⟨(by intro h; cases h), fun selected => ?_⟩
      obtain ⟨_, found, _⟩ := selected.1 i active
      rw [read] at found
      cases found
    | some r =>
      obtain ⟨yes, checked, correct⟩ := admissible_exact input r
      simp only [ground, checked, bind_ok]
      by_cases accepted : yes = true
      case neg =>
        rw [ite_eq_right accepted]
        apply (WP.spec_ok _).mpr
        refine ⟨(by intro h; cases h), fun selected => ?_⟩
        obtain ⟨_, found, good⟩ := selected.1 i active
        cases Option.some.inj (read.symm.trans found)
        exact (accepted (correct.mpr good)).elim
      rw [ite_eq_left accepted]
      obtain ⟨new, result, update⟩ := flag r i cycle
      have nextPrefix := prefixAt.extend active read (correct.mp accepted) update
      have room : i.val + (1#usize).val ≤ Usize.max :=
        active.trans_le input.instructions.property
      obtain ⟨next, added, increment⟩ := Gate.result_witness (Usize.add_spec room)
      change next.val = i.val + 1 at increment
      obtain ⟨op,x,y,a,b⟩ := r
      simp only at result
      change WP.spec (do
        let edge ← if op = 6#u8 then if x ≥ i then ok true else ok cycle else ok cycle
        let cursor ← i + 1#usize
        ok (cont (edge, cursor) : ControlFlow (Bool × Usize) Bool)) _
      rw [result, bind_ok, added, bind_ok]
      apply (WP.spec_ok _).mpr
      dsimp only
      exact ⟨by rw [increment]; exact nextPrefix, by omega⟩
  · constructor
    · exact Nat.zero_le _
    · intro i inside
      exact (Nat.not_lt_zero _ inside).elim
    · simp

theorem dispatch (s : PlanTape) :
    ∃ b, runtime.recursive Factor.reader extent s = .ok b ∧
      (b = true ↔ Selected s.admitted.protected.reference.input) := by
  let input := s.admitted.protected.reference.input
  have size : extent.nodes s = .ok input.instructions.len := rfl
  have terms : Factor.reader.terms s = .ok input.terms.deref := rfl
  have count : input.instructions.len.val = nodes input := Vec.len_val _
  have length : input.terms.deref.len.val = input.terms.val.length := by
    simp only [Slice.len_val, Slice.length, Vec.deref, Slice.from_val]
  have maxVal : core.num.Usize.MAX.val = Usize.max := UScalar.ofNatCore_val_eq _
  simp only [runtime.recursive, size, terms, bind_ok]
  by_cases maxed : input.terms.deref.len = core.num.Usize.MAX
  · rw [ite_eq_left maxed]
    refine ⟨false, rfl, (by intro h; cases h), fun selected => ?_⟩
    have fit : Fits input := selected.1
    have pos : 0 < width input := Nat.succ_pos _
    have room : width input ≤ period input :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos fit.1 pos) pos)
    have upper := room.trans fit.2
    rw [maxed, maxVal] at length
    unfold width at upper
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
  obtain ⟨a, b, limit, ra, rb, rc, allowed⟩ := checks widthAt count
  simp only [added, ra, rb, rc, bind_ok]
  by_cases exceeds : input.instructions.len > limit
  · rw [ite_eq_left exceeds]
    exact ⟨false, rfl, (by intro h; cases h),
      fun selected => (allowed.mpr selected.1.2 exceeds).elim⟩
  rw [ite_eq_right exceeds]
  obtain ⟨chosen, scan, exactScan⟩ := Gate.result_witness
    (scan_exact s input (RelationalSource.plan_record_exact s.admitted.protected) rfl)
  refine ⟨chosen, scan, ?_⟩
  rw [exactScan]
  refine ⟨fun recurs => ⟨⟨?_, allowed.mp exceeds⟩, recurs⟩, fun selected => selected.2⟩
  obtain ⟨i, _, inside, _⟩ := recurs.2
  exact Nat.zero_lt_of_lt inside

end RwLogVerified.Component
