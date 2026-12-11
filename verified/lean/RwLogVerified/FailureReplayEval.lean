import RwLogVerified.FailureReplay
import RwLogVerified.FailureReplaySource

/-!
# Native bounded re-evaluation

The native scan reserves a full probe of one entry before reading any of
its reasons. A compatible row at the end of the checked prefix provides a
witness. Exhaustion retains a replayable certificate for the weakened mask.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core RwLog alloc.vec

namespace RwLogVerified.FailureReplayEval

open RwLog.Optimized.FailureReplay
open RwLogVerified.FailureReplay

variable {p : Nat}

private def CostAt (e : Entry p U32) (fuel : Usize) : Option Usize → Prop
  | none => fuel.val < e.probeBudget
  | some cost => cost.val = e.probeBudget ∧ cost.val ≤ fuel.val

private theorem probe_cost_spec (entry : failure_replay.Entry) (e : Entry p U32) (he : EntryAt entry e)
    (parameters fuel : Usize) (hParams : parameters.val = p) :
    failure_replay.probe_cost entry parameters fuel ⦃ CostAt e fuel ⦄ := by
  unfold failure_replay.probe_cost
  split
  · rename_i hf
    cases e <;> simp [WP.spec_ok, CostAt, Entry.probeBudget, hf]
  · rename_i hf
    cases he with
    | alternative =>
      rw [WP.spec_ok]
      refine ⟨rfl, ?_⟩
      scalar_tac
    | @candidate raw model hc =>
      have hlocal : raw.left.join_values.val.length = model.locals := by
        simpa [Vec.deref] using hc.left.joinValues.length
      step with Usize.sub_spec (x := fuel) (y := 1#usize) (by scalar_tac) as ⟨remaining, hRem, _⟩
      split
      · rw [WP.spec_ok]
        simp only [CostAt, Entry.probeBudget]
        scalar_tac
      · rename_i hFitLocal
        step with Usize.sub_spec (x := remaining) (y := raw.left.join_values.len) (by scalar_tac) as ⟨free, hFree, _⟩
        step with Usize.div_spec free (y := 3#usize) (by simp) as ⟨slots, hSlots⟩
        split
        · rename_i hFit
          rw [WP.spec_ok]
          simp only [CostAt, Entry.probeBudget]
          scalar_tac
        · rename_i hFit
          have hBound : 1 + model.locals + 3 * p ≤ fuel.val := by scalar_tac
          step with Usize.add_spec (x := 1#usize) (y := raw.left.join_values.len) (by scalar_tac) as ⟨base, hBase⟩
          step with Usize.mul_spec (x := 3#usize) (y := parameters) (by scalar_tac) as ⟨checks, hChecks⟩
          step with Usize.add_spec (x := base) (y := checks) (by scalar_tac) as ⟨cost, hCost⟩
          change cost.val = 1 + model.locals + p + p + p ∧ cost.val ≤ fuel.val
          scalar_tac

private def JoinClear (m : Mask p U32) (grade : Usize) (row : Candidate p U32) (stop : Nat) : Prop :=
  ∀ j < stop, checkReason m grade.val row (.joinMismatch j) = false

private theorem join_mismatch_loop_spec (mask : Slice (Option U32)) (m : Mask p U32) (hm : SlotsAt mask m)
    (grade : Usize) (raw : failure_replay.Candidate) (row : Candidate p U32) (hc : CandidateAt raw row)
    (start : Usize) (hs : start.val ≤ row.locals) (hclear : JoinClear m grade row start.val) :
    failure_replay.join_mismatch_loop mask grade raw start ⦃ out =>
      out.val ≤ row.locals ∧ JoinClear m grade row out.val ∧
      (out.val < row.locals → checkReason m grade.val row (.joinMismatch out.val) = true) ⦄ := by
  have hlen : raw.left.join_values.val.length = row.locals := by simpa [Vec.deref] using hc.left.joinValues.length
  unfold failure_replay.join_mismatch_loop
  apply loop.spec_decr_nat (fun i : Usize => row.locals - i.val)
    (fun i => i.val ≤ row.locals ∧ JoinClear m grade row i.val)
  · intro i ⟨hi, hp⟩
    unfold failure_replay.join_mismatch_loop.body
    dsimp only
    split
    · rename_i hlim
      step with check_reason_spec mask m hm grade raw row hc (.JoinMismatch i) (.joinMismatch i.val)
        (.joinMismatch i) as ⟨out, hOut⟩
      cases out
      · simp only [Bool.false_eq_true, ite_false]
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj
        by_cases hj' : j < i.val
        · exact hp j hj'
        · have he : j = i.val := by omega
          simpa only [he] using hOut.symm
      · simp only [ite_true, WP.spec_ok]
        exact ⟨hi, hp, fun _ => hOut.symm⟩
    · rw [WP.spec_ok]
      exact ⟨hi, hp, fun hl => by scalar_tac⟩
  · exact ⟨hs, hclear⟩

private theorem join_mismatch_spec (mask : Slice (Option U32)) (m : Mask p U32) (hm : SlotsAt mask m)
    (grade : Usize) (raw : failure_replay.Candidate) (row : Candidate p U32) (hc : CandidateAt raw row) :
    failure_replay.join_mismatch mask grade raw ⦃ out =>
      out.val ≤ row.locals ∧ JoinClear m grade row out.val ∧
      (out.val < row.locals → checkReason m grade.val row (.joinMismatch out.val) = true) ⦄ :=
  join_mismatch_loop_spec mask m hm grade raw row hc 0#usize (Nat.zero_le _) (fun _ h => (Nat.not_lt_zero _ h).elim)

private def BindingClear (m : Mask p U32) (grade : Usize) (row : Candidate p U32) (i : Fin p) : Prop :=
  checkReason m grade.val row (.incompatibleFacts i) = false ∧
    checkReason m grade.val row (.leftDemand i) = false ∧ checkReason m grade.val row (.rightDemand i) = false

private def BindingChecks (m : Mask p U32) (grade : Usize) (row : Candidate p U32) (stop : Nat) : Prop :=
  ∀ i : Fin p, i.val < stop → BindingClear m grade row i

private def BindingResult (m : Mask p U32) (grade : Usize) (row : Candidate p U32) :
    Option failure_replay.Reason → Prop
  | none => ∀ i, BindingClear m grade row i
  | some reason => ∃ r, ReasonAt p reason r ∧ checkReason m grade.val row r = true

private theorem binding_conflict_loop_spec (mask : Slice (Option U32)) (m : Mask p U32) (hm : SlotsAt mask m)
    (grade : Usize) (raw : failure_replay.Candidate) (row : Candidate p U32) (hc : CandidateAt raw row)
    (start : Usize) (hs : start.val ≤ p) (hclear : BindingChecks m grade row start.val) :
    failure_replay.binding_conflict_loop mask grade raw start ⦃ BindingResult m grade row ⦄ := by
  have hlen := hm.length
  unfold failure_replay.binding_conflict_loop
  apply loop.spec_decr_nat (fun i : Usize => p - i.val) (fun i => i.val ≤ p ∧ BindingChecks m grade row i.val)
  · intro i ⟨hi, hp⟩
    unfold failure_replay.binding_conflict_loop.body
    dsimp only
    split
    · rename_i hb
      have hSlot : i.val < p := by scalar_tac
      let index : Fin p := ⟨i.val, hSlot⟩
      step with check_reason_spec mask m hm grade raw row hc (.IncompatibleFacts i) (.incompatibleFacts index)
        (.incompatibleFacts i hSlot) as ⟨pair, hPair⟩
      split
      · rename_i htrue
        exact (WP.spec_ok _).mpr ⟨_, .incompatibleFacts i hSlot, hPair.symm.trans htrue⟩
      · rename_i hfalse
        step with check_reason_spec mask m hm grade raw row hc (.LeftDemand i) (.leftDemand index)
          (.leftDemand i hSlot) as ⟨left, hLeft⟩
        split
        · rename_i htrue
          exact (WP.spec_ok _).mpr ⟨_, .leftDemand i hSlot, hLeft.symm.trans htrue⟩
        · rename_i hLeftFalse
          step with check_reason_spec mask m hm grade raw row hc (.RightDemand i) (.rightDemand index)
            (.rightDemand i hSlot) as ⟨right, hRight⟩
          split
          · rename_i htrue
            exact (WP.spec_ok _).mpr ⟨_, .rightDemand i hSlot, hRight.symm.trans htrue⟩
          · rename_i hRightFalse
            step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            intro j hj
            by_cases hj' : j.val < i.val
            · exact hp j hj'
            · have he : j = index := Fin.ext (by dsimp [index]; omega)
              subst j
              exact ⟨hPair.symm.trans (Bool.eq_false_of_not_eq_true hfalse),
                hLeft.symm.trans (Bool.eq_false_of_not_eq_true hLeftFalse),
                hRight.symm.trans (Bool.eq_false_of_not_eq_true hRightFalse)⟩
    · rw [WP.spec_ok]
      exact fun j => hp j (by scalar_tac)
  · exact ⟨hs, hclear⟩

private theorem binding_conflict_spec (mask : Slice (Option U32)) (m : Mask p U32) (hm : SlotsAt mask m)
    (grade : Usize) (raw : failure_replay.Candidate) (row : Candidate p U32) (hc : CandidateAt raw row) :
    failure_replay.binding_conflict mask grade raw ⦃ BindingResult m grade row ⦄ :=
  binding_conflict_loop_spec mask m hm grade raw row hc 0#usize (Nat.zero_le _) (fun _ h => (Nat.not_lt_zero _ h).elim)

private def conflict (l r : Option U32) : Bool :=
  match l, r with
  | some l, some r => decide (l ≠ r)
  | _, _ => false

private def choose (m l r : Option U32) : U32 := m.getD (l.getD (r.getD 0#u32))

private theorem choose_accepts (m l r : Option U32)
    (hlr : conflict l r = false) (hlm : conflict l m = false) (hrm : conflict r m = false) :
    (∀ x, m = some x → choose m l r = x) ∧
    (∀ x, l = some x → choose m l r = x) ∧ (∀ x, r = some x → choose m l r = x) := by
  cases m <;> cases l <;> cases r <;> simp_all [choose, conflict]
  all_goals (try constructor) <;> scalar_tac

def witnessValues (m : Mask p U32) : Entry p U32 → Assignment p U32
  | .alternative => fun _ => 0#u32
  | .candidate row => fun i => choose (m i) (row.left.bindings i) (row.right.bindings i)

private theorem binding_clear_accepts (m : Mask p U32) (grade : Usize) (row : Candidate p U32)
    (i : Fin p) (h : BindingClear m grade row i) :
    (∀ x, m i = some x → witnessValues m (.candidate row) i = x) ∧
    (∀ x, row.left.bindings i = some x → witnessValues m (.candidate row) i = x) ∧
      (∀ x, row.right.bindings i = some x → witnessValues m (.candidate row) i = x) := by
  obtain ⟨hf, hl, hr⟩ := h
  have hf' : checkReason m grade.val row (.incompatibleFacts i) = conflict (row.left.bindings i) (row.right.bindings i) := by
    rw [checkReason]
    cases row.left.bindings i <;> cases row.right.bindings i <;> rfl
  have hl' : checkReason m grade.val row (.leftDemand i) = conflict (row.left.bindings i) (m i) := by
    rw [checkReason]
    cases row.left.bindings i <;> cases m i <;> rfl
  have hr' : checkReason m grade.val row (.rightDemand i) = conflict (row.right.bindings i) (m i) := by
    rw [checkReason]
    cases row.right.bindings i <;> cases m i <;> rfl
  exact choose_accepts _ _ _ (hf'.symm.trans hf) (hl'.symm.trans hl) (hr'.symm.trans hr)

private def InspectionAt (m : Mask p U32) (grade : Usize) (e : Entry p U32) : failure_replay.Inspection → Prop
  | .Rejected token => ∃ proof, ProofAt token proof ∧ checkEntry m grade.val e proof = true
  | .Witness => Mask.Accepts m (witnessValues m e) ∧ e.Holds grade.val (witnessValues m e)
  | .Invalid => False

private theorem inspect_spec (mask : Slice (Option U32)) (m : Mask p U32) (hm : SlotsAt mask m)
    (grade : Usize) (entry : failure_replay.Entry) (e : Entry p U32) (he : EntryAt entry e) :
    failure_replay.inspect mask grade entry ⦃ InspectionAt m grade e ⦄ := by
  unfold failure_replay.inspect
  cases he with
  | alternative => exact (WP.spec_ok _).mpr ⟨.alternative, .alternative, rfl⟩
  | @candidate raw row hc =>
    have hl : raw.left.bindings.len = mask.len := by
      have : raw.left.bindings.val.length = p := by simpa [Vec.deref] using hc.left.bindings.length
      have := hm.length
      scalar_tac
    have hr : raw.right.bindings.len = mask.len := by
      have : raw.right.bindings.val.length = p := by simpa [Vec.deref] using hc.right.bindings.length
      have := hm.length
      scalar_tac
    have hlen : raw.left.join_values.val.length = row.locals := by simpa [Vec.deref] using hc.left.joinValues.length
    have hj : raw.left.join_values.len = raw.right.join_values.len := by
      have : raw.right.join_values.val.length = row.locals := by simpa [Vec.deref] using hc.right.joinValues.length
      scalar_tac
    simp only [hl, hr, hj, bne_self_eq_false, Bool.false_eq_true, ite_false]
    step with check_reason_spec mask m hm grade raw row hc .GradeLimit .gradeLimit .gradeLimit
      as ⟨tooHigh, hGrade⟩
    split
    · rename_i hHigh
      exact (WP.spec_ok _).mpr ⟨.reject .gradeLimit, .reject .gradeLimit, hGrade.symm.trans hHigh⟩
    · rename_i hFit
      have hgrade : row.grade ≤ grade.val := by
        simpa [checkReason] using hGrade.symm.trans (Bool.eq_false_of_not_eq_true hFit)
      step with join_mismatch_spec mask m hm grade raw row hc as ⟨pos, hLocal, hJoin, hDiff⟩
      split
      · rename_i hLocalDiff
        exact (WP.spec_ok _).mpr ⟨.reject (.joinMismatch pos.val), .reject (.joinMismatch pos),
          hDiff (by scalar_tac)⟩
      · rename_i hMatch
        have hjoin : ∀ i : Fin row.locals, row.left.joinValues i = row.right.joinValues i := by
          intro i
          have hEqual := hJoin i.val (by have := i.isLt; scalar_tac)
          simp [checkReason, i.isLt] at hEqual
          scalar_tac
        step with binding_conflict_spec mask m hm grade raw row hc as ⟨binding, hBinding⟩
        cases binding with
        | some selected =>
          obtain ⟨reason, hr, hh⟩ := hBinding
          exact (WP.spec_ok _).mpr ⟨.reject reason, .reject hr, hh⟩
        | none =>
          have haccept (i : Fin p) := binding_clear_accepts m grade row i (hBinding i)
          exact (WP.spec_ok _).mpr ⟨fun i => (haccept i).1, hgrade, hjoin, fun i => (haccept i).2.1,
            fun i => (haccept i).2.2⟩

structure CheckedPrefix (snapshot : Snapshot p U32) (m : Mask p U32) (grade : Usize)
    (checked : Vec failure_replay.ProofEntry) : Prop where
  bound : checked.val.length ≤ snapshot.entries.length
  certificate : ∃ proof : Certificate p, List.Forall₂ ProofAt checked.val proof ∧
    Covers m grade.val (snapshot.entries.take checked.val.length) proof

private theorem CheckedPrefix.snoc {snapshot : Snapshot p U32} {m : Mask p U32} {grade : Usize}
    {checked next : Vec failure_replay.ProofEntry} {token : failure_replay.ProofEntry} {proof : ProofEntry p}
    (h : CheckedPrefix snapshot m grade checked) (hidx : checked.val.length < snapshot.entries.length)
    (ht : ProofAt token proof) (hproof : checkEntry m grade.val snapshot.entries[checked.val.length] proof = true)
    (hNext : next.val = checked.val ++ [token]) : CheckedPrefix snapshot m grade next := by
  obtain ⟨old, hmap, hcov⟩ := h.certificate
  have hlen : next.val.length = checked.val.length + 1 := by simp [hNext]
  refine ⟨by omega, old ++ [proof], ?_, ?_⟩
  · rw [hNext]
    exact List.rel_append hmap (.cons ht .nil)
  · rw [hlen, List.take_succ_eq_append_getElem hidx]
    exact List.rel_append hcov (.cons hproof .nil)

private def WitnessAtPosition (snapshot : Snapshot p U32) (m : Mask p U32) (grade : Usize) (position : Nat) : Prop :=
  ∃ hi : position < snapshot.entries.length,
    let entry := snapshot.entries[position]'hi
    Mask.Accepts m (witnessValues m entry) ∧ entry.Holds grade.val (witnessValues m entry)

private structure ScanAt (snapshot : Snapshot p U32) (m : Mask p U32) (grade fuel : Usize)
    (out : failure_replay.EvaluationScan) : Prop where
  checked : CheckedPrefix snapshot m grade out.checked
  budget : out.charged.val ≤ fuel.val
  result : match out.stop with
    | .NoCredit => ∀ hi : out.checked.val.length < snapshot.entries.length,
        fuel.val - out.charged.val < (snapshot.entries[out.checked.val.length]'hi).probeBudget
    | .Witness => WitnessAtPosition snapshot m grade out.checked.val.length
    | .Invalid => False

private def scanOf (output : Vec failure_replay.ProofEntry × Usize × failure_replay.EvaluationStop) :
    failure_replay.EvaluationScan := ⟨output.1, output.2.1, output.2.2⟩

private theorem evaluate_rows_loop_spec (raw : Slice failure_replay.Entry) (snapshot : Snapshot p U32)
    (hrows : List.Forall₂ EntryAt raw.val snapshot.entries) (mask : Slice (Option U32)) (m : Mask p U32)
    (hm : SlotsAt mask m) (grade fuel : Usize) (initial : Vec failure_replay.ProofEntry)
    (hInitial : CheckedPrefix snapshot m grade initial) :
    failure_replay.evaluate_rows_loop raw mask grade initial fuel 0#usize ⦃ result =>
      ScanAt snapshot m grade fuel (scanOf result) ⦄ := by
  have hlen := hrows.length_eq
  have hmask : mask.len.val = p := by have := hm.length; scalar_tac
  unfold failure_replay.evaluate_rows_loop
  apply loop.spec_decr_nat (fun (state : Vec failure_replay.ProofEntry × Usize) => snapshot.entries.length - state.1.val.length)
    (fun state => CheckedPrefix snapshot m grade state.1 ∧ state.2.val ≤ fuel.val)
  · rintro ⟨checked, charged⟩ ⟨hp, hFuel⟩
    unfold failure_replay.evaluate_rows_loop.body
    dsimp only at hp hFuel ⊢
    split
    · rename_i hidx
      have hRaw : checked.len.val < raw.val.length := by scalar_tac
      have hModel : checked.val.length < snapshot.entries.length := by scalar_tac
      step with Slice.index_usize_spec raw checked.len hRaw as ⟨entry, hEntry⟩
      have hEntryAt : EntryAt entry snapshot.entries[checked.val.length] := by
        have hi : checked.len.val = checked.val.length := by scalar_tac
        have hget := hrows.get hRaw (by omega : checked.len.val < snapshot.entries.length)
        simp only [List.get_eq_getElem, hi] at hget hEntry
        exact hEntry ▸ hget
      step with Usize.sub_spec (x := fuel) (y := charged) (by scalar_tac) as ⟨rest, hRest, _⟩
      step with probe_cost_spec entry _ hEntryAt mask.len rest hmask as ⟨cost, hCost⟩
      cases cost with
      | none =>
        have hNoCredit : rest.val < snapshot.entries[checked.val.length].probeBudget := hCost
        exact (WP.spec_ok _).mpr ⟨hp, hFuel, fun _ => hRest ▸ hNoCredit⟩
      | some cost =>
        obtain ⟨_, hAvailable⟩ := hCost
        step with Usize.add_spec (x := charged) (y := cost) (by scalar_tac) as ⟨spent, hSpent⟩
        step with inspect_spec mask m hm grade entry _ hEntryAt as ⟨inspection, hInspection⟩
        cases inspection with
        | Invalid => exact hInspection.elim
        | Witness =>
          have hSpentBound : spent.val ≤ fuel.val := by scalar_tac
          exact (WP.spec_ok _).mpr ⟨hp, hSpentBound, hModel, hInspection⟩
        | Rejected token =>
          obtain ⟨proof, hProofAt, hProof⟩ := hInspection
          step with Vec.push_spec checked token (by scalar_tac) as ⟨next, hNext⟩
          refine ⟨hp.snoc hModel hProofAt hProof hNext, by scalar_tac, ?_⟩
          simp [hNext]
          omega
    · rename_i hidx
      refine (WP.spec_ok _).mpr ⟨hp, hFuel, fun hi => ?_⟩
      change checked.val.length < snapshot.entries.length at hi
      scalar_tac
  · exact ⟨hInitial, Nat.zero_le _⟩

private theorem evaluate_rows_spec (raw : Slice failure_replay.Entry) (snapshot : Snapshot p U32)
    (hrows : List.Forall₂ EntryAt raw.val snapshot.entries) (mask : Slice (Option U32)) (m : Mask p U32)
    (hm : SlotsAt mask m) (grade fuel : Usize) (initial : Vec failure_replay.ProofEntry)
    (hInitial : CheckedPrefix snapshot m grade initial) :
    failure_replay.evaluate_rows raw mask grade initial fuel ⦃ ScanAt snapshot m grade fuel ⦄ := by
  unfold failure_replay.evaluate_rows
  step with evaluate_rows_loop_spec raw snapshot hrows mask m hm grade fuel initial hInitial
    as ⟨checked, charged, stop, result⟩
  exact result

structure EvaluationAt (raw : failure_replay.Evaluation) (snapshot : Snapshot p U32) (m : Mask p U32) : Prop where
  table : SnapshotAt raw.snapshot snapshot
  mask : SlotsAt raw.mask m
  checked : CheckedPrefix snapshot m raw.grade raw.checked

def SameInput (initial next : failure_replay.Evaluation) : Prop :=
  next.snapshot = initial.snapshot ∧ next.mask = initial.mask ∧ next.grade = initial.grade

def EvalStatusAt (initial : failure_replay.Evaluation) (snapshot : Snapshot p U32)
    (m : Mask p U32) (fuel charged : Usize) : failure_replay.EvaluationStatus → Prop
  | .Exhausted endState => EvaluationAt endState snapshot m ∧ SameInput initial endState ∧
    endState.checked.val.length = snapshot.entries.length
  | .Witness witness => EvaluationAt witness.evaluation snapshot m ∧ SameInput initial witness.evaluation ∧
    WitnessAtPosition snapshot m initial.grade witness.evaluation.checked.val.length
  | .Paused next => EvaluationAt next snapshot m ∧ SameInput initial next ∧
    ∃ hi : next.checked.val.length < snapshot.entries.length,
      fuel.val - charged.val < (snapshot.entries[next.checked.val.length]'hi).probeBudget
  | .Invalid => False

/-- A bounded scan returns a compatible row after its checked prefix,
exhausts the finite table, or pauses before an unaffordable row. -/
theorem resume_spec (initial : failure_replay.Evaluation) (snapshot : Snapshot p U32) (m : Mask p U32)
    (fuel : Usize) (h : EvaluationAt initial snapshot m) :
    failure_replay.Evaluation.resume initial fuel ⦃ result =>
      result.charged.val ≤ fuel.val ∧ EvalStatusAt initial snapshot m fuel result.charged result.status ⦄ := by
  unfold failure_replay.Evaluation.resume
  step with evaluate_rows_spec initial.snapshot.entries snapshot h.table.entries initial.mask m h.mask
    initial.grade fuel initial.checked h.checked as ⟨scan, hscan⟩
  have nextAt : EvaluationAt { initial with checked := scan.checked } snapshot m := ⟨h.table, h.mask, hscan.checked⟩
  have hs : SameInput initial { initial with checked := scan.checked } := ⟨rfl, rfl, rfl⟩
  have hlen := h.table.entries.length_eq
  have hbound := hscan.checked.bound
  cases hStop : scan.stop with
  | Invalid =>
    have hBad := hscan.result
    rw [hStop] at hBad
    exact hBad.elim
  | Witness =>
    have ht := hscan.result
    rw [hStop] at ht
    exact (WP.spec_ok _).mpr ⟨hscan.budget, nextAt, hs, ht⟩
  | NoCredit =>
    have ht := hscan.result
    rw [hStop] at ht
    by_cases he : scan.checked.len = initial.snapshot.entries.len
    · simp only [he, ite_true, WP.spec_ok]
      exact ⟨hscan.budget, nextAt, hs, by scalar_tac⟩
    · simp only [he, ite_false, WP.spec_ok]
      have hi : scan.checked.val.length < snapshot.entries.length := by scalar_tac
      exact ⟨hscan.budget, nextAt, hs, hi, ht hi⟩

def initialEval (raw : failure_replay.Snapshot) (mask : Slice (Option U32)) (grade : Usize) : failure_replay.Evaluation :=
  ⟨raw, mask, grade, Vec.new failure_replay.ProofEntry⟩

theorem reevaluate_spec (raw : failure_replay.Snapshot) (snapshot : Snapshot p U32) (hs : SnapshotAt raw snapshot)
    (mask : Slice (Option U32)) (m : Mask p U32) (hm : SlotsAt mask m) (grade fuel : Usize) :
    failure_replay.reevaluate raw mask grade fuel ⦃ result =>
      result.charged.val ≤ fuel.val ∧ EvalStatusAt (initialEval raw mask grade) snapshot m fuel result.charged result.status ⦄ := by
  unfold failure_replay.reevaluate
  have hsize : mask.len = raw.parameters := by have := hm.length; have := hs.arity; scalar_tac
  simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ite_false]
  exact resume_spec (initialEval raw mask grade) snapshot m fuel ⟨hs, hm, Nat.zero_le _, [], .nil, .nil⟩

/-- Only complete checked coverage exposes a reusable exclusion. -/
theorem exclusion_spec (raw : failure_replay.Evaluation) (snapshot : Snapshot p U32) (m : Mask p U32)
    (h : EvaluationAt raw snapshot m) :
    failure_replay.Evaluation.exclusion raw ⦃ result =>
      match result with
      | none => raw.checked.val.length < snapshot.entries.length
      | some exclusion => ∃ ex : Exclusion snapshot, ExclusionAt exclusion snapshot ex ∧
        ex.mask = m ∧ ex.grade = raw.grade.val ⦄ := by
  unfold failure_replay.Evaluation.exclusion
  dsimp only
  have hlen := h.table.entries.length_eq
  have hbound := h.checked.bound
  split
  · rename_i he
    have hfull : raw.checked.val.length = snapshot.entries.length := by scalar_tac
    obtain ⟨proof, hmap, hcov⟩ := h.checked.certificate
    rw [List.take_of_length_le hfull.ge] at hcov
    exact (WP.spec_ok _).mpr ⟨⟨m, raw.grade.val, proof, hcov⟩,
      ⟨h.table, h.mask, by simpa [Vec.deref] using hmap, rfl⟩, rfl, rfl⟩
  · exact (WP.spec_ok _).mpr (by scalar_tac)

/-- Every earlier entry in a paused or witnessed scan has a checked reason. -/
theorem checked_prefix_impossible {snapshot : Snapshot p U32} {m : Mask p U32} {grade : Usize}
    {checked : Vec failure_replay.ProofEntry} (h : CheckedPrefix snapshot m grade checked) :
    ¬ PossibleIn (snapshot.entries.take checked.val.length) grade.val m := by
  obtain ⟨_, _, hc⟩ := h.certificate
  exact hc.sound

private theorem choose_spec (m l r : Option U32) :
    failure_replay.chosen_value m l r ⦃ result => result = choose m l r ⦄ := by
  cases m <;> cases l <;> cases r <;> simp [failure_replay.chosen_value, choose]

private theorem slice_read (raw : Slice (Option U32)) (m : Mask p U32) (h : SlotsAt raw m)
    (i : Usize) (hi : i.val < p) : raw.index_usize i ⦃ result => result = m ⟨i.val, hi⟩ ⦄ := by
  refine WP.spec_mono (Slice.index_usize_spec raw i (by have := h.length; scalar_tac)) ?_
  intro out hout
  exact hout.trans (h.value ⟨i.val, hi⟩)

private theorem vec_read (raw : Vec (Option U32)) (m : Mask p U32) (h : SlotsAt raw.deref m)
    (i : Usize) (hi : i.val < p) : raw.index_usize i ⦃ result => result = m ⟨i.val, hi⟩ ⦄ := by
  have hlen : raw.val.length = p := by simpa [Vec.deref] using h.length
  refine WP.spec_mono (Vec.index_usize_spec raw i (by scalar_tac)) ?_
  intro out hout
  rw [hout]
  simpa only [Vec.deref, Slice.from_val] using h.value ⟨i.val, hi⟩

/-- Reading a coordinate gives the supported assignment for the earliest
compatible entry; a coordinate beyond the public interface is absent. -/
theorem witness_coordinate_spec (raw : failure_replay.Witness) (snapshot : Snapshot p U32)
    (m : Mask p U32) (h : EvaluationAt raw.evaluation snapshot m)
    (hidx : raw.evaluation.checked.val.length < snapshot.entries.length)
    (hpoint : let entry := snapshot.entries[raw.evaluation.checked.val.length]'hidx
      entry.Holds raw.evaluation.grade.val (witnessValues m entry)) (i : Usize) :
    failure_replay.Witness.coordinate raw i ⦃ result =>
      result = if hi : i.val < p then some (witnessValues m (snapshot.entries[raw.evaluation.checked.val.length]'hidx) ⟨i.val, hi⟩)
        else none ⦄ := by
  let pos := raw.evaluation.checked.len
  dsimp only at hpoint
  have hlen := h.table.entries.length_eq
  have hmask := h.mask.length
  have hRaw : pos.val < raw.evaluation.snapshot.entries.val.length := by dsimp [pos]; scalar_tac
  unfold failure_replay.Witness.coordinate
  have hBound : ¬raw.evaluation.checked.len ≥ raw.evaluation.snapshot.entries.len := by dsimp [pos] at hRaw; scalar_tac
  simp only [hBound, ite_false]
  split
  · rename_i hNo
    rw [WP.spec_ok, dite_eq_right (by scalar_tac : ¬i.val < p)]
  · rename_i hSome
    have hi : i.val < p := by scalar_tac
    rw [dite_eq_left hi]
    step with Slice.index_usize_spec raw.evaluation.snapshot.entries pos hRaw as ⟨entry, hEntry⟩
    have hE : EntryAt entry snapshot.entries[raw.evaluation.checked.val.length] := by
      rw [hEntry]
      have hpos : raw.evaluation.checked.len.val = raw.evaluation.checked.val.length := by scalar_tac
      have heq : pos.val = raw.evaluation.checked.val.length := hpos
      simp only [hpos]
      simpa only [List.get_eq_getElem, heq] using h.table.entries.get hRaw (by scalar_tac : pos.val < snapshot.entries.length)
    generalize hRow : snapshot.entries[raw.evaluation.checked.val.length] = row at hE hpoint ⊢
    cases hE with
    | alternative => exact hpoint.elim
    | @candidate native model hc =>
      step with slice_read raw.evaluation.mask m h.mask i hi as ⟨pin, hPin⟩
      step with vec_read native.left.bindings model.left.bindings hc.left.bindings i hi as ⟨left, hLeft⟩
      step with vec_read native.right.bindings model.right.bindings hc.right.bindings i hi as ⟨right, hRight⟩
      step with choose_spec pin left right as ⟨value, hv⟩
      simp only [hv, hPin, hLeft, hRight, witnessValues]

/-- The retained row covers an actual source pair. The prefix certificate
rules out an earlier compatible row under the same demand and grade. -/
theorem witnessed_source_pair {initial : failure_replay.Evaluation} {witness : failure_replay.Witness}
    {snapshot : Snapshot p U32} {m : Mask p U32} {fuel charged : Usize}
    (h : EvalStatusAt initial snapshot m fuel charged (.Witness witness))
    {P : Program} {q : Rel} {observe : Assignment p U32 → GTerm × GTerm}
    (bridge : SourceBridge snapshot P q observe) :
    ∃ v, Mask.Accepts m v ∧ observe v ∈ RwLog.Optimized.levelPairs P initial.grade.val q ∧
      ¬ PossibleIn (snapshot.entries.take witness.evaluation.checked.val.length) initial.grade.val m := by
  obtain ⟨hu, hs, hi, ha, hd⟩ := h
  obtain ⟨_, _, hgrade⟩ := hs
  refine ⟨_, ha, (bridge.exactAt _ _).mp ⟨_, List.getElem_mem hi, hd⟩, ?_⟩
  exact hgrade ▸ checked_prefix_impossible hu.checked

/-- A fully checked table has no source pair in this weakened demand. -/
theorem exhausted_source_empty {initial endState : failure_replay.Evaluation}
    {snapshot : Snapshot p U32} {m : Mask p U32} {fuel charged : Usize}
    (h : EvalStatusAt initial snapshot m fuel charged (.Exhausted endState))
    {P : Program} {q : Rel} {observe : Assignment p U32 → GTerm × GTerm}
    (bridge : SourceBridge snapshot P q observe) :
    RwLog.Optimized.levelPairs P initial.grade.val q ∩ {pair | ∃ v, Mask.Accepts m v ∧ observe v = pair} = ∅ := by
  obtain ⟨he, hs, hEnd⟩ := h
  obtain ⟨_, _, hgrade⟩ := hs
  have hNone := checked_prefix_impossible he.checked
  rw [List.take_of_length_le hEnd.ge, hgrade] at hNone
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨hp, v, hm, rfl⟩
  exact hNone ⟨v, hm, (bridge.exactAt _ _).mpr hp⟩

private def replayCursor (raw : failure_replay.Exclusion) (mask : Slice (Option U32)) : failure_replay.Cursor :=
  ⟨raw.snapshot, mask, raw.grade, raw.certificate, 0#usize⟩

/-- Charged work includes the proposed weakening and the old replay before
any fallback budget is granted. -/
def AttemptAt (raw : failure_replay.Exclusion) (snapshot : Snapshot p U32) (old m : Mask p U32)
    (certificate : Certificate p) (mask : Slice (Option U32)) (fuel : Usize) (result : failure_replay.Attempt) : Prop :=
  result.charged.val ≤ fuel.val ∧
  match result.status with
  | .Inconclusive => True
  | .Replayed exclusion => Mask.Implies old m ∧
    StatusAt (replayCursor raw mask) snapshot m certificate (.Rejected exclusion)
  | .ReplayPaused cursor => Mask.Implies old m ∧
    StatusAt (replayCursor raw mask) snapshot m certificate (.Suspended cursor)
  | .Evaluated status => Mask.Implies old m ∧
    ∃ replaySpent allowance evalSpent : Usize,
      allowance.val = fuel.val - (1 + p + replaySpent.val) ∧
        result.charged.val = 1 + p + replaySpent.val + evalSpent.val ∧
        EvalStatusAt (initialEval raw.snapshot mask raw.grade) snapshot m allowance evalSpent status

theorem try_weaken_spec (raw : failure_replay.Exclusion) (snapshot : Snapshot p U32) (ex : Exclusion snapshot)
    (h : ExclusionAt raw snapshot ex) (mask : Slice (Option U32)) (m : Mask p U32)
    (hm : SlotsAt mask m) (fuel : Usize) :
    failure_replay.Exclusion.try_weaken raw mask fuel ⦃ AttemptAt raw snapshot ex.mask m ex.certificate mask fuel ⦄ := by
  have hmLen := hm.length
  have hOldLen := h.mask.length
  have hsize : mask.len = raw.mask.len := by scalar_tac
  unfold failure_replay.Exclusion.try_weaken
  simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ite_false]
  split
  · exact (WP.spec_ok _).mpr ⟨Nat.zero_le _, trivial⟩
  · rename_i hf
    step with Usize.add_spec (x := 1#usize) (y := raw.mask.len) (by scalar_tac) as ⟨proposal, hProposal⟩
    step with implies_spec raw.mask mask ex.mask m h.mask hm as ⟨accepts, hAccepts⟩
    split
    · rename_i hYes
      have implies := hAccepts.mp hYes
      step with Usize.sub_spec (x := fuel) (y := proposal) (by scalar_tac) as ⟨allow, hAllow, _⟩
      step with replay_at_spec raw snapshot ex h mask m hm allow as ⟨replay, hSpent, hReplay⟩
      step with Usize.add_spec (x := proposal) (y := replay.charged) (by scalar_tac) as ⟨spent, hTotal⟩
      cases hStatus : replay.status with
      | Rejected exclusion =>
        rw [hStatus] at hReplay
        exact (WP.spec_ok _).mpr ⟨by scalar_tac, implies, hReplay⟩
      | Suspended cursor =>
        rw [hStatus] at hReplay
        exact (WP.spec_ok _).mpr ⟨by scalar_tac, implies, hReplay⟩
      | Invalid =>
        step with Usize.sub_spec (x := fuel) (y := spent) (by scalar_tac) as ⟨rest, hRest, _⟩
        step with reevaluate_spec raw.snapshot snapshot h.table mask m hm raw.grade rest
          as ⟨evaluated, hEvalSpent, hEval⟩
        step with Usize.add_spec (x := spent) (y := evaluated.charged) (by scalar_tac) as ⟨total, hAll⟩
        exact ⟨by scalar_tac, implies, replay.charged, rest, evaluated.charged,
          by scalar_tac, by scalar_tac, hEval⟩
    · exact (WP.spec_ok _).mpr ⟨by scalar_tac, trivial⟩

/-- A witness from a native evaluation of the recognized source table is an
actual graded source pair, and its prefix contains no earlier witness. -/
theorem recognized_source_witness {initial : failure_replay.Evaluation} {witness : failure_replay.Witness}
    {snapshot : Snapshot 2 U32} {m : Mask 2 U32} {fuel charged : Usize}
    (h : EvalStatusAt initial snapshot m fuel charged (.Witness witness))
    {encode : Sym → Option U32} {label : U32 → Sym} (hkeys : ∀ n k, encode n = some k → label k = n)
    (hl : Function.Injective label) (P : Program) (q : Rel) (id : Nat)
    (hc : FailureReplaySource.compile encode id q = some snapshot) :
    ∃ v, Mask.Accepts m v ∧ FailureReplaySource.observe label v ∈ RwLog.Optimized.levelPairs P initial.grade.val q ∧
      ¬ PossibleIn (snapshot.entries.take witness.evaluation.checked.val.length) initial.grade.val m :=
  witnessed_source_pair h (FailureReplaySource.compile_sourceBridge hkeys hl P q id hc)

/-- Exhaustion at the full grade of the recognized fragment excludes the
whole source relation under the checked demand. -/
theorem recognized_source_exhausted {initial endState : failure_replay.Evaluation}
    {snapshot : Snapshot 2 U32} {m : Mask 2 U32} {fuel charged : Usize}
    (h : EvalStatusAt initial snapshot m fuel charged (.Exhausted endState))
    {encode : Sym → Option U32} {label : U32 → Sym} (hkeys : ∀ n k, encode n = some k → label k = n)
    (hl : Function.Injective label) (P : Program) (q : Rel) (id : Nat)
    (hc : FailureReplaySource.compile encode id q = some snapshot) (hg : 2 ≤ initial.grade.val) :
    P.pairs q ∩ {pair | ∃ v, Mask.Accepts m v ∧ FailureReplaySource.observe label v = pair} = ∅ := by
  rw [← FailureReplaySource.compile_grade_complete P q id hc initial.grade.val hg]
  exact exhausted_source_empty h (FailureReplaySource.compile_sourceBridge hkeys hl P q id hc)

end RwLogVerified.FailureReplayEval
