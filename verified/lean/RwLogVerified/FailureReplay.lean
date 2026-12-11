import RwlogCore.Funs
import RwLog.Optimized.FailureReplay

/-!
# Checked native replay of finite join contradictions

The native cursor borrows an immutable checked entry table, mask and
certificate. A proof names every alternative and every candidate in that
table. Source reuse additionally requires the finite plan's coverage proof.
-/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core RwLog alloc.vec

namespace RwLogVerified.FailureReplay

open RwLog.Optimized.FailureReplay

variable {p locals : Nat}

/-- A native dense slice represents a source function over the same slots. -/
structure SlotsAt {α : Type} {n : Nat} (slice : Slice α) (values : Fin n → α) : Prop where
  length : slice.val.length = n
  value : ∀ i : Fin n, slice.val[i.val]'(length ▸ i.isLt) = values i

structure FactAt (raw : failure_replay.Fact) (model : Fact p locals U32) : Prop where
  bindings : SlotsAt raw.bindings.deref model.bindings
  joinValues : SlotsAt raw.join_values.deref model.joinValues
  grade : raw.grade.val = model.grade

structure CandidateAt (raw : failure_replay.Candidate) (model : Candidate p U32) : Prop where
  left : FactAt raw.left model.left
  right : FactAt raw.right model.right
  calls : raw.unfolded_calls.val = model.unfoldedCalls

inductive EntryAt : failure_replay.Entry → Entry p U32 → Prop where
  | alternative : EntryAt .Alternative .alternative
  | candidate {raw : failure_replay.Candidate} {model : Candidate p U32} (h : CandidateAt raw model) :
      EntryAt (.Candidate raw) (.candidate model)

structure SnapshotAt (raw : failure_replay.Snapshot) (model : Snapshot p U32) : Prop where
  arity : raw.parameters.val = p
  entries : List.Forall₂ EntryAt raw.entries.val model.entries

inductive ReasonAt (p : Nat) : failure_replay.Reason → Reason p → Prop where
  | gradeLimit : ReasonAt p .GradeLimit .gradeLimit
  | joinMismatch (i : Usize) : ReasonAt p (.JoinMismatch i) (.joinMismatch i.val)
  | incompatibleFacts (i : Usize) (hi : i.val < p) :
      ReasonAt p (.IncompatibleFacts i) (.incompatibleFacts ⟨i.val, hi⟩)
  | leftDemand (i : Usize) (hi : i.val < p) : ReasonAt p (.LeftDemand i) (.leftDemand ⟨i.val, hi⟩)
  | rightDemand (i : Usize) (hi : i.val < p) : ReasonAt p (.RightDemand i) (.rightDemand ⟨i.val, hi⟩)

inductive ProofAt : failure_replay.ProofEntry → ProofEntry p → Prop where
  | alternative : ProofAt .Alternative .alternative
  | reject {reason : failure_replay.Reason} {model : Reason p} (h : ReasonAt p reason model) :
      ProofAt (.Reject reason) (.reject model)

private theorem index_slot_spec {α : Type} {n : Nat} (slice : Slice α) (values : Fin n → α)
    (h : SlotsAt slice values) (i : Usize) (hi : i.val < n) :
    Slice.index_usize slice i ⦃ out => out = values ⟨i.val, hi⟩ ⦄ := by
  refine WP.spec_mono (Slice.index_usize_spec slice i (by have := h.length; scalar_tac)) ?_
  intro out ho
  exact ho.trans (h.value ⟨i.val, hi⟩)

private theorem index_vec_slot_spec {α : Type} {n : Nat} (v : Vec α) (values : Fin n → α)
    (h : SlotsAt v.deref values) (i : Usize) (hi : i.val < n) :
    v.index_usize i ⦃ out => out = values ⟨i.val, hi⟩ ⦄ := by
  have hl : v.val.length = n := by simpa [Vec.deref] using h.length
  refine WP.spec_mono (Vec.index_usize_spec v i (by scalar_tac)) ?_
  intro out ho
  rw [ho]
  simpa only [Vec.deref, Slice.from_val] using h.value ⟨i.val, hi⟩

private theorem above_grade_spec (l r calls grade : Usize) :
    failure_replay.above_grade l r calls grade ⦃ out => out = decide (grade.val < l.val + r.val + calls.val) ⦄ := by
  unfold failure_replay.above_grade
  split
  · rename_i h
    rw [WP.spec_ok, decide_eq_true (by scalar_tac)]
  · rename_i h
    step with Usize.sub_spec (x := grade) (y := l) (by scalar_tac) as ⟨remaining, hremaining, _⟩
    split
    · rename_i hr
      rw [WP.spec_ok, decide_eq_true (by scalar_tac)]
    · rename_i hr
      step with Usize.sub_spec (x := remaining) (y := r) (by scalar_tac) as ⟨rest, hrest, _⟩
      simp only [decide_eq_decide]
      scalar_tac

private theorem different_eq_decide (a b : U32) : (a != b) = decide (a ≠ b) := by
  apply Bool.eq_iff_iff.mpr
  simp

private def disagreement (l r : Option U32) : Bool :=
  match l, r with
  | some l, some r => decide (l ≠ r)
  | _, _ => false

private theorem conflicts_spec (l r : Option U32) :
    failure_replay.conflicts l r ⦃ out => out = disagreement l r ⦄ := by
  cases l <;> cases r <;> simp only [failure_replay.conflicts, disagreement, WP.spec_ok, different_eq_decide]

/-- Grade checks use unbounded addition in the model. Join coordinates
refer only to the current candidate, and bindings refer to public slots. -/
theorem check_reason_spec (rawMask : Slice (Option U32)) (m : Mask p U32) (hm : SlotsAt rawMask m)
    (grade : Usize) (raw : failure_replay.Candidate) (model : Candidate p U32)
    (hc : CandidateAt raw model) (reason : failure_replay.Reason) (r : Reason p) (hr : ReasonAt p reason r) :
    failure_replay.check_reason rawMask grade raw reason ⦃ out => out = checkReason m grade.val model r ⦄ := by
  have hL : raw.left.bindings.len = rawMask.len := by
    have : raw.left.bindings.val.length = p := by simpa [Vec.deref] using hc.left.bindings.length
    have := hm.length
    scalar_tac
  have hR : raw.right.bindings.len = rawMask.len := by
    have : raw.right.bindings.val.length = p := by simpa [Vec.deref] using hc.right.bindings.length
    have := hm.length
    scalar_tac
  have hJ : raw.left.join_values.len = raw.right.join_values.len := by
    have : raw.left.join_values.val.length = model.locals := by simpa [Vec.deref] using hc.left.joinValues.length
    have : raw.right.join_values.val.length = model.locals := by simpa [Vec.deref] using hc.right.joinValues.length
    scalar_tac
  unfold failure_replay.check_reason
  simp only [hL, hR, hJ, bne_self_eq_false, Bool.false_eq_true, ite_false]
  cases hr with
  | gradeLimit =>
    rw [checkReason, Candidate.grade, ← hc.left.grade, ← hc.right.grade, ← hc.calls]
    exact above_grade_spec raw.left.grade raw.right.grade raw.unfolded_calls grade
  | joinMismatch i =>
    have hLen : raw.right.join_values.val.length = model.locals := by simpa [Vec.deref] using hc.right.joinValues.length
    by_cases hi : i.val < model.locals
    · have hb : i < raw.right.join_values.len := by scalar_tac
      simp only [hb, ite_true]
      step with index_vec_slot_spec raw.left.join_values model.left.joinValues hc.left.joinValues i hi as ⟨left, hl⟩
      step with index_vec_slot_spec raw.right.join_values model.right.joinValues hc.right.joinValues i hi as ⟨right, hr⟩
      simp only [checkReason, dite_eq_left hi, hl, hr, different_eq_decide]
    · have hb : ¬i < raw.right.join_values.len := by scalar_tac
      simp only [hb, ite_false, checkReason, dite_eq_right hi, WP.spec_ok]
  | incompatibleFacts i hi =>
    have hb : i < rawMask.len := by have := hm.length; scalar_tac
    simp only [hb, ite_true]
    step with index_vec_slot_spec raw.left.bindings model.left.bindings hc.left.bindings i hi as ⟨left, hl⟩
    step with index_vec_slot_spec raw.right.bindings model.right.bindings hc.right.bindings i hi as ⟨right, hr⟩
    rw [hl, hr]
    refine WP.spec_mono (conflicts_spec _ _) ?_
    intro out hout
    rw [hout, checkReason]
    cases model.left.bindings ⟨i.val, hi⟩ <;> cases model.right.bindings ⟨i.val, hi⟩ <;> rfl
  | leftDemand i hi =>
    have hb : i < rawMask.len := by have := hm.length; scalar_tac
    simp only [hb, ite_true]
    step with index_vec_slot_spec raw.left.bindings model.left.bindings hc.left.bindings i hi as ⟨left, hl⟩
    step with index_slot_spec rawMask m hm i hi as ⟨binding, hb⟩
    rw [hl, hb]
    refine WP.spec_mono (conflicts_spec _ _) ?_
    intro out hout
    rw [hout, checkReason]
    cases model.left.bindings ⟨i.val, hi⟩ <;> cases m ⟨i.val, hi⟩ <;> rfl
  | rightDemand i hi =>
    have hb : i < rawMask.len := by have := hm.length; scalar_tac
    simp only [hb, ite_true]
    step with index_vec_slot_spec raw.right.bindings model.right.bindings hc.right.bindings i hi as ⟨right, hr⟩
    step with index_slot_spec rawMask m hm i hi as ⟨binding, hb⟩
    rw [hr, hb]
    refine WP.spec_mono (conflicts_spec _ _) ?_
    intro out hout
    rw [hout, checkReason]
    cases model.right.bindings ⟨i.val, hi⟩ <;> cases m ⟨i.val, hi⟩ <;> rfl

theorem check_entry_spec (rawMask : Slice (Option U32)) (m : Mask p U32) (hm : SlotsAt rawMask m)
    (grade : Usize) (raw : failure_replay.Entry) (e : Entry p U32) (he : EntryAt raw e)
    (token : failure_replay.ProofEntry) (proof : ProofEntry p) (ht : ProofAt token proof) :
    failure_replay.check_entry rawMask grade raw token ⦃ out => out = checkEntry m grade.val e proof ⦄ := by
  cases he <;> cases ht
  · simp [failure_replay.check_entry, checkEntry]
  · simp [failure_replay.check_entry, checkEntry]
  · simp [failure_replay.check_entry, checkEntry]
  · exact check_reason_spec _ _ hm grade _ _ ‹CandidateAt _ _› _ _ ‹ReasonAt _ _ _›

/-- Every resumed cursor retains the checked prefix and the original scope. -/
structure CursorAt (raw : failure_replay.Cursor) (snapshot : Snapshot p U32)
    (m : Mask p U32) (certificate : Certificate p) : Prop where
  table : SnapshotAt raw.snapshot snapshot
  mask : SlotsAt raw.mask m
  proof : List.Forall₂ ProofAt raw.certificate.val certificate
  entryBound : raw.position.val ≤ snapshot.entries.length
  proofBound : raw.position.val ≤ certificate.length
  covered : Covers m raw.grade.val (snapshot.entries.take raw.position.val) (certificate.take raw.position.val)

structure ExclusionAt (raw : failure_replay.Exclusion) (snapshot : Snapshot p U32)
    (model : Exclusion snapshot) : Prop where
  table : SnapshotAt raw.snapshot snapshot
  mask : SlotsAt raw.mask model.mask
  proof : List.Forall₂ ProofAt raw.certificate.val model.certificate
  grade : raw.grade.val = model.grade

private theorem covers_next {m : Mask p U32} {grade next : Nat} {entries : List (Entry p U32)}
    {cert : Certificate p} (he : next < entries.length) (hc : next < cert.length)
    (h : Covers m grade (entries.take next) (cert.take next))
    (hcheck : checkEntry m grade entries[next] cert[next] = true) :
    Covers m grade (entries.take (next + 1)) (cert.take (next + 1)) := by
  rw [List.take_succ_eq_append_getElem he, List.take_succ_eq_append_getElem hc]
  exact List.rel_append h (.cons hcheck .nil)

/-- The source-facing result keeps the certified mask and grade explicit. -/
def StatusAt (initial : failure_replay.Cursor) (snapshot : Snapshot p U32)
    (m : Mask p U32) (certificate : Certificate p) : failure_replay.Status → Prop
  | .Rejected raw =>
    ∃ ex : Exclusion snapshot, ExclusionAt raw snapshot ex ∧ ex.mask = m ∧ ex.grade = initial.grade.val ∧
      raw.snapshot = initial.snapshot ∧ raw.certificate = initial.certificate
  | .Invalid => True
  | .Suspended next =>
    CursorAt next snapshot m certificate ∧ next.snapshot = initial.snapshot ∧ next.mask = initial.mask ∧
      next.grade = initial.grade ∧ next.certificate = initial.certificate

/-- A suspended cursor keeps exactly the original witness obligation on its
remaining suffix. Its checked prefix can contribute no compatible row. -/
theorem CursorAt.suffix_exact {raw : failure_replay.Cursor} {snapshot : Snapshot p U32}
    {m : Mask p U32} {certificate : Certificate p} (h : CursorAt raw snapshot m certificate) :
    PossibleIn snapshot.entries raw.grade.val m ↔
      PossibleIn (snapshot.entries.drop raw.position.val) raw.grade.val m := by
  constructor
  · rintro ⟨values, hm, entry, he, hv⟩
    rw [← List.take_append_drop raw.position.val snapshot.entries, List.mem_append] at he
    rcases he with he | he
    · exact (h.covered.sound ⟨values, hm, entry, he, hv⟩).elim
    · exact ⟨values, hm, entry, he, hv⟩
  · rintro ⟨values, hm, entry, he, hv⟩
    refine ⟨values, hm, entry, ?_, hv⟩
    rw [← List.take_append_drop raw.position.val snapshot.entries, List.mem_append]
    exact Or.inr he

private def ScanResult (out : Usize × Usize × Bool) : failure_replay.Scan :=
  ⟨out.1, out.2.1, out.2.2⟩

private structure ScanAt (initial : failure_replay.Cursor) (snapshot : Snapshot p U32)
    (m : Mask p U32) (certificate : Certificate p) (fuel : Usize) (out : failure_replay.Scan) : Prop where
  entries : out.position.val ≤ snapshot.entries.length
  cert : out.position.val ≤ certificate.length
  start : initial.position.val ≤ out.position.val
  budget : out.charged.val ≤ fuel.val
  cost : out.charged.val = out.position.val - initial.position.val + out.invalid.toNat
  checked : Covers m initial.grade.val (snapshot.entries.take out.position.val) (certificate.take out.position.val)
  stop : out.invalid = false → out.position.val = snapshot.entries.length ∨
    out.position.val = certificate.length ∨ out.charged = fuel

private theorem scan_loop_spec (initial : failure_replay.Cursor) (snapshot : Snapshot p U32)
    (m : Mask p U32) (certificate : Certificate p) (fuel : Usize) (h : CursorAt initial snapshot m certificate) :
    failure_replay.scan_loop initial.snapshot.entries initial.certificate initial.mask initial.grade
      initial.position fuel 0#usize ⦃ out => ScanAt initial snapshot m certificate fuel (ScanResult out) ⦄ := by
  have hlenE := h.table.entries.length_eq
  have hlenP := h.proof.length_eq
  unfold failure_replay.scan_loop
  apply loop.spec_decr_nat (fun (pc : Usize × Usize) => snapshot.entries.length - pc.1.val)
    (fun pc => pc.1.val ≤ snapshot.entries.length ∧ pc.1.val ≤ certificate.length ∧
      initial.position.val ≤ pc.1.val ∧ pc.2.val ≤ fuel.val ∧ pc.2.val = pc.1.val - initial.position.val ∧
      Covers m initial.grade.val (snapshot.entries.take pc.1.val) (certificate.take pc.1.val))
  · rintro ⟨position, charged⟩ ⟨he, hp, hs, hf, hc, hchecked⟩
    unfold failure_replay.scan_loop.body
    dsimp only at he hp hs hf hc hchecked ⊢
    have finish (hstop : position.val = snapshot.entries.length ∨ position.val = certificate.length ∨
        charged = fuel) : ScanAt initial snapshot m certificate fuel ⟨position, charged, false⟩ :=
      ⟨he, hp, hs, hf, by simpa using hc, hchecked, fun _ => hstop⟩
    split
    · rename_i hentry
      split
      · rename_i hproof
        split
        · rename_i hroom
          have heRaw : position.val < initial.snapshot.entries.val.length := by scalar_tac
          have hpRaw : position.val < initial.certificate.val.length := by scalar_tac
          have hePure : position.val < snapshot.entries.length := by omega
          have hpPure : position.val < certificate.length := by omega
          step with Usize.add_spec (x := charged) (y := 1#usize) (by scalar_tac) as ⟨charged', hcharged'⟩
          step with Slice.index_usize_spec initial.snapshot.entries position heRaw as ⟨entry, hEntry⟩
          step with Slice.index_usize_spec initial.certificate position hpRaw as ⟨proof, hProof⟩
          have hE : EntryAt entry snapshot.entries[position.val] := by
            rw [hEntry]
            simpa only [List.get_eq_getElem] using h.table.entries.get heRaw hePure
          have hP : ProofAt proof certificate[position.val] := by
            rw [hProof]
            simpa only [List.get_eq_getElem] using h.proof.get hpRaw hpPure
          step with check_entry_spec initial.mask m h.mask initial.grade entry _ hE proof _ hP
            as ⟨accepted, hcheck⟩
          split
          · rename_i hgood
            step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨position', hposition'⟩
            have hcover := covers_next hePure hpPure hchecked (hcheck.symm.trans hgood)
            refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
            simpa only [hposition'] using hcover
          · rw [WP.spec_ok]
            change ScanAt initial snapshot m certificate fuel ⟨position, charged', true⟩
            refine ⟨he, hp, hs, by scalar_tac, ?_, hchecked, ?_⟩
            · change charged'.val = position.val - initial.position.val + 1
              omega
            · intro hfalse
              contradiction
        · rw [WP.spec_ok]
          exact finish (Or.inr (Or.inr (by scalar_tac)))
      · rw [WP.spec_ok]
        exact finish (Or.inr (Or.inl (by scalar_tac)))
    · rw [WP.spec_ok]
      exact finish (Or.inl (by scalar_tac))
  · exact ⟨h.entryBound, h.proofBound, le_rfl, Nat.zero_le _, by simp, h.covered⟩

private theorem scan_spec (initial : failure_replay.Cursor) (snapshot : Snapshot p U32)
    (m : Mask p U32) (certificate : Certificate p) (fuel : Usize) (h : CursorAt initial snapshot m certificate) :
    failure_replay.scan initial.snapshot.entries initial.certificate initial.mask initial.grade
      initial.position fuel ⦃ progress => ScanAt initial snapshot m certificate fuel progress ⦄ := by
  unfold failure_replay.scan
  step with scan_loop_spec initial snapshot m certificate fuel h as ⟨position, charged, invalid, hOut⟩
  exact hOut

/-- Resuming state spends at most the supplied budget and never changes the
snapshot, source grade, mask or certificate being checked. -/
theorem resume_spec (initial : failure_replay.Cursor) (snapshot : Snapshot p U32)
    (m : Mask p U32) (certificate : Certificate p) (fuel : Usize) (h : CursorAt initial snapshot m certificate) :
    failure_replay.Cursor.resume initial fuel ⦃ result =>
      result.charged.val ≤ fuel.val ∧ StatusAt initial snapshot m certificate result.status ⦄ := by
  unfold failure_replay.Cursor.resume
  step with scan_spec initial snapshot m certificate fuel h as ⟨progress, hProgress⟩
  split
  · exact (WP.spec_ok _).mpr ⟨hProgress.budget, trivial⟩
  · have decline :
        (if progress.charged = fuel then
          ok ({ status := .Suspended { initial with position := progress.position }, charged := progress.charged } :
            failure_replay.Report)
        else do
          let charged ← progress.charged + 1#usize
          ok { status := .Invalid, charged }) ⦃ result =>
            result.charged.val ≤ fuel.val ∧ StatusAt initial snapshot m certificate result.status ⦄ := by
      split
      · exact (WP.spec_ok _).mpr ⟨hProgress.budget,
          ⟨h.table, h.mask, h.proof, hProgress.entries, hProgress.cert, hProgress.checked⟩,
          rfl, rfl, rfl, rfl⟩
      · rename_i hn
        have hf := hProgress.budget
        step with Usize.add_spec (x := progress.charged) (y := 1#usize) (by scalar_tac) as ⟨charged, hc⟩
        exact ⟨by scalar_tac, trivial⟩
    have he := h.table.entries.length_eq
    have hp := h.proof.length_eq
    split
    · rename_i hentry
      split
      · rename_i hproof
        have hE : progress.position.val = snapshot.entries.length := by scalar_tac
        have hP : progress.position.val = certificate.length := by scalar_tac
        have hcover := hProgress.checked
        rw [List.take_of_length_le hE.ge, List.take_of_length_le hP.ge] at hcover
        exact (WP.spec_ok _).mpr ⟨hProgress.budget,
          ⟨m, initial.grade.val, certificate, hcover⟩, ⟨h.table, h.mask, h.proof, rfl⟩,
          rfl, rfl, rfl, rfl⟩
      · exact decline
    · exact decline

/-- A fresh check starts at the first alternative marker. -/
theorem replay_spec (raw : failure_replay.Snapshot) (snapshot : Snapshot p U32) (hs : SnapshotAt raw snapshot)
    (rawMask : Slice (Option U32)) (m : Mask p U32) (hm : SlotsAt rawMask m)
    (grade : Usize) (proof : Slice failure_replay.ProofEntry) (certificate : Certificate p)
    (hp : List.Forall₂ ProofAt proof.val certificate) (fuel : Usize) :
    failure_replay.replay raw rawMask grade proof fuel ⦃ result =>
      result.charged.val ≤ fuel.val ∧
      StatusAt ⟨raw, rawMask, grade, proof, 0#usize⟩ snapshot m certificate result.status ⦄ := by
  unfold failure_replay.replay
  have hsize : rawMask.len = raw.parameters := by
    have := hm.length
    have := hs.arity
    scalar_tac
  simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ite_false]
  exact resume_spec ⟨raw, rawMask, grade, proof, 0#usize⟩ snapshot m certificate fuel
    ⟨hs, hm, hp, Nat.zero_le _, Nat.zero_le _, .nil⟩

/-- The proposal is checked on the original immutable table and grade. -/
theorem replay_at_spec (raw : failure_replay.Exclusion) (snapshot : Snapshot p U32) (ex : Exclusion snapshot)
    (h : ExclusionAt raw snapshot ex) (rawMask : Slice (Option U32)) (m : Mask p U32) (hm : SlotsAt rawMask m)
    (fuel : Usize) : failure_replay.Exclusion.replay_at raw rawMask fuel ⦃ result =>
      result.charged.val ≤ fuel.val ∧
      StatusAt ⟨raw.snapshot, rawMask, raw.grade, raw.certificate, 0#usize⟩ snapshot m ex.certificate result.status ⦄ :=
  replay_spec raw.snapshot snapshot h.table rawMask m hm raw.grade raw.certificate ex.certificate h.proof fuel

/-- The exact source-coverage bridge turns a checked rejection into a
bounded source exclusion on the certified public demand. -/
theorem rejected_source_empty {initial : failure_replay.Cursor} {raw : failure_replay.Exclusion}
    {snapshot : Snapshot p U32} {m : Mask p U32} {certificate : Certificate p}
    (h : StatusAt initial snapshot m certificate (.Rejected raw))
    {P : Program} {q : Rel} {observe : Assignment p U32 → GTerm × GTerm}
    (bridge : SourceBridge snapshot P q observe) :
    RwLog.Optimized.levelPairs P initial.grade.val q ∩
      {pair | ∃ v, Mask.Accepts m v ∧ observe v = pair} = ∅ := by
  obtain ⟨ex, _, hm, hg, _, _⟩ := h
  rw [← hm, ← hg]
  exact checkReuse_source_empty bridge ((checkReuse_exact ex ex.mask ex.grade).mpr
    ⟨le_rfl, fun _ _ hpin => hpin⟩)

private def SlotImplies (strong weak : Mask p U32) (i : Fin p) : Prop :=
  ∀ x, weak i = some x → strong i = some x

private def PrefixImplies (strong weak : Mask p U32) (stop : Nat) : Prop :=
  ∀ i : Fin p, i.val < stop → SlotImplies strong weak i

private theorem PrefixImplies.next {strong weak : Mask p U32} {i : Fin p}
    (h : PrefixImplies strong weak i.val) (hi : SlotImplies strong weak i) :
    PrefixImplies strong weak (i.val + 1) := by
  intro j hj
  by_cases hlt : j.val < i.val
  · exact h j hlt
  · have he : j = i := Fin.ext (by omega)
    simpa [he] using hi

private theorem has_value_spec (available : Option U32) (value : U32) :
    failure_replay.has_value available value ⦃ out => out = true ↔ available = some value ⦄ := by
  cases available <;> simp [failure_replay.has_value]

private theorem implies_loop_spec (strong weak : Slice (Option U32)) (s w : Mask p U32)
    (hs : SlotsAt strong s) (hw : SlotsAt weak w) (index : Usize) (hi : index.val ≤ p)
    (hprefix : PrefixImplies s w index.val) :
    failure_replay.implies_loop strong weak index ⦃ out =>
      out.val ≤ p ∧ PrefixImplies s w out.val ∧ ∀ h : out.val < p, ¬ SlotImplies s w ⟨out.val, h⟩ ⦄ := by
  have weakLength := hw.length
  unfold failure_replay.implies_loop
  apply loop.spec_decr_nat (fun i : Usize => p - i.val)
    (fun i => i.val ≤ p ∧ PrefixImplies s w i.val)
  · intro current ⟨hbound, hpre⟩
    unfold failure_replay.implies_loop.body
    dsimp only
    split
    · rename_i hNative
      have hSlot : current.val < p := by scalar_tac
      step with index_slot_spec weak w hw current hSlot as ⟨needed, hNeed⟩
      cases needed with
      | none =>
        step with Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
        have hslot : SlotImplies s w ⟨current.val, hSlot⟩ := by
          intro x hx
          rw [← hNeed] at hx
          contradiction
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hNext]
        exact hpre.next hslot
      | some value =>
        step with index_slot_spec strong s hs current hSlot as ⟨available, hAvailable⟩
        step with has_value_spec available value as ⟨fits, hFit⟩
        split
        · rename_i hYes
          step with Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac) as ⟨next, hNext⟩
          have hslot : SlotImplies s w ⟨current.val, hSlot⟩ := by
            intro x hx
            have hv : value = x := Option.some.inj (hNeed.trans hx)
            subst x
            exact hAvailable.symm.trans (hFit.mp hYes)
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hNext]
          exact hpre.next hslot
        · rename_i hNo
          rw [WP.spec_ok]
          refine ⟨hbound, hpre, fun _ hslot => hNo (hFit.mpr ?_)⟩
          exact hAvailable.trans (hslot value hNeed.symm)
    · rw [WP.spec_ok]
      exact ⟨hbound, hpre, fun h _ => by scalar_tac⟩
  · exact ⟨hi, hprefix⟩

/-- Native mask implication compares exactly the certified bound slots. -/
theorem implies_spec (strong weak : Slice (Option U32)) (s w : Mask p U32)
    (hs : SlotsAt strong s) (hw : SlotsAt weak w) :
    failure_replay.implies strong weak ⦃ result => result = true ↔ Mask.Implies s w ⦄ := by
  unfold failure_replay.implies
  have hzero : PrefixImplies s w 0 := fun _ hi => (Nat.not_lt_zero _ hi).elim
  step with implies_loop_spec strong weak s w hs hw 0#usize (by simp) hzero as ⟨out, hb, hp, hBad⟩
  have hlen := hw.length
  simp only [decide_eq_true_eq]
  constructor
  · intro h i x hx
    exact hp i (by scalar_tac) x hx
  · intro h
    by_contra hneq
    have hlt : out.val < p := by scalar_tac
    exact hBad hlt (h ⟨out.val, hlt⟩)

/-- Reuse is exact within its reserved work allowance. A larger requested
grade or a missing certified premise cannot reuse the exclusion. -/
theorem probe_spec (raw : failure_replay.Exclusion) (snapshot : Snapshot p U32) (ex : Exclusion snapshot)
    (h : ExclusionAt raw snapshot ex) (rawMask : Slice (Option U32)) (m : Mask p U32)
    (hm : SlotsAt rawMask m) (grade fuel : Usize) :
    failure_replay.Exclusion.probe raw rawMask grade fuel ⦃ result =>
      if p + 1 ≤ fuel.val then result.answer = some (checkReuse ex m grade.val) ∧ result.charged.val = p + 1
      else result.answer = none ∧ result.charged.val = 0 ⦄ := by
  have hmLen := hm.length
  have hmOld := h.mask.length
  have hArity := h.table.arity
  have hsize : rawMask.len = raw.snapshot.parameters := by scalar_tac
  unfold failure_replay.Exclusion.probe
  simp only [hsize, bne_self_eq_false, Bool.false_eq_true, ite_false]
  split
  · rename_i hFuel
    have hout : ¬p + 1 ≤ fuel.val := by scalar_tac
    simp [hout]
  · rename_i hFuel
    have hout : p + 1 ≤ fuel.val := by scalar_tac
    simp only [hout, ite_true]
    split
    · rename_i hGrade
      step with implies_spec rawMask raw.mask m ex.mask hm h.mask as ⟨fits, hfit⟩
      step with Usize.add_spec (x := raw.mask.len) (y := 1#usize) (by scalar_tac) as ⟨charged, hCharge⟩
      refine ⟨congrArg some ?_, by scalar_tac⟩
      apply Bool.eq_iff_iff.mpr
      rw [hfit, checkReuse_exact]
      exact ⟨fun hImp => ⟨by have := h.grade; scalar_tac, hImp⟩, And.right⟩
    · rename_i hGrade
      step with Usize.add_spec (x := raw.mask.len) (y := 1#usize) (by scalar_tac) as ⟨charged, hCharge⟩
      refine ⟨congrArg some ?_, by scalar_tac⟩
      apply Bool.eq_iff_iff.mpr
      rw [checkReuse_exact]
      exact ⟨fun hFalse => Bool.noConfusion hFalse, fun ⟨hGrade', _⟩ => by have := h.grade; scalar_tac⟩

/-- A successful probe excludes exactly the source slice to which the plan
has a coverage bridge, at the certified derivation budget and demand. -/
theorem probe_source_empty_spec (raw : failure_replay.Exclusion) (snapshot : Snapshot p U32)
    (ex : Exclusion snapshot) (h : ExclusionAt raw snapshot ex) (rawMask : Slice (Option U32))
    (m : Mask p U32) (hm : SlotsAt rawMask m) (grade fuel : Usize)
    (P : Program) (q : Rel) (observe : Assignment p U32 → GTerm × GTerm)
    (bridge : SourceBridge snapshot P q observe) :
    failure_replay.Exclusion.probe raw rawMask grade fuel ⦃ result =>
      result.charged.val ≤ fuel.val ∧ (result.answer = some true →
        RwLog.Optimized.levelPairs P grade.val q ∩ {pair | ∃ v, Mask.Accepts m v ∧ observe v = pair} = ∅) ⦄ := by
  refine WP.spec_mono (probe_spec raw snapshot ex h rawMask m hm grade fuel) ?_
  intro out ho
  split at ho
  · rename_i hbound
    refine ⟨ho.2.trans_le hbound, fun hyes => checkReuse_source_empty (exclusion := ex) bridge ?_⟩
    exact Option.some.inj (ho.1.symm.trans hyes)
  · exact ⟨by simp [ho.2], fun hyes => by rw [ho.1] at hyes; contradiction⟩

end RwLogVerified.FailureReplay
