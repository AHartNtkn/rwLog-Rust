import RwLogVerified.NativeMatcher

/-! Reachable BTreeSet payloads are strictly ordered by the actual Rust pair comparator. -/

namespace RwLogVerified.NativeMemo

open Aeneas Aeneas.Std Result

abbrev Key := Usize × Usize
abbrev Raw := rwlog_native_answers.rwlog_term.unify.NativeMemo
abbrev NView := rwlog_native_answers.rwlog_term.view.View
abbrev View := Runtime.Term.View
abbrev NativeOps := rwlog_native_answers.rwlog_term.unify.OccursMemo
abbrev live := rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.Rwlog_termUnifyOccursMemo

private def ordered (a b : Key) : Prop := a.1.val < b.1.val ∨ a.1 = b.1 ∧ a.2.val < b.2.val

private instance (a b : Key) : Decidable (ordered a b) := inferInstanceAs (Decidable (_ ∨ _ ∧ _))

def Valid (raw : Raw) : Prop := List.Pairwise ordered raw

instance (raw : Raw) : Decidable (Valid raw) := inferInstanceAs (Decidable (List.Pairwise ordered raw))

abbrev Carrier := { raw : Raw // Valid raw }

private theorem ordered_trans {a b c : Key} (first : ordered a b) (second : ordered b c) : ordered a c := by
  rcases first with ab | ⟨ab, tailsAB⟩ <;> rcases second with bc | ⟨bc, tailsBC⟩
  · exact .inl (Nat.lt_trans ab bc)
  · exact .inl (by rw [← bc]; exact ab)
  · exact .inl (by rw [ab]; exact bc)
  · exact .inr ⟨ab.trans bc, Nat.lt_trans tailsAB tailsBC⟩

private theorem ordered_ne {a b : Key} (bounds : ordered a b) : a ≠ b := by
  intro same
  subst b
  simp [ordered] at bounds

private abbrev rustOrd : core.cmp.Ord Key :=
  rwlog_native_answers.Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize

private def keyOrder (a b : Key) : Ordering :=
  match compare a.1.val b.1.val with
  | .eq => compare a.2.val b.2.val
  | earlier => earlier

private theorem compare_exact (a b : Key) : Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdUsize core.cmp.OrdUsize a b = .ok (keyOrder a b) := by
  simp [Pair.Insts.CoreCmpOrd.cmp, core.cmp.impls.OrdUsize.cmp, liftFun2, keyOrder]
  cases compare a.1.val b.1.val <;> rfl

private theorem keyOrder_lt {a b : Key} (observed : keyOrder a b = .lt) : ordered a b := by
  cases seen : compare a.1.val b.1.val <;> simp [keyOrder, seen] at observed
  case lt => exact .inl (Nat.compare_eq_lt.mp seen)
  case eq => exact .inr ⟨UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp seen), Nat.compare_eq_lt.mp observed⟩

private theorem keyOrder_eq {a b : Key} (observed : keyOrder a b = .eq) : a = b := by
  cases seen : compare a.1.val b.1.val <;> simp [keyOrder, seen] at observed
  case eq =>
    exact Prod.ext (UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp seen))
      (UScalar.eq_of_val_eq observed)

private theorem keyOrder_gt {a b : Key} (observed : keyOrder a b = .gt) : ordered b a := by
  cases seen : compare a.1.val b.1.val <;> simp [keyOrder, seen] at observed
  case gt => exact .inl (Nat.compare_eq_gt.mp seen)
  case eq => exact .inr ⟨(UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp seen)).symm, Nat.compare_eq_gt.mp observed⟩

private theorem contains_ordered (query : Key) (raw : Raw) (valid : Valid raw) :
    StdStorage.contains (core.borrow.Borrow.Blanket Key) rustOrd query raw ⦃ found =>
      found = true ↔ query ∈ raw ⦄ := by
  induction raw with
  | nil => simp [StdStorage.contains]
  | cons key rest ih =>
    have ⟨earlier, sorted⟩ := List.pairwise_cons.mp valid
    simp [StdStorage.contains, core.borrow.Borrow.Blanket, core.borrow.Borrow.Blanket.borrow, compare_exact]
    cases checked : keyOrder query key with
    | lt =>
      have impossible : query ∉ key :: rest := by
        intro found
        rcases List.mem_cons.mp found with same | later
        · exact ordered_ne (keyOrder_lt checked) same
        · exact ordered_ne (ordered_trans (keyOrder_lt checked) (earlier query later)) rfl
      simp
      simpa [List.mem_cons] using impossible
    | eq => simp [keyOrder_eq checked]
    | gt => simpa [List.mem_cons, (ordered_ne (keyOrder_gt checked)).symm] using ih sorted

private theorem insert_ordered (query : Key) (raw : Raw) (valid : Valid raw) :
    StdStorage.insertAscending rustOrd query raw ⦃ out =>
      Valid out.2 ∧ ∀ other, other ∈ out.2 ↔ other = query ∨ other ∈ raw ⦄ := by
  induction raw with
  | nil => simp [StdStorage.insertAscending, Valid]
  | cons key rest ih =>
    have ⟨earlier, sorted⟩ := List.pairwise_cons.mp valid
    simp only [StdStorage.insertAscending, compare_exact, bind_ok]
    cases checked : keyOrder query key with
    | lt =>
      apply (WP.spec_ok _).mpr
      refine ⟨List.pairwise_cons.mpr ⟨?_, valid⟩, fun _ => List.mem_cons⟩
      intro other member
      rcases List.mem_cons.mp member with rfl | later
      · exact keyOrder_lt checked
      · exact ordered_trans (keyOrder_lt checked) (earlier other later)
    | eq =>
      apply (WP.spec_ok _).mpr
      have same := keyOrder_eq checked
      subst query
      exact ⟨valid, fun _ => by simp⟩
    | gt =>
      refine WP.spec_bind (ih sorted) ?_
      rintro ⟨fresh, updated⟩ ⟨normal, exactMembers⟩
      apply (WP.spec_ok _).mpr
      refine ⟨List.pairwise_cons.mpr ⟨?_, normal⟩, ?_⟩
      · intro other member
        rcases (exactMembers other).mp member with rfl | older
        · exact keyOrder_gt checked
        · exact earlier other older
      · intro other
        simp [exactMembers, or_left_comm]

def members (memo : Carrier) : Set View := fun handle => (handle.term, handle.offset) ∈ memo.val

private theorem native_contains (memo : Carrier) (handle : NView) :
    live.contains memo.val handle ⦃ found => found = true ↔ (handle.term, handle.offset) ∈ memo.val ⦄ := by
  exact contains_ordered _ _ memo.property

private theorem native_remember (memo : Carrier) (handle : NView) :
    live.remember memo.val handle ⦃ raw => Valid raw ∧ ∀ other, other ∈ raw ↔
      other = (handle.term, handle.offset) ∨ other ∈ memo.val ⦄ := by
  exact WP.spec_bind (insert_ordered _ _ memo.property) (fun out proof => by
    cases out; exact (WP.spec_ok _).mpr proof)

private theorem native_discard (memo : Carrier) :
    live.discard_one memo.val ⦃ out => Valid out.2 ∧
      match memo.val with
      | [] => out = (false, [])
      | first :: rest => out = (true, rest) ∧ first ∉ rest ⦄ := by
  obtain ⟨raw, admissible⟩ := memo
  cases raw with
  | nil => simp [rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.Rwlog_termUnifyOccursMemo.discard_one,
      alloc.collections.btree.set.BTreeSet.pop_first, StdStorage.removeFirst, Valid]
  | cons first rest =>
    have ⟨before, valid⟩ := List.pairwise_cons.mp admissible
    simp [rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.Rwlog_termUnifyOccursMemo.discard_one,
      alloc.collections.btree.set.BTreeSet.pop_first, StdStorage.removeFirst]
    refine ⟨valid, ?_⟩
    exact fun later => ordered_ne (before first later) rfl

/-- Each operation is the extracted native BTreeSet operation. The checks
refine its successful result to the reachable ordered carrier. -/
def lifted : NativeOps Carrier where
  empty := .ok ⟨[], List.Pairwise.nil⟩
  contains memo view := live.contains memo.val view
  remember memo view := do
    let raw ← live.remember memo.val view
    if valid : Valid raw then .ok ⟨raw, valid⟩ else .fail .panic
  discard_one memo := do
    let (changed, raw) ← live.discard_one memo.val
    if valid : Valid raw then .ok (changed, ⟨raw, valid⟩) else .fail .panic

open NativeMatcher (memoAdapter effectMap MemoTransport eraseState eraseResume)

private theorem returns {α : Type} {run : Result α} {P : α → Prop}
    (law : run ⦃ P ⦄) : ∃ value, run = .ok value ∧ P value := by
  cases run with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp law⟩
  | vis eff cont => exact ((WP.spec_vis eff cont).mp law).elim
  | div => exact (WP.spec_div.mp law).elim

theorem lifted_transport : MemoTransport Subtype.val lifted live := by
  constructor
  · intro memo handle
    rfl
  · intro memo handle
    obtain ⟨raw, returned, valid, _⟩ := returns (native_remember memo handle)
    change effectMap Subtype.val (Aeneas.Std.bind (live.remember memo.val handle) _) = _
    rw [returned]
    simp [valid, effectMap]
  · intro memo
    obtain ⟨⟨changed, raw⟩, returned, valid, _⟩ := returns (native_discard memo)
    change Valid raw at valid
    change effectMap (fun out : Bool × Carrier => (out.1, out.2.val)) (Aeneas.Std.bind (live.discard_one memo.val) _) = _
    rw [returned]
    simp [valid, effectMap]

private theorem view_key (handle other : View) :
    (handle.term, handle.offset) = (other.term, other.offset) ↔ handle = other := by
  obtain ⟨handleId, handleOffset⟩ := handle
  obtain ⟨otherId, otherOffset⟩ := other
  simp

private theorem discard_laws (memo : Carrier) : (memoAdapter lifted).discard_one memo ⦃ (changed, after) =>
    if changed then ∃ handle ∈ members memo, members after = members memo \ {handle}
    else members memo = ∅ ∧ members after = ∅ ⦄ := by
  change (do
    let (changed, raw) ← live.discard_one memo.val
    if valid : Valid raw then .ok (changed, (⟨raw, valid⟩ : Carrier)) else .fail .panic) ⦃ _ ⦄
  refine WP.spec_bind (native_discard memo) ?_
  rintro ⟨changed, raw⟩ ⟨valid, receipt⟩
  change Valid raw at valid
  change (if active : Valid raw then .ok (changed, (⟨raw, active⟩ : Carrier)) else .fail .panic) ⦃ _ ⦄
  rw [dite_eq_left valid, WP.spec_ok]
  cases source : memo.val with
  | nil =>
    rw [source] at receipt
    change (changed, raw) = (false, []) at receipt
    cases receipt
    constructor
    · ext handle
      change (handle.term, handle.offset) ∈ memo.val ↔ handle ∈ (∅ : Set View)
      simp [source]
    · ext handle
      change (handle.term, handle.offset) ∈ ([] : Raw) ↔ handle ∈ (∅ : Set View)
      simp
  | cons first rest =>
    rw [source] at receipt
    change (changed, raw) = (true, rest) ∧ first ∉ rest at receipt
    obtain ⟨same, removed⟩ := receipt
    have taken := congrArg Prod.fst same
    have tail := congrArg Prod.snd same
    change changed = true at taken
    change raw = rest at tail
    subst changed
    subst raw
    let handle : View := ⟨first.1, first.2⟩
    have aligned : (handle.term, handle.offset) = first := rfl
    refine ⟨handle, ?_, ?_⟩
    · change (handle.term, handle.offset) ∈ memo.val
      rw [source, aligned]
      exact List.mem_cons_self
    · ext target
      change (target.term, target.offset) ∈ rest ↔
        (target.term, target.offset) ∈ memo.val ∧ target ≠ handle
      rw [source, List.mem_cons, ← aligned, view_key]
      constructor
      · intro kept
        refine ⟨.inr kept, ?_⟩
        intro same
        subst target
        exact removed (aligned ▸ kept)
      · rintro ⟨present, notRemoved⟩
        exact present.elim (fun eq => (notRemoved eq).elim) id

theorem lifted_laws : Runtime.Term.MemoLaws (memoAdapter lifted) members where
  empty := by
    simp [memoAdapter, lifted]
    ext handle
    change (handle.term, handle.offset) ∈ ([] : Raw) ↔ handle ∈ (∅ : Set View)
    simp
  contains := fun memo handle => native_contains memo ⟨handle.term, handle.offset⟩
  remember := by
    intro memo handle
    change (do
      let raw ← live.remember memo.val ⟨handle.term, handle.offset⟩
      if valid : Valid raw then .ok (⟨raw, valid⟩ : Carrier) else .fail .panic) ⦃ _ ⦄
    refine WP.spec_bind (native_remember memo _) ?_
    intro raw receipt
    obtain ⟨valid, membership⟩ := receipt
    simp only [valid, ↓reduceDIte, WP.spec_ok]
    ext target
    change (target.term, target.offset) ∈ raw ↔ target = handle ∨ (target.term, target.offset) ∈ memo.val
    rw [membership, view_key]
  discardOne := discard_laws

def admit (self : NativeMatcher.NState Raw) (valid : Valid self.memo) : NativeMatcher.NState Carrier :=
  ⟨self.bindings, self.pending, self.occurs, self.phase, ⟨self.memo, valid⟩⟩

private theorem spec_map {α β : Type} (f : α → β) {run : Result α} {P : α → Prop}
    (law : run ⦃ P ⦄) {Q : β → Prop} (preserved : ∀ value, P value → Q (f value)) :
    effectMap f run ⦃ Q ⦄ :=
  WP.spec_bind law (fun value hv => (WP.spec_ok _).mpr (preserved value hv))

/-- Every bounded resume of the exact native matcher yields an ordered memo
and the verified unifier's semantic receipt with the same state and credits. -/
theorem live_resume_correct (source : Slice NativeMatcher.NNode)
    (names : Nat → RwLog.Sym) (injective : Function.Injective names) (self : NativeMatcher.NState Raw)
    (work : Usize) (valid : Valid self.memo)
    (ready : Runtime.Term.CanRun members (NativeMatcher.nodes source) names (NativeMatcher.state (admit self valid)) work) :
    rwlog_native_answers.rwlog_term.unify.Unification.resume live self source work ⦃ result after remaining =>
      ∃ checked : NativeMatcher.NState Carrier, eraseState Subtype.val checked = after ∧
        Runtime.Term.RunAt members (NativeMatcher.nodes source) names (NativeMatcher.state (admit self valid)) work
          (NativeMatcher.status result) (NativeMatcher.state checked) remaining ⦄ := by
  have exactResume := NativeMatcher.resume_correct lifted members lifted_laws source names injective (admit self valid) work ready
  have same := NativeMatcher.resume_erases Subtype.val lifted live lifted_transport source (admit self valid) work
  change effectMap (eraseResume Subtype.val) _ =
    rwlog_native_answers.rwlog_term.unify.Unification.resume live self source work at same
  rw [← same]
  refine spec_map (eraseResume Subtype.val) exactResume ?_
  rintro ⟨result, after, remaining⟩ receipt
  exact ⟨after, rfl, receipt⟩

/-- Solved is an exact most-general unifier certificate for the returned
native register bank. Its memo premise concerns the concrete BTreeSet's
reachable representation, with no abstract collection laws to supply. -/
theorem live_solved_principal (source : Slice NativeMatcher.NNode)
    (names : Nat → RwLog.Sym) (injective : Function.Injective names) (self after : NativeMatcher.NState Raw)
    (work remaining : Usize) (valid : Valid self.memo)
    (ready : Runtime.Term.CanRun members (NativeMatcher.nodes source) names (NativeMatcher.state (admit self valid)) work)
    (returned : rwlog_native_answers.rwlog_term.unify.Unification.resume live self source work = .ok (.Solved, after, remaining)) :
    Valid after.memo ∧ ∃ θ, Runtime.Term.Model (NativeMatcher.nodes source) names
        (NativeMatcher.bindings after.bindings).val.length (NativeMatcher.bindings after.bindings).val θ ∧
      Runtime.Term.Meaning (NativeMatcher.nodes source) names (NativeMatcher.state self) θ ∧
      ∀ {W : Type} (σ : Nat → RwLog.Term W), Runtime.Term.Meaning (NativeMatcher.nodes source) names (NativeMatcher.state self) σ →
        ∀ x, (θ x).bind σ = σ x := by
  have outcome := live_resume_correct source names injective self work valid ready
  rw [returned, WP.spec_ok] at outcome
  obtain ⟨checked, erased, receipt⟩ := outcome
  subst after
  refine ⟨checked.memo.property, ?_⟩
  exact receipt.2.2.2.1

private abbrev NState := NativeMatcher.NState

private def newMatcher (registers : NativeEquation.Registers)
    (pending : alloc.vec.Vec (NView × NView)) : NState Raw :=
  ⟨registers, pending, alloc.vec.Vec.new _, .Pending, []⟩

private theorem new_exact (registers : NativeEquation.Registers) (pending : alloc.vec.Vec (NView × NView)) :
    rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers pending =
      .ok (newMatcher registers pending) := by
  simp [rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new, rwlog_native_answers.rwlog_term.unify.Unification.with_memo,
    rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.Rwlog_termUnifyOccursMemo.empty,
    rwlog_native_answers.rwlog_term.unify.NativeMemo.Insts.CoreDefaultDefault.default,
    alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default, newMatcher]

theorem new_matcher_ready (source : Slice NativeMatcher.NNode) (names : Nat → RwLog.Sym)
    (registers : NativeEquation.Registers) (pending : alloc.vec.Vec (NView × NView)) (work : Usize)
    (unused : ∀ slot, Runtime.Term.slot (NativeMatcher.bindings registers).val slot = none)
    (well : ∀ pair ∈ pending.val, Runtime.Term.WellEquation (NativeMatcher.nodes source) names
      (NativeMatcher.bindings registers).val.length (NativeMatcher.equation pair))
    (pairRoom : pending.val.length + 2 * work.val ≤ Usize.max) (frameRoom : 2 * work.val ≤ Usize.max) :
    rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers pending ⦃ self =>
      ∃ valid : Valid self.memo, Runtime.Term.CanRun members (NativeMatcher.nodes source) names
        (NativeMatcher.state (admit self valid)) work ⦄ := by
  rw [new_exact, WP.spec_ok]
  have valid : Valid (newMatcher registers pending).memo := List.Pairwise.nil
  let initial := NativeMatcher.state (admit (newMatcher registers pending) valid)
  refine ⟨valid, ?_⟩
  change Runtime.Term.CanRun members (NativeMatcher.nodes source) names initial work
  exact Runtime.Term.initial_ready members (NativeMatcher.nodes source) names initial.bindings initial.pending work .var
    (Runtime.Term.Model.empty _ _ _ _ unused) (by
      intro pair member
      simp only [initial, NativeMatcher.state_pending_values, admit, newMatcher] at member
      obtain ⟨original, present, rfl⟩ := List.mem_map.mp member
      exact well original present) initial.memo (by
        ext handle
        change (handle.term, handle.offset) ∈ ([] : Raw) ↔ handle ∈ (∅ : Set View)
        simp) (by
          constructor
          · simpa [Runtime.Term.initialState, initial, NativeMatcher.state_pending_values, admit, newMatcher] using pairRoom
          · simpa [Runtime.Term.initialState, alloc.vec.Vec.new] using frameRoom)

/-- An actual one-credit successful Match step installs a register bank
whose readback model is principal for the complete pre-step matcher relation. -/
theorem answer_match_principal (arena : NativeEquation.Arena) (terms : rwlog_native_answers.Terms)
    (names : Nat → RwLog.Sym) (injective : Function.Injective names) (self after : NState Raw)
    (remaining : Usize) (valid : Valid self.memo)
    (ready : Runtime.Term.CanRun members (NativeObservation.termSlice arena) names (NativeMatcher.state (admit self valid)) 1#usize)
    (returned : rwlog_native_answers.rwlog_term.unify.Unification.resume live self (alloc.vec.Vec.deref arena.nodes) 1#usize =
      .ok (.Solved, after, remaining)) :
    ∃ rb : rwlog_native_answers.Readback,
      rwlog_native_answers.AnswerJob.step ⟨.Solve (.Match (terms, self))⟩ arena =
        .ok (.Ok (.Pending ⟨.Solve (.Read rb)⟩), arena) ∧
      Valid after.memo ∧ ∃ θ, Runtime.Term.Model (NativeObservation.termSlice arena) names
        (NativeEquation.readbackBindings rb).val.length (NativeEquation.readbackBindings rb).val θ ∧
      Runtime.Term.Meaning (NativeObservation.termSlice arena) names (NativeMatcher.state self) θ ∧
      ∀ {W : Type} (σ : Nat → RwLog.Term W), Runtime.Term.Meaning (NativeObservation.termSlice arena) names (NativeMatcher.state self) σ →
        ∀ x, (θ x).bind σ = σ x := by
  have result := live_solved_principal _ names injective self after 1#usize remaining valid ready returned
  refine ⟨NativeEquation.initialReadback terms after.bindings,
    NativeEquation.step_match_solved arena terms self after remaining returned, ?_⟩
  rw [NativeEquation.readbackBindings]
  exact result

structure Ready (source : Slice NativeMatcher.NNode) (names : Nat → RwLog.Sym)
    (current : NState Raw) : Prop where
  valid : Valid current.memo
  well : ∃ θ, Runtime.Term.KernelWell members (NativeMatcher.nodes source) names (NativeMatcher.state (admit current valid)) θ

theorem resume_preserves (source : Slice NativeMatcher.NNode) (names : Nat → RwLog.Sym)
    (injective : Function.Injective names) (before after : NState Raw) (ready : Ready source names before)
    (work remaining : Usize) (room : Runtime.Term.Room (NativeMatcher.state before) work) (result : NativeMatcher.NStatus)
    (returned : rwlog_native_answers.rwlog_term.unify.Unification.resume live before source work = .ok (result, after, remaining)) :
    Ready source names after ∧
    ∀ {W : Type} (σ : Nat → RwLog.Term W), Runtime.Term.Meaning (NativeMatcher.nodes source) names (NativeMatcher.state before) σ ↔
      Runtime.Term.Meaning (NativeMatcher.nodes source) names (NativeMatcher.state after) σ := by
  have receipt := live_resume_correct source names injective before work ready.valid ⟨ready.well, room⟩
  rw [returned, WP.spec_ok] at receipt
  obtain ⟨checked, rfl, exactRun⟩ := receipt
  refine ⟨⟨checked.memo.property, ?_⟩, exactRun.2.2.1.2⟩
  exact exactRun.1.1

/-- Successive real matcher resumptions on the same immutable node slice.
A trace records the original bounded opportunities and the exact final state. -/
inductive ResumeTrace (source : Slice NativeMatcher.NNode) : NState Raw → NState Raw → Prop where
  | start (initial : NState Raw) : ResumeTrace source initial initial
  | extend {initial before after : NState Raw} {work remaining : Usize} {result : NativeMatcher.NStatus} :
      ResumeTrace source initial before → Runtime.Term.Room (NativeMatcher.state before) work →
      rwlog_native_answers.rwlog_term.unify.Unification.resume live before source work = .ok (result, after, remaining) →
      ResumeTrace source initial after

theorem trace_preserves (source : Slice NativeMatcher.NNode) (names : Nat → RwLog.Sym)
    (injective : Function.Injective names) {initial final : NState Raw}
    (ready : Ready source names initial) (trace : ResumeTrace source initial final) :
    Ready source names final ∧
    ∀ {W : Type} (σ : Nat → RwLog.Term W), Runtime.Term.Meaning (NativeMatcher.nodes source) names (NativeMatcher.state initial) σ ↔
      Runtime.Term.Meaning (NativeMatcher.nodes source) names (NativeMatcher.state final) σ := by
  induction trace with
  | start => exact ⟨ready, fun _ => Iff.rfl⟩
  | extend _ room returned ih =>
    have next := resume_preserves source names injective _ _ ih.1 _ _ room _ returned
    exact ⟨next.1, fun σ => (ih.2 σ).trans (next.2 σ)⟩

/-- The live match handoff returns a principal readback model for the
original matcher relation, including equations discharged on earlier credits. -/
theorem answer_trace_principal (arena : NativeEquation.Arena) (terms : rwlog_native_answers.Terms)
    (names : Nat → RwLog.Sym) (injective : Function.Injective names) (initial before after : NState Raw)
    (remaining : Usize) (sourceReady : Ready (alloc.vec.Vec.deref arena.nodes) names initial)
    (trace : ResumeTrace (alloc.vec.Vec.deref arena.nodes) initial before)
    (room : Runtime.Term.Room (NativeMatcher.state before) 1#usize)
    (returned : rwlog_native_answers.rwlog_term.unify.Unification.resume live before (alloc.vec.Vec.deref arena.nodes) 1#usize =
      .ok (.Solved, after, remaining)) :
    ∃ rb : rwlog_native_answers.Readback,
      rwlog_native_answers.AnswerJob.step ⟨.Solve (.Match (terms, before))⟩ arena =
        .ok (.Ok (.Pending ⟨.Solve (.Read rb)⟩), arena) ∧
      Valid after.memo ∧ ∃ θ, Runtime.Term.Model (NativeObservation.termSlice arena) names
        (NativeEquation.readbackBindings rb).val.length (NativeEquation.readbackBindings rb).val θ ∧
      Runtime.Term.Meaning (NativeObservation.termSlice arena) names (NativeMatcher.state initial) θ ∧
      ∀ {W : Type} (σ : Nat → RwLog.Term W), Runtime.Term.Meaning (NativeObservation.termSlice arena) names (NativeMatcher.state initial) σ →
        ∀ x, (θ x).bind σ = σ x := by
  have ⟨ready, meaning⟩ := trace_preserves _ names injective sourceReady trace
  obtain ⟨rb, observed, valid, θ, model, sound, principal⟩ :=
    answer_match_principal arena terms names injective before after remaining ready.valid ⟨ready.well, room⟩ returned
  exact ⟨rb, observed, valid, θ, model, (meaning θ).mpr sound, fun σ h => principal σ ((meaning σ).mp h)⟩

/-- For the actual fresh matcher with one original equation, the solver's
initial meaning is exactly that equation on all ground assignments. -/
theorem initial_equation_meaning (source : Slice NativeMatcher.NNode) (names : Nat → RwLog.Sym)
    (registers : NativeEquation.Registers) (pending : alloc.vec.Vec (NView × NView))
    (left right : NView) (lhs rhs : RwLog.Pat)
    (original : pending.val = [(left, right)])
    (unused : ∀ slot, Runtime.Term.slot (NativeMatcher.bindings registers).val slot = none)
    (leftAt : Runtime.Term.TermAt (NativeMatcher.nodes source) names (NativeMatcher.bindings registers).val.length
      (NativeMatcher.view left) lhs)
    (rightAt : Runtime.Term.TermAt (NativeMatcher.nodes source) names (NativeMatcher.bindings registers).val.length
      (NativeMatcher.view right) rhs) :
    rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers pending ⦃ self =>
      ∀ {W : Type} (σ : Nat → RwLog.Term W),
        Runtime.Term.Meaning (NativeMatcher.nodes source) names (NativeMatcher.state self) σ ↔ lhs.bind σ = rhs.bind σ ⦄ := by
  rw [new_exact, WP.spec_ok]
  intro W σ
  let initial := NativeMatcher.state (newMatcher registers pending)
  change Runtime.Term.Meaning (NativeMatcher.nodes source) names
    (Runtime.Term.initialState initial.bindings initial.pending initial.memo) σ ↔ _
  rw [Runtime.Term.empty_initial_meaning (NativeMatcher.nodes source) names initial.bindings initial.pending σ initial.memo unused]
  have selected : initial.pending.val = [(NativeMatcher.view left, NativeMatcher.view right)] := by
    simp [initial, NativeMatcher.state_pending_values, newMatcher, original, NativeMatcher.equation]
  rw [selected, Runtime.Term.eqs_sat_one]
  exact Runtime.Term.eq_sat_exact σ leftAt rightAt

/-- On a retained arena slice, the actual final Match handoff installs an
MGU for the two equation operands given to the actual native constructor. -/
theorem answer_equation_trace_principal (arena : NativeEquation.Arena) (terms : rwlog_native_answers.Terms)
    (names : Nat → RwLog.Sym) (injective : Function.Injective names) (registers : NativeEquation.Registers)
    (pending : alloc.vec.Vec (NView × NView)) (left right : NView) (lhs rhs : RwLog.Pat)
    (initial before after : NState Raw) (remaining : Usize)
    (original : pending.val = [(left, right)])
    (unused : ∀ slot, Runtime.Term.slot (NativeMatcher.bindings registers).val slot = none)
    (leftAt : Runtime.Term.TermAt (NativeObservation.termSlice arena) names (NativeMatcher.bindings registers).val.length
      (NativeMatcher.view left) lhs)
    (rightAt : Runtime.Term.TermAt (NativeObservation.termSlice arena) names (NativeMatcher.bindings registers).val.length
      (NativeMatcher.view right) rhs)
    (initialized : rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers pending = .ok initial)
    (trace : ResumeTrace (alloc.vec.Vec.deref arena.nodes) initial before)
    (room : Runtime.Term.Room (NativeMatcher.state before) 1#usize)
    (returned : rwlog_native_answers.rwlog_term.unify.Unification.resume live before (alloc.vec.Vec.deref arena.nodes) 1#usize =
      .ok (.Solved, after, remaining)) :
    ∃ rb : rwlog_native_answers.Readback,
      rwlog_native_answers.AnswerJob.step ⟨.Solve (.Match (terms, before))⟩ arena =
        .ok (.Ok (.Pending ⟨.Solve (.Read rb)⟩), arena) ∧
      Valid after.memo ∧ ∃ θ, Runtime.Term.Model (NativeObservation.termSlice arena) names
        (NativeEquation.readbackBindings rb).val.length (NativeEquation.readbackBindings rb).val θ ∧
      lhs.bind θ = rhs.bind θ ∧
      ∀ σ : RwLogAnswers.Assignment, lhs.bind σ = rhs.bind σ → ∀ x, (θ x).bind σ = σ x := by
  let source := alloc.vec.Vec.deref arena.nodes
  have equations : ∀ pair ∈ pending.val, Runtime.Term.WellEquation (NativeMatcher.nodes source) names
      (NativeMatcher.bindings registers).val.length (NativeMatcher.equation pair) := by
    intro pair member
    rw [original, List.mem_singleton] at member
    subst pair
    exact ⟨⟨lhs, leftAt⟩, ⟨rhs, rightAt⟩⟩
  have initialReady := new_matcher_ready source names registers pending 0#usize unused equations
    (by simp) (by simp)
  have initialLogic := initial_equation_meaning source names registers pending left right lhs rhs original unused leftAt rightAt
  rw [initialized, WP.spec_ok] at initialReady initialLogic
  obtain ⟨canonical, well, _⟩ := initialReady
  obtain ⟨rb, dispatched, valid, θ, model, sound, principal⟩ :=
    answer_trace_principal arena terms names injective initial before after remaining ⟨canonical, well⟩ trace room returned
  refine ⟨rb, dispatched, valid, θ, model, ?_, ?_⟩
  · exact (initialLogic θ).mp sound
  · intro σ satisfies
    exact principal σ ((initialLogic σ).mpr satisfies)

end RwLogVerified.NativeMemo
