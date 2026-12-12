import RwlogNativeAnswers.Funs
import RwlogNativeAnswers.StorageLaw

/-! Exact key lookup and insertion for the actual native reifier maps. -/

namespace RwLogVerified.NativeReadbackMap

open Aeneas Aeneas.Std Result rwlog_native_answers

abbrev Map (K V : Type) := std.collections.hash.map.HashMap K V std.hash.random.RandomState alloc.alloc.Global
abbrev View := rwlog_native_answers.rwlog_term.view.View

deriving instance DecidableEq for rwlog_native_answers.rwlog_term.view.View

def find {K V : Type} [DecidableEq K] (entries : Map K V) (key : K) : Option V :=
  (entries.find? (fun item => decide (key = item.1))).map Prod.snd

def ExactEq {K : Type} [DecidableEq K] (eq : core.cmp.Eq K) : Prop :=
  ∀ a b, eq.partialEqInst.eq a b = .ok (decide (a = b))

theorem usize_eq : ExactEq core.cmp.EqUsize := by
  intro a b
  change Result.ok _ = Result.ok _
  rfl

theorem view_eq : ExactEq rwlog_native_answers.rwlog_term.view.View.Insts.CoreCmpEq := by
  rintro ⟨term, offset⟩ ⟨other, shift⟩
  by_cases same : term = other <;> by_cases atOffset : offset = shift <;>
    simp [rwlog_native_answers.rwlog_term.view.View.Insts.CoreCmpPartialEqView.eq,
      same, atOffset]

private theorem native_lookup {K V : Type} [DecidableEq K] (eq : core.cmp.Eq K) (exactEq : ExactEq eq)
    (entries : Map K V) (key : K) :
    StdStorage.lookup (core.borrow.Borrow.Blanket K) eq key entries = .ok (find entries key) := by
  unfold ExactEq at exactEq
  induction entries with
  | nil => rfl
  | cons item rest ih =>
    obtain ⟨request, value⟩ := item
    by_cases same : key = request <;>
      simp [StdStorage.lookup, core.borrow.Borrow.Blanket.borrow, exactEq, find, same, ih]

theorem lookup_exact {K V : Type} [DecidableEq K] (eq : core.cmp.Eq K) (hash : core.hash.Hash K)
    (exactEq : ExactEq eq) (entries : Map K V) (key : K) :
    std.collections.hash.map.HashMap.get eq hash
      std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher
      (core.borrow.Borrow.Blanket K) hash eq entries key = .ok (find entries key) :=
  native_lookup eq exactEq entries key

structure InsertAt {K V : Type} [DecidableEq K] (before after : Map K V) (key : K) (value : V) : Prop where
  finds : ∀ query, find after query = if query = key then some value else find before query
  appended : find before key = none → after = before ++ [(key, value)]

private theorem native_insert {K V : Type} [DecidableEq K] (eq : core.cmp.Eq K) (exactEq : ExactEq eq)
    (entries : Map K V) (key : K) (value : V) :
    StdStorage.insert eq key value entries ⦃ out => InsertAt entries out.2 key value ⦄ := by
  unfold ExactEq at exactEq
  induction entries with
  | nil =>
    apply (WP.spec_ok _).mpr
    exact ⟨fun query => by simp [find], fun _ => rfl⟩
  | cons item rest ih =>
    obtain ⟨existing, previous⟩ := item
    by_cases same : key = existing
    · subst existing
      simp only [StdStorage.insert, exactEq, decide_true, bind_ok, ite_true, WP.spec_ok]
      refine ⟨?_, ?_⟩
      · intro query
        by_cases hits : query = key <;> simp [find, hits]
      · simp [find]
    · simp only [StdStorage.insert, exactEq, same, decide_false, bind_ok]
      refine WP.spec_bind ih ?_
      rintro ⟨old, after⟩ receipt
      apply (WP.spec_ok _).mpr
      refine ⟨?_, ?_⟩
      · intro query
        by_cases hitsExisting : query = existing
        · subst query
          simp [find, Ne.symm same]
        · have result := receipt.finds query
          simp [find, hitsExisting] at result ⊢
          exact result
      · intro absent
        have absentTail : find rest key = none := by
          simpa only [find, List.find?_cons, same, decide_false, Bool.false_eq_true, ite_false] using absent
        exact congrArg ((existing, previous) :: ·) (receipt.appended absentTail)

/-- Allocation failure keeps the actual map intact. A successful write
answers the updated key exactly and retains all other lookups. -/
theorem insert_exact {K V : Type} [DecidableEq K] (eq : core.cmp.Eq K) (hash : core.hash.Hash K)
    (exactEq : ExactEq eq) (entries : Map K V) (key : K) (value : V) :
    rwlog_native_answers.insert eq hash entries key value ⦃ out =>
      match out.1 with
      | .Err reason => reason = .Capacity ∧ out.2 = entries
      | .Ok _ => entries.length < Usize.max ∧ InsertAt entries out.2 key value ⦄ := by
  obtain ⟨status, reserved⟩ := StdStorage.reserve_payload .hashMap (K × V) entries entries.length 1#usize
  unfold rwlog_native_answers.insert
  change (Aeneas.Std.bind (StdStorage.reserve .hashMap (K × V) entries entries.length 1#usize) _) ⦃ _ ⦄
  rw [reserved, bind_ok]
  cases status with
  | Err error =>
    simp [core.result.Result.map_err, insert.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorAnswerError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok allowed =>
    have room : entries.length < Usize.max := by
      by_contra overflow
      have unreachable := StdStorage.reserve_overflow .hashMap (K × V) entries entries.length 1#usize (by scalar_tac)
      rw [unreachable] at reserved
      have impossible : (core.result.Result.Err .unavailable : core.result.Result Unit alloc.collections.TryReserveError) = .Ok allowed :=
        congrArg (fun result : core.result.Result Unit alloc.collections.TryReserveError × Map K V => result.1)
          (Result.ok_injective reserved)
      cases impossible
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, std.collections.hash.map.HashMap.insert]
    change (Aeneas.Std.bind (StdStorage.insert eq key value entries) _) ⦃ _ ⦄
    refine WP.spec_bind (native_insert eq exactEq entries key value) ?_
    rintro ⟨old, after⟩ receipt
    exact (WP.spec_ok _).mpr ⟨room, receipt⟩

namespace Alpha

abbrev Names := Map Usize Usize

noncomputable abbrev native := std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.Rwlog_answersReadbackAlphaIndex

def codes (names : Names) : List Nat := names.map fun item => item.1.val

structure Valid (names : Names) : Prop where
  room : names.length ≤ Usize.max
  unique : (codes names).Nodup
  dense : ∀ (i : Nat) item, names[i]? = some item → item.2.val = i

theorem empty : Valid ([] : Names) := by
  refine ⟨by simp, by simp [codes], ?_⟩
  intro i item read
  simp at read

private theorem read (names : Names) (source : Usize) : native.«name» names source = .ok (find names source) := by
  change std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.Rwlog_answersReadbackAlphaIndex.name names source = _
  unfold std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.Rwlog_answersReadbackAlphaIndex.name
  rw [lookup_exact core.cmp.EqUsize Usize.Insts.CoreHashHash usize_eq]
  exact bind_ok _ _

private theorem count (names : Names) (valid : Valid names) :
    ∃ width, native.allocated names = .ok width ∧ width.val = names.length := by
  change ∃ width, std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.Rwlog_answersReadbackAlphaIndex.allocated names = .ok width ∧ width.val = names.length
  unfold std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.Rwlog_answersReadbackAlphaIndex.allocated
  unfold std.collections.hash.map.HashMap.len
  split
  · exact ⟨_, rfl, Usize.ofNatCore_val_eq _⟩
  · rename_i impossible
    exact (impossible valid.room).elim

private theorem no_old_code (names : Names) (source : Usize)
    (fresh : find names source = none) : source.val ∉ codes names := by
  intro member
  obtain ⟨item, stored, same⟩ := List.mem_map.mp member
  have empty : names.find? (fun entry => decide (source = entry.1)) = none := by
    cases found : names.find? (fun entry => decide (source = entry.1)) with
    | none => rfl
    | some checked => simp [find, found] at fresh
  have differs := (List.find?_eq_none.mp empty) item stored
  exact differs (by simp [UScalar.eq_of_val_eq same.symm])

private theorem old_code (names : Names) (source denseSlot : Usize) (valid : Valid names)
    (known : find names source = some denseSlot) : (codes names)[denseSlot.val]? = some source.val := by
  unfold find at known
  cases found : names.find? (fun item => decide (source = item.1)) with
  | none => simp [found] at known
  | some item =>
    have output : item.2 = denseSlot := by simpa [found] using known
    obtain ⟨same, i, inside, atIndex, _⟩ := List.find?_eq_some_iff_getElem.mp found
    have exactSource : source = item.1 := of_decide_eq_true same
    have itemAt : names[i]? = some item := List.getElem?_eq_some_iff.mpr ⟨inside, atIndex⟩
    have position := valid.dense i item itemAt
    rw [← output, position]
    simp [codes, List.getElem?_map, itemAt, exactSource]

private theorem append_valid (names : Names) (source denseSlot : Usize) (valid : Valid names)
    (fits : names.length < Usize.max) (separate : source.val ∉ codes names)
    (next : denseSlot.val = names.length) : Valid (names ++ [(source, denseSlot)]) := by
  refine ⟨by simp; omega, ?_, ?_⟩
  · have appended : codes (names ++ [(source, denseSlot)]) = codes names ++ [source.val] := by simp [codes]
    rw [appended, List.nodup_append]
    refine ⟨valid.unique, by simp, ?_⟩
    intro a included b singleton equal
    have same : b = source.val := List.mem_singleton.mp singleton
    exact separate ((equal.trans same) ▸ included)
  · intro i item written
    by_cases earlier : i < names.length
    · rw [List.getElem?_append_left earlier] at written
      exact valid.dense i item written
    · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at written
      cases diff : i - names.length with
      | zero =>
        have same : item = (source, denseSlot) := by simpa [diff, eq_comm] using written
        subst item
        change denseSlot.val = i
        omega
      | succ over => simp [diff] at written

structure AllocationAt (before after : Names) (source denseSlot : Usize) : Prop where
  valid : Valid after
  extension : ∃ added : List Nat, codes after = codes before ++ added
  assigned : (codes after)[denseSlot.val]? = some source.val

/-- The native alpha allocator uses one dense code per source slot and
extends the actual dictionary only at its end. -/
theorem local_slot_exact (names : Names) (source : Usize) (valid : Valid names) :
    readback.local_slot native names source ⦃ out =>
      match out.1 with
      | .Ok denseSlot => AllocationAt names out.2 source denseSlot
      | .Err reason => reason = .Capacity ∧ out.2 = names ⦄ := by
  obtain ⟨width, measured, widthAt⟩ := count names valid
  unfold readback.local_slot
  rw [read names source, bind_ok, measured, bind_ok]
  cases entry : find names source with
  | some denseSlot =>
    have assigned := old_code names source denseSlot valid entry
    have small : denseSlot < width := by
      have fits := (List.getElem?_eq_some_iff.mp assigned).1
      simp [codes] at fits
      scalar_tac
    simp [readback.alpha, small]
    exact ⟨valid, ⟨[], by simp⟩, assigned⟩
  | none =>
    simp only [readback.alpha, bind_ok]
    change (Aeneas.Std.bind (rwlog_native_answers.insert core.cmp.EqUsize Usize.Insts.CoreHashHash names source width) _) ⦃ _ ⦄
    refine WP.spec_bind (insert_exact core.cmp.EqUsize Usize.Insts.CoreHashHash usize_eq names source width) ?_
    rintro ⟨result, after⟩ receipt
    cases result with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact receipt
    | Ok _ =>
      obtain ⟨room, written⟩ := receipt
      have appended : after = names ++ [(source, width)] := written.appended entry
      subst after
      simp [core.result.Result.Insts.CoreOpsTry.branch]
      refine ⟨append_valid names source width valid room (no_old_code names source entry) widthAt,
        ⟨[source.val], by simp [codes]⟩, ?_⟩
      simp [codes, widthAt]

end Alpha

end RwLogVerified.NativeReadbackMap
