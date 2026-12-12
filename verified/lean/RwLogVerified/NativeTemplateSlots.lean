import RwLogVerified.NativeReadbackMap
import RwLogVerified.Runtime.Term.Locals

/-! Concrete source-variable collection preserves the meaning of the live
hash-set and ordered heap through the extracted Rust operations. -/

namespace RwLogVerified.NativeTemplateSlots

open Aeneas Aeneas.Std Result rwlog_native_answers
open NativeReadbackMap (ExactEq usize_eq)

noncomputable abbrev native := TemplateSlots.Insts.Rwlog_termLocalsLocalCollector

noncomputable def collector : rwlog_term.locals.LocalCollector TemplateSlots where
  visit := native.visit
  «variable» := native.«variable»
  pop := native.pop
  reserve_children := native.reserve_children

def visited (state : TemplateSlots) : Set Usize := fun id => id ∈ state.seen

def slots (state : TemplateSlots) : Set (Usize × Usize) := fun id => id ∈ state.ordered

private theorem insert_set {T : Type} [DecidableEq T] (eq : core.cmp.Eq T) (same : ExactEq eq) (key : T) (items : List T) :
    StdStorage.insertUnique eq key items ⦃ out =>
      (out.1 = true ↔ key ∉ items) ∧ ∀ other, other ∈ out.2 ↔ other = key ∨ other ∈ items ⦄ := by
  unfold ExactEq at same
  induction items with
  | nil => simp [StdStorage.insertUnique]
  | cons item tail ih =>
    by_cases hits : key = item
    · subst item
      simp [StdStorage.insertUnique, same]
    · simp [StdStorage.insertUnique, same, hits]
      refine WP.spec_bind ih ?_
      rintro ⟨fresh, kept⟩ ⟨occurred, writes⟩
      change Result.ok (fresh, item :: kept) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨by simpa [List.mem_cons, hits] using occurred, fun query => by
        simp only [List.mem_cons, writes]
        tauto⟩

private theorem mark_exact (items : List Usize) (id : Usize) :
    mark core.cmp.EqUsize Usize.Insts.CoreHashHash items id ⦃ out =>
      match out.1 with
      | .Err _ => True
      | .Ok fresh => (fresh = true ↔ id ∉ items) ∧ ∀ key, key ∈ out.2 ↔ key = id ∨ key ∈ items ⦄ := by
  obtain ⟨status, reserve⟩ := StdStorage.reserve_payload .hashSet Usize items items.length 1#usize
  unfold mark
  change (Aeneas.Std.bind (StdStorage.reserve .hashSet Usize items items.length 1#usize) _) ⦃ _ ⦄
  rw [reserve, bind_ok]
  cases status with
  | Err _ => simp [core.result.Result.map_err, mark.closure.Insts.CoreOpsFunctionFnOnceTupleTryReserveErrorAnswerError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  | Ok _ =>
    simp [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, std.collections.hash.set.HashSet.insert]
    exact WP.spec_bind (insert_set _ usize_eq id items) (fun ⟨fresh, after⟩ profile => (WP.spec_ok _).mpr profile)

private theorem visit_spec (state : TemplateSlots) (id : Usize) :
    native.visit state id ⦃ (result, after) => ∀ fresh, result = some fresh →
      (fresh = true ↔ id ∉ visited state) ∧ visited after = insert id (visited state) ∧ slots after = slots state ⦄ := by
  change TemplateSlots.Insts.Rwlog_termLocalsLocalCollector.visit state id ⦃ _ ⦄
  unfold TemplateSlots.Insts.Rwlog_termLocalsLocalCollector.visit
  refine WP.spec_bind (mark_exact state.seen id) ?_
  rintro ⟨result, stored⟩ proof
  cases result with
  | Err _ => simp [core.result.Result.ok]
  | Ok first =>
    change (Aeneas.Std.bind (Result.ok (some first)) _) ⦃ _ ⦄
    rw [bind_ok, WP.spec_ok]
    intro fresh chosen
    have selected : first = fresh := Option.some.inj chosen
    subst fresh
    refine ⟨proof.1, ?_, rfl⟩
    ext slot
    exact proof.2 slot

private theorem heap_insert {T : Type} (ord : core.cmp.Ord T)
    (total : ∀ a b, ord.cmp a b ⦃ _ => True ⦄) (item : T) (items : List T) :
    StdStorage.insertDescending ord item items ⦃ out => ∀ x, x ∈ out ↔ x = item ∨ x ∈ items ⦄ := by
  induction items with
  | nil => simp [StdStorage.insertDescending]
  | cons head tail ih =>
    unfold StdStorage.insertDescending
    refine WP.spec_bind (total item head) ?_
    intro result _
    cases result with
    | gt => simp
    | eq | lt =>
      refine WP.spec_bind ih ?_
      intro after profile
      simp only [WP.spec_ok, List.mem_cons, profile]
      intro x
      tauto

private noncomputable abbrev heapOrd : core.cmp.Ord (Usize × Usize) :=
  core.cmp.Reverse.Insts.CoreCmpOrd (rwlog_native_answers.Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize)

private theorem cmp_total (a b : Usize × Usize) : heapOrd.cmp a b ⦃ _ => True ⦄ := by
  change core.cmp.Reverse.Insts.CoreCmpOrd.cmp
    (rwlog_native_answers.Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) a b ⦃ _ ⦄
  simp [core.cmp.Reverse.Insts.CoreCmpOrd.cmp, Pair.Insts.CoreCmpOrd.cmp, liftFun2, core.cmp.impls.OrdUsize.cmp]
  split <;> simp

private theorem record_spec (state : TemplateSlots) (slot id : Usize) :
    native.«variable» state slot id ⦃ (result, updated) =>
      result = true → visited updated = visited state ∧ slots updated = insert (slot, id) (slots state) ⦄ := by
  change TemplateSlots.Insts.Rwlog_termLocalsLocalCollector.variable state slot id ⦃ _ ⦄
  unfold TemplateSlots.Insts.Rwlog_termLocalsLocalCollector.variable
  obtain ⟨status, reserved⟩ := StdStorage.reserve_payload .binaryHeap (Usize × Usize) state.ordered state.ordered.length 1#usize
  change (Aeneas.Std.bind (StdStorage.reserve .binaryHeap (Usize × Usize) state.ordered state.ordered.length 1#usize) _) ⦃ _ ⦄
  rw [reserved, bind_ok]
  cases status with
  | Err _ => simp [core.result.Result.is_err]
  | Ok _ =>
    simp [core.result.Result.is_err, alloc.collections.binary_heap.BinaryHeap.push]
    refine WP.spec_bind (heap_insert heapOrd cmp_total (slot, id) state.ordered) ?_
    intro updated exactHeap
    apply (WP.spec_ok _).mpr
    intro _
    refine ⟨rfl, ?_⟩
    ext key
    exact exactHeap key

private theorem pop_spec (frontier : alloc.vec.Vec Usize) :
    native.pop frontier ⦃ (result, next) => Runtime.Term.Taken frontier.val result next.val ⦄ := by
  change alloc.vec.Vec.pop alloc.alloc.Global frontier ⦃ _ ⦄
  rw [StdStorage.vec_pop_value, WP.spec_ok]
  simp only [StdStorage.vectorPop]
  cases read : frontier.val.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp read
    exact ⟨empty, by simp [empty]⟩
  | some id =>
    change frontier.val = (alloc.vec.Vec.from frontier.val.dropLast (by have fits := frontier.property; simp only [List.length_dropLast]; omega)).val ++ [id]
    rw [alloc.vec.Vec.from_val]
    exact (List.dropLast_append_getLast? (l := frontier.val) id (by simp [read])).symm

private theorem reserve_children (before : alloc.vec.Vec Usize) :
    native.reserve_children before ⦃ (result, after) =>
      after.val = before.val ∧ (result = true → before.val.length + 2 ≤ Usize.max) ⦄ := by
  change TemplateSlots.Insts.Rwlog_termLocalsLocalCollector.reserve_children before ⦃ _ ⦄
  obtain ⟨status, kept⟩ := StdStorage.reserve_payload .vector Usize before before.val.length 2#usize
  unfold TemplateSlots.Insts.Rwlog_termLocalsLocalCollector.reserve_children
  change (Aeneas.Std.bind (StdStorage.reserve .vector Usize before before.val.length 2#usize) _) ⦃ _ ⦄
  rw [kept, bind_ok]
  cases status with
  | Err _ => simp [core.result.Result.is_ok]
  | Ok yes =>
    have fits : before.val.length + 2 ≤ Usize.max := by
      by_contra tooLarge
      have impossible := StdStorage.reserve_overflow .vector Usize before before.val.length 2#usize (by scalar_tac)
      rw [impossible] at kept
      have clash : (core.result.Result.Err .unavailable : core.result.Result Unit alloc.collections.TryReserveError) = .Ok yes :=
        congrArg (fun pair : core.result.Result Unit alloc.collections.TryReserveError × alloc.vec.Vec Usize => pair.1)
          (Result.ok_injective kept)
      cases clash
    simp [core.result.Result.is_ok, fits]

theorem collector_laws : Runtime.Term.Locals.StoreAt collector visited slots where
  pop := pop_spec
  visit := visit_spec
  record := record_spec
  reserve := reserve_children

end RwLogVerified.NativeTemplateSlots
