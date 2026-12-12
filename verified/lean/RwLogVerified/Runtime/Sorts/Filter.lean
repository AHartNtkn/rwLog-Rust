import RwLogAnswers.Model
import RwLogVerified.Runtime.Guard
import Mathlib.Order.Prod.Lex.Basic

/-! The live row scan preserves the denotation of its retained prefix. It
leaves unread handles untouched, including the handle of a paused guard job. -/

open Aeneas Aeneas.Std Result RwLog rwlog_sorts

namespace RwLogVerified.Runtime.Sorts.Filter

open Runtime.Guard (Exact)
open alloc.vec (Vec)

def Holds (source : Sorts) (termAt : Usize → Pat) (subst : Nat → GTerm) (ids : List Usize) : Prop :=
  ∀ id ∈ ids, source.Holds ((termAt id).bind subst)

theorem holds_append (source : Sorts) (termAt : Usize → Pat) (subst : Nat → GTerm)
    (left right : List Usize) :
    Holds source termAt subst (left ++ right) ↔
      Holds source termAt subst left ∧ Holds source termAt subst right := by
  simp only [Holds, List.mem_append]
  exact ⟨fun accept => ⟨fun id mem => accept id (.inl mem), fun id mem => accept id (.inr mem)⟩,
    fun ⟨lhs, rhs⟩ id mem => mem.elim (lhs id) (rhs id)⟩

structure Probe {P Error : Type} (native : filter.GuardPoll P Error) (source : Sorts)
    (termAt : Usize → Pat) where
  idle : P → Prop
  reading : P → Usize → Prop
  poll : ∀ p id, (idle p ∨ reading p id) → native.poll p id ⦃ (result, next) =>
    match result with
    | .Err _ => True
    | .Ok .Pending => reading next id
    | .Ok .Residual => idle next
    | .Ok (.Holds truth) => idle next ∧ Exact source (termAt id) truth ⦄

def ProbeAt {P Error : Type} {native : filter.GuardPoll P Error} {source : Sorts}
    {termAt : Usize → Pat} (probe : Probe native source termAt)
    (p : P) (cursor : filter.Cursor) (guards : List Usize) : Prop :=
  probe.idle p ∨ ∃ id, guards[cursor.next.val]? = some id ∧ probe.reading p id

structure ScanAt (source : Sorts) (termAt : Usize → Pat) (original : List Usize)
    (cursor : filter.Cursor) (guards : List Usize) : Prop where
  kept_le : cursor.kept.val ≤ cursor.next.val
  read_le : cursor.next.val ≤ guards.length
  length_eq : guards.length = original.length
  unread : guards.drop cursor.next.val = original.drop cursor.next.val
  prefix_exact : ∀ subst, Holds source termAt subst (guards.take cursor.kept.val) ↔
    Holds source termAt subst (original.take cursor.next.val)
  retained_order : (guards.take cursor.kept.val).Sublist (original.take cursor.next.val)

theorem begin_exact (source : Sorts) (termAt : Usize → Pat) (original : List Usize) :
    ScanAt source termAt original ⟨0#usize, 0#usize⟩ original := by
  exact ⟨by simp, by simp, rfl, rfl, fun _ => Iff.rfl, by simp⟩

private theorem original_lookup {source : Sorts} {termAt : Usize → Pat}
    {original guards : List Usize} {cursor : filter.Cursor}
    (scan : ScanAt source termAt original cursor guards) {id : Usize}
    (found : guards[cursor.next.val]? = some id) : original[cursor.next.val]? = some id := by
  have heads := congrArg List.head? scan.unread
  rw [List.head?_drop, List.head?_drop, found] at heads
  exact heads.symm

private theorem processed_one {ids : List Usize} {read : Nat} {id : Usize}
    (found : ids[read]? = some id) : ids.take (read + 1) = ids.take read ++ [id] := by
  obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.take_succ_eq_append_getElem inside, same]

private theorem kept_one (guards : List Usize) (kept : Nat) (id : Usize)
    (inside : kept < guards.length) :
    (guards.set kept id).take (kept + 1) = guards.take kept ++ [id] := by
  rw [List.take_succ_eq_append_getElem (by simpa using inside),
    List.take_set_of_le (Nat.le_refl _), List.getElem_set_self]

private theorem advanced {source : Sorts} {termAt : Usize → Pat}
    {original guards : List Usize} {cursor : filter.Cursor}
    (scan : ScanAt source termAt original cursor guards) {id : Usize}
    (found : guards[cursor.next.val]? = some id) (next : Usize)
    (incr : next.val = cursor.next.val + 1)
    (decision : Option Usize)
    (proved : decision = none → Exact source (termAt id) true)
    (keptIncr : ∀ kept, decision = some kept → kept.val = cursor.kept.val + 1) :
    ScanAt source termAt original
      ⟨next, decision.getD cursor.kept⟩
      (match decision with | none => guards | some _ => guards.set cursor.kept.val id) := by
  have inside := (List.getElem?_eq_some_iff.mp found).1
  have read := processed_one (original_lookup scan found)
  have tail := congrArg List.tail scan.unread
  rw [← List.drop_add_one_eq_tail_drop, ← List.drop_add_one_eq_tail_drop] at tail
  cases decision with
  | none =>
    refine ⟨by simp [incr]; exact Nat.le_trans scan.kept_le (Nat.le_succ _),
      by simpa [incr] using inside, scan.length_eq, by simpa [incr] using tail, ?_, ?_⟩
    · intro subst
      change Holds source termAt subst (guards.take cursor.kept.val) ↔ Holds source termAt subst (original.take next.val)
      rw [incr, read, holds_append, scan.prefix_exact]
      have truth := (proved rfl subst).mpr rfl
      simp [Holds, truth]
    · change (guards.take cursor.kept.val).Sublist (original.take next.val)
      rw [incr, read]
      exact scan.retained_order.trans (List.sublist_append_left _ _)
  | some kept =>
    have count := keptIncr kept rfl
    have room : cursor.kept.val < guards.length := Nat.lt_of_le_of_lt scan.kept_le inside
    refine ⟨by simp [count, incr]; exact scan.kept_le, by simpa [incr] using inside,
      by simpa using scan.length_eq, ?_, ?_, ?_⟩
    · rw [incr, List.drop_set_of_lt (Nat.lt_succ_of_le scan.kept_le)]
      exact tail
    · intro subst
      change Holds source termAt subst ((guards.set cursor.kept.val id).take kept.val) ↔
        Holds source termAt subst (original.take next.val)
      rw [incr, count, read, kept_one guards cursor.kept.val id room, holds_append, holds_append, scan.prefix_exact]
    · change ((guards.set cursor.kept.val id).take kept.val).Sublist (original.take next.val)
      rw [incr, count, read, kept_one guards cursor.kept.val id room]
      exact scan.retained_order.append (List.Sublist.refl [id])

def ResultAt {P Error : Type} {native : filter.GuardPoll P Error} {source : Sorts}
    {termAt : Usize → Pat} (probe : Probe native source termAt) (original : List Usize)
    (before : filter.Cursor) (poller : P)
    (out : core.result.Result filter.FilterStep Error × filter.Cursor × Slice Usize × P) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok .Pending =>
    ScanAt source termAt original out.2.1 out.2.2.1.val ∧
      ProbeAt probe out.2.2.2 out.2.1 out.2.2.1.val ∧
      (out.2.1.next.val = before.next.val + 1 ∨
        out.2.1 = before ∧ ∃ id, original[before.next.val]? = some id ∧
          native.poll poller id = .ok (.Ok .Pending, out.2.2.2))
  | .Ok (.Done kept) => (out.2.2.1.val.take kept.val).Sublist original ∧
    ∀ subst, Holds source termAt subst (out.2.2.1.val.take kept.val) ↔ Holds source termAt subst original
  | .Ok .Refuted => ∀ subst, ¬ Holds source termAt subst original

/-- The actual in-place scan keeps exactly the original conjunction's meaning
when it returns a trimmed prefix, or refutes every valuation of that conjunction. -/
theorem step_exact {P Error : Type} (native : filter.GuardPoll P Error) (source : Sorts)
    (termAt : Usize → Pat) (probe : Probe native source termAt) (original : List Usize)
    (cursor : filter.Cursor) (guards : Slice Usize) (p : P)
    (scan : ScanAt source termAt original cursor guards.val)
    (active : ProbeAt probe p cursor guards.val) :
    filter.step native cursor guards p ⦃ out => ResultAt probe original cursor p out ⦄ := by
  unfold filter.step
  dsimp only
  split
  · rename_i finished
    rw [WP.spec_ok]
    have full : cursor.next.val = original.length := by rw [← scan.length_eq, finished]; rfl
    refine ⟨?_, fun subst => ?_⟩
    · simpa only [full, List.take_length] using scan.retained_order
    · simpa only [full, List.take_length] using scan.prefix_exact subst
  · rename_i more
    have inside : cursor.next.val < guards.val.length := by
      apply Nat.lt_of_le_of_ne scan.read_le
      exact fun eq => more (UScalar.val_eq_imp _ _ eq)
    have bound := guards.property
    have write : cursor.kept.val < guards.val.length := Nat.lt_of_le_of_lt scan.kept_le inside
    step with Slice.index_usize_spec guards cursor.next inside as ⟨id, read⟩
    have found : guards.val[cursor.next.val]? = some id :=
      List.getElem?_eq_some_iff.mpr ⟨inside, read.symm⟩
    have atId : probe.idle p ∨ probe.reading p id := by
      rcases active with idle | ⟨current, previous, job⟩
      · exact .inl idle
      · rw [found] at previous
        obtain rfl := Option.some.inj previous
        exact .inr job
    have polled := probe.poll p id atId
    have returned : native.poll p id ⦃ out => native.poll p id = .ok out ⦄ := by
      cases run : native.poll p id using Result.cases with
      | ret out => exact (WP.spec_ok _).mpr rfl
      | vis effect next => exact ((WP.spec_vis _ _).mp (run ▸ polled)).elim
      | div => exact (WP.spec_div.mp (run ▸ polled)).elim
    step with WP.spec_and polled returned as ⟨result, nextPoll, observed, receipt⟩
    cases result with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, ResultAt]
    | Ok observation =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      cases observation with
      | Pending =>
        rw [WP.spec_ok]
        exact ⟨scan, .inr ⟨id, found, observed⟩,
          .inr ⟨rfl, id, original_lookup scan found, receipt⟩⟩
      | Residual =>
        step with Slice.update_spec guards cursor.kept id write as ⟨still, changed⟩
        step with Usize.add_spec (x := cursor.kept) (y := 1#usize) (by scalar_tac)
          as ⟨kept, grew⟩
        step with Usize.add_spec (x := cursor.next) (y := 1#usize) (by scalar_tac)
          as ⟨next, moved⟩
        refine ⟨?_, .inl observed, .inl moved⟩
        rw [changed, Slice.set_val_eq]
        exact advanced scan found next (by scalar_tac) (some kept) (by simp) (by
          intro count same
          rw [← Option.some.inj same]
          exact grew)
      | Holds truth =>
        cases truth with
        | false =>
          simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
          intro subst prior
          have refuted : Exact source (termAt id) false := observed.2
          have inOriginal := List.mem_of_getElem? (original_lookup scan found)
          exact Bool.noConfusion ((refuted subst).mp (prior id inOriginal))
        | true =>
          simp only [ite_true]
          step with Usize.add_spec (x := cursor.next) (y := 1#usize) (by scalar_tac)
            as ⟨next, moved⟩
          exact ⟨advanced scan found next (by scalar_tac) none (fun _ => observed.2) (by simp),
            .inl observed.1, .inl moved⟩

/-- An unfinished scan either moves to the next constraint or advances the
native guard job for the same constraint. -/
theorem pending_work_decreases {P Error Rank : Type} [LT Rank]
    {native : filter.GuardPoll P Error} {source : Sorts} {termAt : Usize → Pat}
    {probe : Probe native source termAt} {original : List Usize}
    {before after : filter.Cursor} {poller next : P} {guards : Slice Usize}
    (rank : P → Rank)
    (guardWork : ∀ id, native.poll poller id = .ok (.Ok .Pending, next) → rank next < rank poller)
    (stepped : ResultAt probe original before poller (.Ok .Pending, after, guards, next)) :
    toLex (original.length - after.next.val, rank next) <
      (toLex (original.length - before.next.val, rank poller) : Nat ×ₗ Rank) := by
  rcases stepped.2.2 with moved | ⟨rfl, id, _, polled⟩
  · have afterBound : after.next.val ≤ original.length :=
      stepped.1.length_eq ▸ stepped.1.read_le
    change after.next.val = before.next.val + 1 at moved
    apply Prod.Lex.lt_iff.mpr
    left
    change original.length - after.next.val < original.length - before.next.val
    omega
  · exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl, guardWork id polled⟩)

private theorem holds_mapped (source : Sorts) (termAt : Usize → Pat) (subst : Nat → GTerm)
    (ids : List Usize) : Holds source termAt subst ids ↔
    ∀ constraint ∈ ids.map termAt, source.Holds (constraint.bind subst) := by
  constructor
  · intro holds constraint mem
    obtain ⟨id, present, rfl⟩ := List.mem_map.mp mem
    exact holds id present
  · intro holds id present
    exact holds (termAt id) (List.mem_map.mpr ⟨id, present, rfl⟩)

/-- Ground checks preserve both span endpoints and their shared substitutions.
The trimmed constraint buffer is ready for hidden-variable projection. -/
theorem step_span_spec {P Error : Type} (native : filter.GuardPoll P Error) (source : Sorts)
    (termAt : Usize → Pat) (probe : Probe native source termAt) (original : List Usize)
    (cursor : filter.Cursor) (guards : Slice Usize) (p : P)
    (scan : ScanAt source termAt original cursor guards.val)
    (active : ProbeAt probe p cursor guards.val)
    (span : Span) (decoded : span.c = original.map termAt) :
    filter.step native cursor guards p ⦃ out =>
      match out.1 with
      | .Ok (.Done kept) =>
        ({ span with c := (out.2.2.1.val.take kept.val).map termAt } : Span).denAt source.interp =
          span.denAt source.interp
      | .Ok .Refuted => span.denAt source.interp = ∅
      | _ => ResultAt probe original cursor p out ⦄ := by
  refine WP.spec_mono (step_exact native source termAt probe original cursor guards p scan active) ?_
  rintro ⟨outcome, next, remaining, state⟩ checked
  cases outcome with
  | Err => exact checked
  | Ok result =>
    cases result with
    | Pending => exact checked
    | Done kept =>
      have equiv : ∀ subst, Holds source termAt subst (remaining.val.take kept.val) ↔
        Holds source termAt subst original := checked.2
      ext pair
      constructor
      · rintro ⟨subst, left, right, satisfies⟩
        refine ⟨subst, left, right, ?_⟩
        rw [decoded]
        exact (holds_mapped source termAt subst original).mp
          ((equiv subst).mp ((holds_mapped source termAt subst _).mpr satisfies))
      · rintro ⟨subst, left, right, satisfies⟩
        refine ⟨subst, left, right, (holds_mapped source termAt subst _).mp ((equiv subst).mpr ?_)⟩
        apply (holds_mapped source termAt subst original).mpr
        rw [← decoded]
        exact fun constraint present => satisfies constraint present
    | Refuted =>
      have empty : ∀ subst, ¬ Holds source termAt subst original := checked
      ext pair
      constructor
      · rintro ⟨subst, _, _, satisfies⟩
        apply (empty subst ((holds_mapped source termAt subst original).mpr ?_)).elim
        rw [← decoded]
        exact fun constraint present => satisfies constraint present
      · exact False.elim

/-- The executable filter preserves the full symbolic row, including all
public columns and shared local witnesses. -/
theorem step_row_spec {P Error : Type} (native : filter.GuardPoll P Error) (source : Sorts)
    (termAt : Usize → Pat) (probe : Probe native source termAt) (original : List Usize)
    (cursor : filter.Cursor) (guards : Slice Usize) (p : P)
    (scan : ScanAt source termAt original cursor guards.val)
    (active : ProbeAt probe p cursor guards.val)
    (columns : List RwLogAnswers.Column) :
    filter.step native cursor guards p ⦃ out =>
      match out.1 with
      | .Ok (.Done kept) => (out.2.2.1.val.take kept.val).Sublist original ∧ ∀ external,
        (⟨columns, (out.2.2.1.val.take kept.val).map termAt⟩ : RwLogAnswers.Row).Valid source external ↔
          (⟨columns, original.map termAt⟩ : RwLogAnswers.Row).Valid source external
      | .Ok .Refuted => ∀ external, ¬ (⟨columns, original.map termAt⟩ : RwLogAnswers.Row).Valid source external
      | _ => ResultAt probe original cursor p out ⦄ := by
  refine WP.spec_mono (step_exact native source termAt probe original cursor guards p scan active) ?_
  rintro ⟨outcome, next, remaining, state⟩ checked
  cases outcome with
  | Err => exact checked
  | Ok result =>
    cases result with
    | Pending => exact checked
    | Done kept =>
      refine ⟨checked.1, fun external => ?_⟩
      have meaning (witness : RwLogAnswers.Assignment) :
          RwLogAnswers.ConstraintsAt source ((remaining.val.take kept.val).map termAt) witness ↔
          RwLogAnswers.ConstraintsAt source (original.map termAt) witness :=
        (holds_mapped source termAt witness _).symm.trans
          ((checked.2 witness).trans (holds_mapped source termAt witness original))
      constructor
      · rintro ⟨witness, values, valid⟩
        exact ⟨witness, values, (meaning witness).mp valid⟩
      · rintro ⟨witness, values, valid⟩
        exact ⟨witness, values, (meaning witness).mpr valid⟩
    | Refuted =>
      rintro external ⟨witness, _, valid⟩
      exact checked witness ((holds_mapped source termAt witness original).mpr valid)

def CompactedAt (source : Sorts) (termAt : Usize → Pat) (columns : List RwLogAnswers.Column)
    (before after : List Usize) : Prop :=
  after.Sublist before ∧ ∀ external, (⟨columns, after.map termAt⟩ : RwLogAnswers.Row).Valid source external ↔
    (⟨columns, before.map termAt⟩ : RwLogAnswers.Row).Valid source external

def CheckedRowAt {P Error : Type} {native : filter.GuardPoll P Error} {source : Sorts}
    {termAt : Usize → Pat} (probe : Probe native source termAt) (original : List Usize)
    (cursor : filter.Cursor) (poller : P) (columns : List RwLogAnswers.Column) (width visible : Usize)
    (out : core.result.Result filter.CheckedRow Error × filter.Cursor × Vec Usize × P) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok .Pending =>
    ResultAt probe original cursor poller (.Ok .Pending, out.2.1, out.2.2.1.slice, out.2.2.2)
  | .Ok .Refuted => ∀ external, ¬ (⟨columns, original.map termAt⟩ : RwLogAnswers.Row).Valid source external
  | .Ok .Retain => width = visible ∧ CompactedAt source termAt columns original out.2.2.1.val
  | .Ok .Visible => width ≠ visible ∧ out.2.2.1.val = [] ∧ CompactedAt source termAt columns original out.2.2.1.val
  | .Ok .Project => width ≠ visible ∧ out.2.2.1.val ≠ [] ∧ CompactedAt source termAt columns original out.2.2.1.val

/-- The reducer uses the native filter's actual compacted vector. It checks
the visible width and whether any retained guards still need projection. -/
theorem check_row_spec {P Error Buffer : Type} (buffer : filter.GuardBuffer Buffer)
    (trim : ∀ (guards : Vec Usize) kept, buffer.truncate guards kept ⦃ after =>
      after.val = guards.val.take kept.val ⦄)
    (native : filter.GuardPoll P Error) (source : Sorts)
    (termAt : Usize → Pat) (probe : Probe native source termAt) (original : List Usize)
    (cursor : filter.Cursor) (guards : Vec Usize) (poller : P) (columns : List RwLogAnswers.Column)
    (width visible : Usize)
    (scan : ScanAt source termAt original cursor guards.val)
    (active : ProbeAt probe poller cursor guards.val) :
    filter.check_row buffer native cursor guards poller width visible ⦃ out =>
      CheckedRowAt probe original cursor poller columns width visible out ⦄ := by
  unfold filter.check_row
  simp only [Vec.deref_mut, lift, Std.bind_ok]
  step with step_row_spec native source termAt probe original cursor guards.slice poller scan active columns
    as ⟨result, next, remaining, p, checked⟩
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, CheckedRowAt]
  | Ok result =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases result with
    | Pending => exact (WP.spec_ok _).mpr checked
    | Refuted => exact (WP.spec_ok _).mpr checked
    | Done kept =>
      step with trim ⟨remaining⟩ kept as ⟨retained, trimmed⟩
      have equivalent : CompactedAt source termAt columns original retained.val := by
        rw [trimmed]
        exact checked
      split
      · rename_i sameWidth
        exact (WP.spec_ok _).mpr ⟨sameWidth, equivalent⟩
      · rename_i hidden
        step with Vec.is_empty.spec retained as ⟨empty, tested⟩
        cases empty
        · have nonempty : retained.val ≠ [] := by simpa [Vec.length] using tested.symm
          exact (WP.spec_ok _).mpr ⟨hidden, nonempty, equivalent⟩
        · have noGuards : retained.val = [] := List.length_eq_zero_iff.mp (by
            simpa [Vec.length] using tested.symm)
          exact (WP.spec_ok _).mpr ⟨hidden, noGuards, equivalent⟩

end RwLogVerified.Runtime.Sorts.Filter
