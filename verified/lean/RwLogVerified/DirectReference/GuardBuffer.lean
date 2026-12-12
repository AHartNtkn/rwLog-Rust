import RwLogVerified.DirectReference.GuardCredit
import RwLogVerified.DirectReference.ReadFamily

/-! The reader's emitted guard suffix covers exactly its consumed input
guards, including one handle currently undergoing the native scan. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node)

theorem ValuesAt.snoc {spell : Nat → Sym} {nodes : Slice Node} {names : List Usize}
    {ids : List Usize} {logical : List Pat} {id : Usize} {p : Pat}
    (prior : ValuesAt spell nodes names ids logical) (added : OutputAt spell nodes names id p) :
    ValuesAt spell nodes names (ids ++ [id]) (logical ++ [p]) := by
  induction prior with
  | nil => exact .cons added .nil
  | cons old _ ih => exact .cons old ih

theorem ValuesAt.member {spell : Nat → Sym} {nodes : Slice Node} {names : List Usize}
    {ids : List Usize} {logical : List Pat} {id : Usize}
    (prior : ValuesAt spell nodes names ids logical) (seen : id ∈ ids) :
    ∃ p, p ∈ logical ∧ OutputAt spell nodes names id p := by
  induction prior with
  | nil => cases seen
  | cons old _ ih =>
    rcases List.mem_cons.mp seen with rfl | remaining
    · exact ⟨_, List.mem_cons_self, old⟩
    · obtain ⟨p, member, exactP⟩ := ih remaining
      exact ⟨p, List.mem_cons_of_mem _ member, exactP⟩

theorem output_unique {spell : Nat → Sym} {nodes : Slice Node} {names : List Usize}
    {id : Usize} {a b : Pat} (left : OutputAt spell nodes names id a)
    (right : OutputAt spell nodes names id b) : a = b := by
  obtain ⟨denseA, atA, rfl⟩ := left
  obtain ⟨denseB, atB, rfl⟩ := right
  rw [Runtime.Term.term_unique atA atB]

structure GuardBuffer (ctx : ReadContext) (base : List Usize) (reader : readback.Readback)
    (nodes : Slice Node) (guards : alloc.vec.Vec Usize) (stored : List Pat) : Prop where
  start : reader.row.first_guard.val = base.length
  values : ∃ ids logical, guards.val = base ++ ids ∧
    ValuesAt ctx.spell nodes reader.reifier.names.val ids logical ∧
    ∀ p, p ∈ stored ↔ p ∈ logical

theorem GuardBuffer.empty (ctx : ReadContext) (reader : readback.Readback) (nodes : Slice Node)
    (guards : alloc.vec.Vec Usize) (start : reader.row.first_guard.val = guards.val.length) :
    GuardBuffer ctx guards.val reader nodes guards [] :=
  ⟨start, [], [], by simp, .nil, fun _ => Iff.rfl⟩

theorem GuardBuffer.kept {ctx : ReadContext} {base : List Usize} {before after : readback.Readback}
    {nodes recent : Slice Node} {guards : alloc.vec.Vec Usize} {stored : List Pat}
    (buffer : GuardBuffer ctx base before nodes guards stored)
    (start : after.row.first_guard = before.row.first_guard)
    (sameNodes : Keeps nodes recent) (sameNames : NamesKept before.reifier.names.val after.reifier.names.val) :
    GuardBuffer ctx base after recent guards stored := by
  obtain ⟨first, ids, logical, split, values, coverage⟩ := buffer
  exact ⟨congrArg UScalar.val start |>.trans first, ids, logical, split, values.kept sameNodes sameNames, coverage⟩

theorem guard_scanning_start (ctx : ReadContext) (base : List Usize) (reader : readback.Readback)
    (nodes : Slice Node) (guards : alloc.vec.Vec Usize) (stored : List Pat) (term : Usize)
    (buffer : GuardBuffer ctx base reader nodes guards stored)
    (pending : reader.append_guard = some (term, reader.row.first_guard)) :
    GuardScanning reader guards term reader.row.first_guard := by
  obtain ⟨ids, _, split, _⟩ := buffer.values
  refine ⟨pending, Nat.le_refl _, ?_, ?_⟩
  · rw [buffer.start, split]
    simp
  · intro i lower upper
    exact (Nat.not_lt_of_ge lower upper).elim

/-- Closing a native scan preserves the exact guard set, whether the handle
was appended or was already present in this row's suffix. -/
theorem guard_buffer_finish {ctx : ReadContext} {base : List Usize} {reader : readback.Readback}
    {nodes : Slice Node} {guards recent : alloc.vec.Vec Usize} {stored : List Pat}
    {term : Usize} {guard : Pat}
    (buffer : GuardBuffer ctx base reader nodes guards stored)
    (pending : OutputAt ctx.spell nodes reader.reifier.names.val term guard)
    (kept : recent.val = guards.val ++ [term] ∨
      recent = guards ∧ ∃ i, reader.row.first_guard.val ≤ i ∧ guards.val[i]? = some term) :
    GuardBuffer ctx base { reader with append_guard := none } nodes recent (stored ++ [guard]) := by
  obtain ⟨ids, logical, split, values, coverage⟩ := buffer.values
  refine ⟨buffer.start, ?_⟩
  rcases kept with appended | ⟨rfl, i, lower, read⟩
  · refine ⟨ids ++ [term], logical ++ [guard], by rw [appended, split, List.append_assoc],
      values.snoc pending, ?_⟩
    intro p
    simp only [List.mem_append, List.mem_singleton, coverage]
  · have boundary := buffer.start
    rw [boundary] at lower
    have found : term ∈ ids := by
      rw [split, List.getElem?_append_right lower] at read
      exact List.mem_of_getElem? read
    obtain ⟨duplicate, member, decoded⟩ := values.member found
    have present : guard ∈ logical := output_unique decoded pending ▸ member
    refine ⟨ids, logical, split, values, ?_⟩
    intro p
    simp only [List.mem_append, List.mem_singleton, coverage]
    constructor
    · rintro (seen | rfl)
      · exact seen
      · exact present
    · exact Or.inl

/-- A settled reader really exposes a row with the decoded endpoints and
the consumed guard family. The native Ready event fixes its guard interval. -/
theorem ready_guard_scope (ctx : ReadContext) (original : Span) (base : List Usize)
    (reader : readback.Readback) (input : machine.Input) (nodes : alloc.vec.Vec Node)
    (guards : alloc.vec.Vec Usize)
    (done : reader.root = .Done) (idle : reader.append_guard = none)
    (distinct : reader.reifier.names.val.Nodup)
    (left : OutputAt ctx.spell nodes.deref reader.reifier.names.val reader.row.left original.l)
    (right : OutputAt ctx.spell nodes.deref reader.reifier.names.val reader.row.right original.r)
    (buffer : GuardBuffer ctx base reader nodes.deref guards original.c) :
    reader.step input nodes guards ⦃ event _ recent retained =>
      recent = nodes ∧ retained = guards ∧
      ∃ (row : machine.Row) (dense : Span), event = .Ready row ∧
        RowSpanAt nodes.deref ctx.spell guards.val row dense ∧
        SpanScopeAt reader.reifier.names.val dense original ∧ base <+: guards.val ⦄ := by
  apply WP.spec_mono (readback_ready_spec reader input nodes guards done idle)
  rintro ⟨event, after, recent, retained⟩ ⟨reported, stepAt, sameNodes, sameGuards⟩
  subst event
  subst after
  subst recent
  subst retained
  let row := { reader.row with width := reader.reifier.names.len, end_guard := guards.len }
  obtain ⟨ids, logical, split, values, covers⟩ := buffer.values
  have window : (guards.val.drop row.first_guard.val).take (row.end_guard.val - row.first_guard.val) = ids := by
    change (guards.val.drop reader.row.first_guard.val).take (guards.len.val - reader.row.first_guard.val) = ids
    rw [buffer.start]
    have length : guards.len.val = base.length + ids.length := by
      rw [show guards.len.val = guards.val.length from rfl, split, List.length_append]
    rw [length]
    have takeLen : base.length + ids.length - base.length = ids.length := by omega
    rw [takeLen, split]
    simp
  obtain ⟨dense, lhs, rhs, guardsAt, meaning⟩ := read_row_scope ctx.spell nodes.deref _
    row guards.val original logical distinct left right (window.symm ▸ values) (fun p => (covers p).symm)
  rw [window] at guardsAt
  refine ⟨rfl, rfl, row, dense, rfl, ⟨lhs, rhs, ?_, le_rfl, ?_⟩, meaning, ?_⟩
  · change reader.row.first_guard.val + dense.c.length = guards.val.length
    rw [buffer.start, split, List.length_append, guardsAt.length_eq]
  · intro i pat selected
    obtain ⟨inDense, atDense⟩ := List.getElem?_eq_some_iff.mp selected
    have inIds : i < ids.length := by rw [guardsAt.length_eq]; exact inDense
    refine ⟨ids[i], ?_, ?_⟩
    · change guards.val[reader.row.first_guard.val + i]? = some ids[i]
      rw [buffer.start, split, List.getElem?_append_right (by omega)]
      have atOffset : base.length + i - base.length = i := by omega
      rw [atOffset, List.getElem?_eq_getElem inIds]
    · rw [← atDense]
      exact guardsAt.get inIds inDense
  · exact split.symm ▸ List.prefix_append _ _

end RwLogVerified.DirectReference
