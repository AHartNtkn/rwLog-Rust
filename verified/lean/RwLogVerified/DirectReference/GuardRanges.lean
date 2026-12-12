import RwLogVerified.DirectReference.GuardBuffer

/-! Raw source guards and solved arena guards are read from their actual
immutable input ranges, with the precise variable offsets of their scope. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (View Node TermAt)

def guardTable (scope : readback.Scope) (input : machine.Input) (base : List Usize) : List Usize :=
  match scope with
  | .Source => input.guards.val
  | .Solved _ => base

structure GuardRangeAt (ctx : ReadContext) (input : machine.Input) (base : List Usize)
    (range : readback.GuardRange) (patterns : List Pat) : Prop where
  count : range.first.val + patterns.length = range.end.val
  reads : ∀ i pat, patterns[i]? = some pat →
    ∃ id, (guardTable ctx.scope input base)[range.first.val + i]? = some id ∧
      ctx.Input ⟨id, range.offset⟩ pat

/-- Taking both source leaves uses the raw guard tape with no variable
offset. The checked raw IDs need no bound proportional to their values. -/
theorem source_guard_range (ctx : ReadContext) (input : machine.Input) (base : List Usize)
    (tape : source.SourceTape) (raw : SourceCertificate.RawSpan) (left right : Usize) (guard : source.Window)
    (checked : SourceCertificate.SpanAt tape raw left right guard)
    (scope : ctx.scope = .Source) (symbols : ctx.symbols = tape.symbols)
    (source : ctx.source = tape.terms) (entries : input.guards.val = tape.guards.val) :
    GuardRangeAt ctx input base ⟨guard.first, guard.end, 0#usize⟩ (raw.c.val.map SourceCertificate.rawPattern) := by
  refine ⟨?_, ?_⟩
  · have ordered := checked.window.1
    have count := checked.window.2.2
    simp only [List.length_map]
    omega
  · intro i pat occurrence
    rw [List.getElem?_map] at occurrence
    cases get : raw.c.val[i]? with
    | none => simp [get] at occurrence
    | some term =>
      have equal : SourceCertificate.rawPattern term = pat := by simpa [get] using occurrence
      subst pat
      obtain ⟨id, address, decoded⟩ := checked.terms i term (Nat.zero_le _) get
      refine ⟨id, ?_, ?_⟩
      · simp only [guardTable, scope, entries]
        exact address
      · rw [ReadContext.Input, scope]
        exact ⟨term, by simpa only [symbols, source] using decoded, rfl⟩

/-- The solve bank is applied to every old guard using the exact span-scope
shift, preserving the read order. The earlier row interval is stable. -/
theorem solved_guard_range (ctx : ReadContext) (input : machine.Input) (base : List Usize)
    (bindings : alloc.vec.Vec (Option View)) (range : readback.GuardRange) (original : List Pat)
    (width : Nat) (scope : ctx.scope = .Solved bindings)
    (count : range.first.val + original.length = range.end.val)
    (decoded : ∀ i pat, original[i]? = some pat →
      ∃ id, base[range.first.val + i]? = some id ∧ TermAt ctx.base ctx.spell width ⟨id, 0#usize⟩ pat)
    (fits : range.offset.val + width ≤ bindings.val.length)
    (capacity : bindings.val.length ≤ 2 ^ UScalarTy.Usize.numBits) :
    GuardRangeAt ctx input base range (original.map fun p => (p.rename (range.offset.val + ·)).bind ctx.subst) := by
  refine ⟨by simpa only [List.length_map], ?_⟩
  intro i pat stored
  rw [List.getElem?_map] at stored
  cases get : original[i]? with
  | none => simp [get] at stored
  | some term =>
    have equal : (term.rename (range.offset.val + ·)).bind ctx.subst = pat := by simpa [get] using stored
    subst pat
    obtain ⟨id, address, exactTerm⟩ := decoded i term get
    refine ⟨id, ?_, ?_⟩
    · simpa [guardTable, scope] using address
    · rw [ReadContext.Input, scope]
      exact ⟨_, exactTerm.relocate range.offset range.offset.val (by simp) fits capacity, rfl⟩

theorem guard_view_exact (reader : readback.Readback) (input : machine.Input)
    (guards : alloc.vec.Vec Usize) (base suffix : List Usize) (atGuard offset id : Usize)
    (layout : guards.val = base ++ suffix)
    (record : (guardTable reader.scope input base)[atGuard.val]? = some id) :
    reader.guard_view input guards.deref atGuard offset = .ok (some ⟨id, offset⟩) := by
  cases scope : reader.scope with
  | Source =>
    simp only [readback.Readback.guard_view, scope]
    have full : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Usize) input.guards () =
        .ok input.guards.slice := by simp [alloc.vec.Vec.index]
    rw [full, bind_ok, Runtime.Term.slice_get_list]
    rw [scope] at record
    rw [show input.guards.slice.val[atGuard.val]? = some id from record, bind_ok]
  | Solved bank =>
    rw [scope] at record
    have address : base[atGuard.val]? = some id := record
    have inside := (List.getElem?_eq_some_iff.mp address).1
    simp only [readback.Readback.guard_view, scope, bind_ok, Runtime.Term.slice_get_list, Runtime.Term.deref_list,
      layout, List.getElem?_append_left inside, address]

theorem guard_range_input {ctx : ReadContext} {reader : readback.Readback} {input : machine.Input}
    {guards : alloc.vec.Vec Usize} {base suffix : List Usize} {range : readback.GuardRange} {expected : List Pat}
    {atGuard : Usize} {done tail : List Pat} {p : Pat}
    (rangeAt : GuardRangeAt ctx input base range expected)
    (previous : expected = done ++ p :: tail) (cursor : atGuard.val = range.first.val + done.length)
    (scope : reader.scope = ctx.scope) (layout : guards.val = base ++ suffix) :
    ∃ v, reader.guard_view input guards.deref atGuard range.offset = .ok (some v) ∧ ctx.Input v p := by
  have peek : expected[done.length]? = some p := by rw [previous]; simp
  obtain ⟨id, physical, meaning⟩ := rangeAt.reads done.length p peek
  refine ⟨⟨id, range.offset⟩, guard_view_exact reader input guards base suffix _ _ _ layout ?_, meaning⟩
  rw [scope, cursor]
  exact physical

/-- With the native duplicate obligation settled, the first exhausted
range changes to the exact start of the second range. -/
theorem first_range_done (reader : readback.Readback) (input : machine.Input)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize)
    (root : reader.root = .First reader.first.end) (idle : reader.append_guard = none) :
    reader.step input nodes guards = .ok (.Pending, { reader with root := .Second reader.second.first }, nodes, guards) := by
  simp [readback.Readback.step, idle, root]

theorem second_range_done (reader : readback.Readback) (input : machine.Input)
    (nodes : alloc.vec.Vec Node) (guards : alloc.vec.Vec Usize)
    (root : reader.root = .Second reader.second.end) (idle : reader.append_guard = none) :
    reader.step input nodes guards = .ok (.Pending, { reader with root := .Done }, nodes, guards) := by
  simp [readback.Readback.step, idle, root]

end RwLogVerified.DirectReference
