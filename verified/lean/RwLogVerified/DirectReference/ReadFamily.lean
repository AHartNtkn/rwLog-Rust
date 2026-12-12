import RwLogVerified.DirectReference.ReadTerm
import RwLog.Trusted.Semantics

/-! All readback endpoints and guards share one variable bank; duplicate
guards may be discarded without changing the span denotation. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std RwLog

structure SpanScopeAt (names : List Usize) (dense original : Span) : Prop where
  distinct : names.Nodup
  left : dense.l.bind (alpha names) = original.l
  right : dense.r.bind (alpha names) = original.r
  guards : ∀ guard, guard ∈ original.c ↔ guard ∈ dense.c.map (Term.bind (alpha names))
  supported : ∀ t ∈ dense.l :: dense.r :: dense.c, ∀ x ∈ t.vars, x < names.length

/-- Shared alpha assignment and duplicate guard elimination preserve exactly
the ground pairs under any current interpretation of the sorts. -/
theorem span_scope_denotation {names : List Usize} {dense original : Span}
    (scope : SpanScopeAt names dense original) (M : Interp) : dense.denAt M = original.denAt M := by
  ext pair
  change (∃ σ : Nat → GTerm, pair.1 = dense.l.bind σ ∧ pair.2 = dense.r.bind σ ∧
      ∀ c ∈ dense.c, c.bind σ ∈ M) ↔
    (∃ σ : Nat → GTerm, pair.1 = original.l.bind σ ∧ pair.2 = original.r.bind σ ∧
      ∀ c ∈ original.c, c.bind σ ∈ M)
  constructor
  · rintro ⟨values, left, right, guards⟩
    obtain ⟨raw, recovered⟩ := alpha_surjective scope.distinct values
    have transfer (t : Pat) (atSpan : t ∈ dense.l :: dense.r :: dense.c) :
        (t.bind (alpha names)).bind raw = t.bind values := by
      rw [Term.bind_bind]
      apply Term.bind_congr
      intro i used
      have inside := scope.supported _ atSpan i used
      simpa [alpha, List.getElem?_eq_getElem inside] using recovered i inside
    refine ⟨raw, ?_, ?_, ?_⟩
    · rw [← scope.left, transfer _ (by simp)]
      exact left
    · rw [← scope.right, transfer _ (by simp)]
      exact right
    · intro guard used
      obtain ⟨short, present, rfl⟩ := List.mem_map.mp ((scope.guards guard).mp used)
      rw [transfer _ (by simp [present])]
      exact guards short present
  · rintro ⟨raw, left, right, guards⟩
    let values (i : Nat) := raw (names[i]?.getD 0#usize).val
    have transfer (t : Pat) : t.bind values = (t.bind (alpha names)).bind raw := by
      simp [values, alpha]
    refine ⟨values, by rw [transfer, scope.left]; exact left, by rw [transfer, scope.right]; exact right, ?_⟩
    intro t used
    rw [transfer]
    exact guards _ ((scope.guards _).mpr (List.mem_map.mpr ⟨t, used, rfl⟩))

/-- Unpack the actual output handles into dense patterns and recover the
original patterns by the one shared alpha substitution. -/
theorem ValuesAt.dense {spell : Nat → Sym} {nodes : Slice Runtime.Term.Node} {names : List Usize}
    {handles : List Usize} {patterns : List Pat} (values : ValuesAt spell nodes names handles patterns) :
    ∃ dense,
      List.Forall₂ (fun id p => Runtime.Term.TermAt nodes spell names.length ⟨id, 0#usize⟩ p) handles dense ∧
      dense.map (Term.bind (alpha names)) = patterns ∧
      ∀ t ∈ dense, ∀ v ∈ t.vars, v < names.length := by
  induction values with
  | nil => exact ⟨[], .nil, rfl, by simp⟩
  | cons represented _ ih =>
    obtain ⟨head, descriptor, renamed⟩ := represented
    obtain ⟨tail, descriptors, renames, bounded⟩ := ih
    refine ⟨head :: tail, .cons descriptor descriptors, by simp [renamed, renames], ?_⟩
    intro t member
    rcases List.mem_cons.mp member with rfl | stored
    · exact descriptor.variables_lt
    · exact bounded t stored

/-- A row's actual endpoint and guard handles denote the source span under
every interpretation when the finished scan retains its guard membership. -/
theorem read_row_denotation (spell : Nat → Sym) (nodes : Slice Runtime.Term.Node)
    (names : List Usize) (row : rwlog_certificate.machine.Row) (guards : List Usize)
    (original : Span) (logicalGuards : List Pat) (M : Interp)
    (distinct : names.Nodup)
    (left : OutputAt spell nodes names row.left original.l)
    (right : OutputAt spell nodes names row.right original.r)
    (readGuards : ValuesAt spell nodes names
      ((guards.drop row.first_guard.val).take (row.end_guard.val - row.first_guard.val)) logicalGuards)
    (guardCoverage : ∀ guard, guard ∈ logicalGuards ↔ guard ∈ original.c) :
    ∃ dense : Span,
      Runtime.Term.TermAt nodes spell names.length ⟨row.left, 0#usize⟩ dense.l ∧
      Runtime.Term.TermAt nodes spell names.length ⟨row.right, 0#usize⟩ dense.r ∧
      List.Forall₂ (fun id p => Runtime.Term.TermAt nodes spell names.length ⟨id, 0#usize⟩ p)
        ((guards.drop row.first_guard.val).take (row.end_guard.val - row.first_guard.val)) dense.c ∧
      dense.denAt M = original.denAt M := by
  obtain ⟨l, leftAt, hl⟩ := left
  obtain ⟨r, rightAt, hr⟩ := right
  obtain ⟨c, guardsAt, hc, bounded⟩ := readGuards.dense
  refine ⟨⟨l, r, c⟩, leftAt, rightAt, guardsAt, span_scope_denotation ⟨distinct, hl, hr, ?_, ?_⟩ M⟩
  · intro guard
    change guard ∈ original.c ↔ guard ∈ c.map (Term.bind (alpha names))
    rw [hc]
    exact (guardCoverage guard).symm
  · intro t seen
    change t ∈ l :: r :: c at seen
    rcases List.mem_cons.mp seen with rfl | tail
    · exact leftAt.variables_lt
    rcases List.mem_cons.mp tail with rfl | due
    · exact rightAt.variables_lt
    · exact bounded t due

end RwLogVerified.DirectReference
