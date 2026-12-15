import RwLogVerified.ComponentResources

/-! Public indexing and ground membership of a closed component. -/
namespace RwLogVerified.Component

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_driver
open CombinedService (protectedPort relationalPort)
open Factor (Context Ground reader counters)
open SourceCertificate (RawProgram RawExpr sourceRel)
open DirectReference (sourceProgram)
open Closure (Good width nodes capacity period)

theorem exact_eq (s : State) :
    runtime.Runtime.exact protectedPort reader extent counters relationalPort (.Component s) =
      .ok s.tables.closed := rfl

theorem runtime_count_exact (s : State) (rows : Usize) :
    runtime.Runtime.count protectedPort reader extent counters relationalPort (.Component s) rows
      ⦃ total => total.val = rows.val + s.tables.closed.toNat ⦄ :=
  count_exact rows s.tables.closed

/-- The additional relation has one index, immediately after the protected rows. -/
theorem entry_exact (s : State) (rows index : Usize) :
    entry (.Component s) rows index = .ok
      (if index < rows then .Previous (.Row index)
       else if index = rows ∧ s.tables.closed = true then .Relation else .Previous .Missing) := by
  by_cases last : index = rows
  · subst index
    cases done : s.tables.closed <;> simp [entry, runtime.Runtime.entry, done, Factor.entry_exact]
  · by_cases prior : index < rows <;> simp [entry, runtime.Runtime.entry, last, prior, Factor.entry_exact]

/-- The width addition succeeds for every closed table. Its root bit
decides membership for each pair of represented ground terms. -/
theorem has_exact {ctx : Context} {raw : RawProgram} {query : RawExpr} {tape : source.SourceTape}
    {s t : State} {x y : Usize} {left right : GTerm}
    (started : Started ctx raw query tape s) (stable : inputOf t = inputOf s)
    (good : Good ctx raw tape (inputOf t) t.tables) (closed : t.tables.closed = true)
    (lhs : Ground ctx x left) (rhs : Ground ctx y right) :
    ∃ (w : Usize) (hit : Bool), (inputOf t).terms.len + 1#usize = Result.ok w ∧ w.val = width (inputOf t) ∧
      t.tables.store.has w (inputOf t).root x y = .ok hit ∧
      (hit = true ↔ (left, right) ∈ (sourceProgram raw).pairs (sourceRel query)) := by
  have full := good.full closed
  have fits := good.selected.1
  have pos : 0 < width (inputOf t) := Nat.succ_pos _
  have space : width (inputOf t) ≤ period (inputOf t) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos fits.1 pos) pos)
  have room : (inputOf t).terms.len.val + (1#usize).val ≤ Usize.max := by
    rw [alloc.vec.Vec.len_val]
    have bound := fits.2
    change width (inputOf t) ≤ Usize.max
    omega
  obtain ⟨w, added, size⟩ := Gate.result_witness
    (Usize.add_spec (x := (inputOf t).terms.len) (y := 1#usize) room)
  rw [alloc.vec.Vec.len_val] at size
  change w.val = width (inputOf t) at size
  have shape : t.tables.store.bits.val.length = nodes (inputOf t) * w.val * w.val := by
    rw [size]
    exact full
  obtain ⟨hit, lookup, matched⟩ := Closure.has_exact shape (inputOf t).root x y
  refine ⟨w, hit, added, size, lookup, ?_⟩
  rw [matched, size, ← Closure.good_exact (stable.symm ▸ started.valid) good closed]
  constructor
  · exact fun found => ⟨x, y, found, lhs, rhs⟩
  · rintro ⟨a, b, found, first, second⟩
    have ax : a = x := UScalar.eq_of_val_eq (SourceIndex.ground_injective ctx.unique ctx.distinct first lhs)
    have by' : b = y := UScalar.eq_of_val_eq (SourceIndex.ground_injective ctx.unique ctx.distinct second rhs)
    rwa [← ax, ← by']

end RwLogVerified.Component
