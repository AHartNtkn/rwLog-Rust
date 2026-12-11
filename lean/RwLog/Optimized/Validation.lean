import RwLog.Trusted.Semantics

/-!
# Checking the source domain

The structural condition and the source sort condition together characterize
the input accepted by the native checker.
-/

namespace RwLog.Optimized.Validation

/-- The decidable portion of the source well-formedness condition. -/
def structural (P : Program) (q : Rel) : Bool :=
  let names := P.defs.map Prod.fst
  let calls := q.calls ++ P.defs.flatMap (fun d => d.2.calls)
  let spans := q.spans ++ P.defs.flatMap (fun d => d.2.spans)
  decide names.Nodup && calls.all (fun n => names.contains n) && spans.all Span.firstOrder

theorem structural_iff (P : Program) (q : Rel) :
    structural P q = true ↔
      (P.defs.map Prod.fst).Nodup ∧
      (∀ n ∈ q.calls ++ P.defs.flatMap (fun d => d.2.calls), n ∈ P.defs.map Prod.fst) ∧
      (∀ s ∈ q.spans ++ P.defs.flatMap (fun d => d.2.spans), s.firstOrder = true) := by
  simp only [structural, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, and_assoc]

theorem wellFormed_iff (P : Program) (q : Rel) :
    P.WellFormed q ↔ structural P q = true ∧ P.sorts.WellFormed := by
  rw [structural_iff]
  constructor
  · rintro ⟨hn, hc, hs, hf⟩
    exact ⟨⟨hn, hc, hf⟩, hs⟩
  · rintro ⟨⟨hn, hc, hf⟩, hs⟩
    exact ⟨hn, hc, hs, hf⟩

end RwLog.Optimized.Validation
