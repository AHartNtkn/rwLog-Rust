import RwLog.Trusted.Semantics

/-!
# Checking the source domain

Names and first-order syntax have finite decisions. The sort intersection
condition is supplied as kernel-checked evidence. A missing proof has its
own result, distinct from invalid syntax and from an empty query result.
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

inductive Status where
  | invalid
  | needsSortEvidence
  | valid
  deriving DecidableEq, Repr

/-- A Boolean result cannot supply the sort hypothesis. The valid branch
contains evidence of the source well-formedness condition itself. -/
inductive Checked (P : Program) (q : Rel) : Status → Type where
  | invalid (evidence : ¬ P.WellFormed q) : Checked P q .invalid
  | needsSortEvidence : Checked P q .needsSortEvidence
  | valid (evidence : P.WellFormed q) : Checked P q .valid

/-- Sort evidence can come from any independently checked decision or
proof. In particular, a caller can validate every well-formed source. -/
def check (P : Program) (q : Rel) (sortEvidence : Option (PLift P.sorts.WellFormed)) :
    (status : Status) × Checked P q status :=
  if h : structural P q = true then
    match sortEvidence with
    | some ⟨hs⟩ => ⟨.valid, .valid ((wellFormed_iff P q).2 ⟨h, hs⟩)⟩
    | none => ⟨.needsSortEvidence, .needsSortEvidence⟩
  else
    ⟨.invalid, .invalid (fun hw => h ((wellFormed_iff P q).1 hw).1)⟩

theorem check_accepts_of_wellFormed {P : Program} {q : Rel} (hw : P.WellFormed q)
    (hs : P.sorts.WellFormed) : (check P q (some ⟨hs⟩)).1 = .valid := by
  simp [check, ((wellFormed_iff P q).1 hw).1]

end RwLog.Optimized.Validation
