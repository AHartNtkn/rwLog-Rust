import RwLogVerified.SourceStructure
import RwLogVerified.RuntimeValidation

open Aeneas Aeneas.Std Result rwlog_graph rwlog_sorts RwLog

namespace RwLogVerified.SourceStructure

private abbrev SortVerdict := core.result.Result Bool sort_wellformed.Failure

/-- A successful native structural scan supplies the premise of the native sort
checker. An accepted certificate then decides well-formedness of this exact
source program and query. A declined certificate remains a distinct outcome. -/
theorem check_with_sorts_spec {I : Type} {ops : source_structure.DefinitionNames I}
    {model : I → List Name → Prop} (index : NameIndex ops model)
    (defs : Slice (Name × RawExpr)) (query : RawExpr) (names : I) (empty : model names [])
    (sorts : Sorts) (queryFits : exprCost query ≤ Usize.max)
    (defsFit : ∀ row ∈ defs.val, exprCost row.2 ≤ Usize.max)
    {nm : Option Nat → Sym} (injective : Function.Injective nm)
    (rawSorts : Slice RwLogVerified.Runtime.Sorts.SortMutualAutomata.Decl)
    (certificate : sort_wellformed.Certificate) (limits : sort_wellformed.Limits)
    (encoded : RwLogVerified.Runtime.Sorts.SortDecision.SortsAt nm rawSorts sorts) :
    (do
      let structural ← source_structure.check ops defs query names
      match structural.1 with
      | .Err _ => ok (none : Option SortVerdict)
      | .Ok _ =>
        let checked ← sort_wellformed.check_prepared rawSorts certificate limits
        ok (some checked)) ⦃ outcome =>
      match outcome with
      | none => ¬ (decodeProgram defs.val sorts).WellFormed (decodeExpr query)
      | some (.Ok accepted) =>
        accepted = true ↔ (decodeProgram defs.val sorts).WellFormed (decodeExpr query)
      | some (.Err _) => True ⦄ := by
  step with check_spec index defs query names empty sorts queryFits defsFit as ⟨pair, exactStructure⟩
  obtain ⟨checked, indexOut⟩ := pair
  cases checked with
  | Err failure =>
    refine (WP.spec_ok _).mpr ?_
    intro wellFormed
    have structural := (Optimized.Validation.wellFormed_iff _ _).mp wellFormed |>.1
    cases exactStructure.mpr structural
  | Ok success =>
    have structural := exactStructure.mp (by cases success; rfl)
    step with RuntimeValidation.check_wellFormed_spec injective rawSorts certificate limits
      (decodeProgram defs.val sorts) (decodeExpr query) encoded structural as ⟨checked, accurate⟩
    cases checked <;> exact accurate

end RwLogVerified.SourceStructure
