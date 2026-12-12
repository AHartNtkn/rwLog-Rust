import RwLogVerified.SourceStructure
import RwLogVerified.RuntimeValidation

open Aeneas Aeneas.Std Result rwlog_sorts RwLog

namespace RwLogVerified.NativeValidationEntry

private abbrev SortVerdict := core.result.Result Bool sort_wellformed.Failure

/-- A successful native structural scan supplies the premise of the native sort
checker. An accepted certificate then decides well-formedness of this exact
source program and query. A declined certificate remains a distinct outcome. -/
theorem check_with_sorts_spec (program : RawProgram) (query : RawExpr) (sorts : Sorts)
    (queryRoom : exprCost query ≤ Usize.max) (queryNames : CallsFit query)
    (bodyRoom : ∀ row ∈ program.defs.val, exprCost row.2 ≤ Usize.max)
    (bodyNames : ∀ row ∈ program.defs.val, CallsFit row.2)
    (defNames : ∀ row ∈ program.defs.val, (nameBytes row.1).length ≤ Usize.max)
    {nm : Option Nat → Sym} (injective : Function.Injective nm)
    (rawSorts : Slice RwLogVerified.Runtime.Sorts.SortMutualAutomata.Decl)
    (certificate : sort_wellformed.Certificate) (limits : sort_wellformed.Limits)
    (encoded : RwLogVerified.Runtime.Sorts.SortDecision.SortsAt nm rawSorts sorts) :
    (do
      let structural ← rwlog_validation_source.validation.validate_structure program query
      match structural with
      | .Err _ => ok (none : Option SortVerdict)
      | .Ok _ =>
        let checked ← sort_wellformed.check_prepared rawSorts certificate limits
        ok (some checked)) ⦃ outcome =>
      match outcome with
      | none => ¬ (decodeProgram program.defs.val sorts).WellFormed (decodeExpr query)
      | some (.Ok accepted) =>
        accepted = true ↔ (decodeProgram program.defs.val sorts).WellFormed (decodeExpr query)
      | some (.Err _) => True ⦄ := by
  step with validate_structure_spec program query sorts queryRoom queryNames bodyRoom bodyNames defNames
    as ⟨checked, exactStructure⟩
  cases checked with
  | Err failure =>
    refine (WP.spec_ok _).mpr ?_
    intro wellFormed
    have structural := (Optimized.Validation.wellFormed_iff _ _).mp wellFormed |>.1
    cases exactStructure.mpr structural
  | Ok success =>
    have structural := exactStructure.mp (by cases success; rfl)
    step with RuntimeValidation.check_wellFormed_spec injective rawSorts certificate limits
      (decodeProgram program.defs.val sorts) (decodeExpr query) encoded structural as ⟨checked, accurate⟩
    cases checked <;> exact accurate

end RwLogVerified.NativeValidationEntry
