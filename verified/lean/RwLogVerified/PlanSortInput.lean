import RwLogVerified.GraphSortLowering
import RwLogVerified.Runtime.Sorts.SortInput
import RwLogVerified.RuntimeValidation

/-! The two extraction roots describe the same borrowed Rust sort rows. -/

open Aeneas Aeneas.Std Result alloc.vec RwLog

namespace RwLogVerified.PlanSortInput

open RwLogVerified.Runtime.Sorts

/-- A model-only view of the shared Rust `SortDef`, whose layout is extracted
in each kernel. The native engine directly borrows the plan's existing rows. -/
def checkedView (rows : Vec GraphSortLowering.PlanDeclaration) : Slice SortInput.PlanDeclaration :=
  Slice.from (rows.val.map fun row => (row.1, ⟨row.2.cases, row.2.rest⟩)) (by scalar_tac)

theorem checkedView_exact (nm : Option Nat → Sym) (rows : Vec GraphSortLowering.PlanDeclaration) :
    (checkedView rows).val.map (SortInput.planDeclaration nm) =
      rows.val.map (GraphSortLowering.internedDeclaration nm) := by
  simp only [checkedView, Slice.from_val, List.map_map]
  apply List.map_congr_left
  intro row mem
  rfl

/-- A successful prepared input built from the compiled plan meets the source
premise of the native checked-sort well-formedness theorem. -/
theorem prepare_input_spec {O : Type} {observer : rwlog_sorts.sort_input.InputObserver O} {valid : O → Prop}
    (correct : SortInput.CorrectObserver observer valid) (state : O) (live : valid state) (nm : Option Nat → Sym)
    (rows : Vec GraphSortLowering.PlanDeclaration) (source : Slice GraphSortLowering.RawDeclaration)
    (ordered : rows.val.map (GraphSortLowering.internedDeclaration nm) =
      source.val.map GraphSortLowering.rawDeclaration) (issued work : Usize) :
    rwlog_sorts.sort_input.encode observer state (checkedView rows) issued work ⦃ out =>
      valid out.2.1 ∧
        match out.1 with
        | .Ok input => SortDecision.SortsAt nm input.declarations.deref
            (source.val.map GraphSortLowering.rawDeclaration)
        | .Err _ => True ⦄ := by
  refine WP.spec_mono (SortInput.encode_spec correct state live nm (checkedView rows) issued work) ?_
  rintro ⟨answer, next, remaining⟩ ⟨validNext, complete⟩
  refine ⟨validNext, ?_⟩
  cases answer with
  | Err _ => trivial
  | Ok input => simpa only [checkedView_exact, ordered] using complete.1

/-- Compose the two executed Rust kernels through their common declaration
representation and symbol interpretation. A capacity failure does not supply a
certificate. The intermediate view is only the cross-extraction representation. -/
theorem lower_and_prepare_input_spec {S O : Type} {sink : rwlog_graph.sort_lowering.SymbolSink S}
    {observer : rwlog_sorts.sort_input.InputObserver O} {symbolsValid : S → Prop} {indexValid : O → Prop}
    {realizes : S → (Option Nat → Sym) → Prop} {footprint : S → Nat} {nm : Option Nat → Sym}
    (interns : GraphSortLowering.CorrectSymbolSink sink symbolsValid realizes footprint)
    (correct : SortInput.CorrectObserver observer indexValid)
    (symbols : S) (symbolsLive : symbolsValid symbols) (index : O) (indexLive : indexValid index)
    (source : Slice GraphSortLowering.RawDeclaration) (issued : S → Usize) (work : Usize)
    (room : footprint symbols + GraphSortLowering.sourceWork source.val ≤ Usize.max) :
    (do
      let (rows, nextSymbols) ← rwlog_graph.sort_lowering.lower_sorts sink symbols source
      let (checked, nextIndex, left) ← rwlog_sorts.sort_input.encode observer index (checkedView rows)
        (issued nextSymbols) work
      ok (checked, nextSymbols, nextIndex, left)) ⦃ out =>
      symbolsValid out.2.1 ∧ indexValid out.2.2.1 ∧
        footprint out.2.1 ≤ footprint symbols + GraphSortLowering.sourceWork source.val ∧
        GraphSortLowering.Preserves realizes symbols out.2.1 ∧
        (realizes out.2.1 nm →
          match out.1 with
          | .Ok input => SortDecision.SortsAt nm input.declarations.deref
              (source.val.map GraphSortLowering.rawDeclaration)
          | .Err _ => True) ⦄ := by
  step with GraphSortLowering.lower_sorts_spec interns symbols symbolsLive source room
    as ⟨rows, next, validNext, growth, preserved, ordered⟩
  step with SortInput.encode_spec correct index indexLive nm (checkedView rows) (issued next) work
    as ⟨checked, nextIndex, left, indexReady, encoded⟩
  refine ⟨validNext, indexReady, growth, preserved, ?_⟩
  intro known
  cases checked with
  | Err _ => trivial
  | Ok _ =>
    simpa only [checkedView_exact, ordered nm known] using encoded.1

/-- Once the prepared input succeeds, the actual native sort checker decides
well-formedness of this source on every Boolean result. Declined inputs or
certificates remain separate outcomes. -/
theorem check_prepared_wellFormed_spec {O : Type} {observer : rwlog_sorts.sort_input.InputObserver O}
    {valid : O → Prop} (correct : SortInput.CorrectObserver observer valid)
    (state : O) (live : valid state) {nm : Option Nat → Sym} (injective : Function.Injective nm)
    (rows : Vec GraphSortLowering.PlanDeclaration) (source : Slice GraphSortLowering.RawDeclaration)
    (ordered : rows.val.map (GraphSortLowering.internedDeclaration nm) = source.val.map GraphSortLowering.rawDeclaration)
    (issued work : Usize) (P : Program) (q : Rel)
    (sourceSorts : P.sorts = source.val.map GraphSortLowering.rawDeclaration)
    (structureOk : Optimized.Validation.structural P q = true)
    (certificate : rwlog_sorts.sort_input.Input → rwlog_sorts.sort_wellformed.Certificate)
    (limits : rwlog_sorts.sort_wellformed.Limits) :
    (do
      let out ← rwlog_sorts.sort_input.encode observer state (checkedView rows) issued work
      match out.1 with
      | .Err _ => ok none
      | .Ok input =>
        let checked ← rwlog_sorts.sort_wellformed.check_prepared input.declarations.deref (certificate input) limits
        ok (some checked)) ⦃ result =>
      match result with
      | some (.Ok accepted) => accepted = true ↔ P.WellFormed q
      | _ => True ⦄ := by
  step with prepare_input_spec correct state live nm rows source ordered issued work
    as ⟨encoded, indexReady, exactSorts⟩
  obtain ⟨out, index, remaining⟩ := encoded
  cases out with
  | Err _ => exact (WP.spec_ok _).mpr trivial
  | Ok input =>
    have faithful : SortDecision.SortsAt nm input.declarations.deref P.sorts := by
      rw [sourceSorts]
      exact exactSorts
    step with RuntimeValidation.check_wellFormed_spec injective input.declarations.deref
      (certificate input) limits P q faithful structureOk as ⟨checked, accurate⟩
    cases checked <;> exact accurate

end RwLogVerified.PlanSortInput
