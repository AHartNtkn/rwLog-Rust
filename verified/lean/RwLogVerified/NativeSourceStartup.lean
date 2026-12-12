import RwLogVerified.NativeCompilerModel
import RwLogVerified.NativeDirectory
import RwLogVerified.NativeObservation
import RwLogVerified.SourceStructure
import RwlogEngine.Start
import RwLogVerified.NativePreparedColumns
import RwLog.SpanLayer.Sorts

open Aeneas Aeneas.Std rwlog_native_graph RwLog

namespace RwLogVerified.NativeSourceStartup

open GraphProgramDriver (ExprFits nodesOf arenaOf)
open GraphExprDriver (requiredNodes arenaNeeded)
open NativeValidationEntry (decodeProgram decodeExpr exprCost CallsFit nameBytes)
open NativeCompilerModel (decodeName SortNamesAt)

private abbrev rawSorts (program : source.SourceProgram) : Sorts :=
  program.sorts.val.map GraphSortLowering.rawDeclaration

private def unusedSpelling (issued : List Name) (code : Nat) : Name :=
  String.ofList (List.replicate ((issued.map String.length).sum + code + 1) 'a')

private theorem unused_length (issued : List Name) (code : Nat) :
    (unusedSpelling issued code).length = (issued.map String.length).sum + code + 1 := by
  simp only [unusedSpelling, String.length_ofList, List.length_replicate]

private theorem length_bound {issued : List Name} {spelling : Name} (used : spelling ∈ issued) :
    spelling.length ≤ (issued.map String.length).sum := by
  induction issued with
  | nil => simp at used
  | cons label tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp used with rfl | found
    · omega
    · have bound := ih found
      omega

private theorem unused_different {issued : List Name} {spelling : Name}
    (used : spelling ∈ issued) (code : Nat) : spelling ≠ unusedSpelling issued code := by
  intro same
  have bound := length_bound used
  rw [same, unused_length] at bound
  omega

/-- Extend the actual arena spellings to the total interpretation used by
    the sort checker, giving each unused code a distinct spelling. -/
def interpretSymbols (issued : List Name) : Option Nat → Sym
  | none => unusedSpelling issued 0
  | some code => issued[code]?.getD (unusedSpelling issued (code + 1))

theorem interpretSymbols_read {issued : List Name} {code : Nat} {spelling : Name}
    (stored : issued[code]? = some spelling) : interpretSymbols issued (some code) = spelling := by
  simp [interpretSymbols, stored]

theorem interpretSymbols_injective {issued : List Name} (unique : issued.Nodup) :
    Function.Injective (interpretSymbols issued) := by
  intro first second same
  cases first with
  | none =>
    cases second with
    | none => rfl
    | some next =>
      cases found : issued[next]? with
      | none =>
        simp only [interpretSymbols, found, Option.getD_none] at same
        have lengths := congrArg String.length same
        simp only [unused_length] at lengths
        omega
      | some label =>
        have foundName := List.mem_of_getElem? found
        simp only [interpretSymbols, found, Option.getD_some] at same
        exact (unused_different foundName 0 same.symm).elim
  | some prior =>
    cases second with
    | none =>
      cases found : issued[prior]? with
      | none =>
        simp only [interpretSymbols, found, Option.getD_none] at same
        have lengths := congrArg String.length same
        simp only [unused_length] at lengths
        omega
      | some label =>
        have foundName := List.mem_of_getElem? found
        simp only [interpretSymbols, found, Option.getD_some] at same
        exact (unused_different foundName 0 same).elim
    | some next =>
      cases priorAt : issued[prior]? <;> cases nextAt : issued[next]? <;>
        simp only [interpretSymbols, priorAt, nextAt, Option.getD_none, Option.getD_some] at same
      · have lengths := congrArg String.length same
        simp only [unused_length] at lengths
        exact congrArg some (by omega)
      · exact (unused_different (List.mem_of_getElem? nextAt) _ same.symm).elim
      · exact (unused_different (List.mem_of_getElem? priorAt) _ same).elim
      · have inBounds := (List.getElem?_eq_some_iff.mp priorAt).1
        have equal := priorAt.trans ((congrArg some same).trans nextAt.symm)
        exact congrArg some (unique.eq_of_getElem?_eq inBounds equal)

private theorem source_wellFormed {program : source.SourceProgram} {query : source.Expr}
    {compiled : plan.Plan} {prepared : rwlog_engine.NativeSorts} {budget : rwlog.validation.ValidationBudget}
    {names : Option Nat → Sym} (injective : Function.Injective names)
    (structural : Optimized.Validation.structural
        (NativeValidationEntry.decodeProgram program.defs.val
          (program.sorts.val.map GraphSortLowering.rawDeclaration))
        (NativeValidationEntry.decodeExpr query) = true)
    (returned : rwlog.validation.prepare_sorts compiled budget = .ok (.Ok prepared))
    (ordered : compiled.sorts.val.map (GraphSortLowering.internedDeclaration names) =
      program.sorts.val.map GraphSortLowering.rawDeclaration) :
    (NativeValidationEntry.decodeProgram program.defs.val
      (program.sorts.val.map GraphSortLowering.rawDeclaration)).WellFormed
        (NativeValidationEntry.decodeExpr query) := by
  apply (Optimized.Validation.wellFormed_iff _ _).mpr
  refine ⟨structural, ?_⟩
  change Sorts.WellFormed (program.sorts.val.map GraphSortLowering.rawDeclaration)
  by_cases empty : compiled.sorts.val = []
  · have sourceEmpty : program.sorts.val.map GraphSortLowering.rawDeclaration = [] := by
      simpa [empty] using ordered.symm
    rw [sourceEmpty]
    exact Sorts.wellFormed_nil
  · exact (NativeSortPreparation.prepare_sorts_membership compiled budget empty returned injective
      (program.sorts.val.map GraphSortLowering.rawDeclaration) (fun code => names (some code.val)) ordered).1

/-- A successful public start installs a graph with the decoded source meaning.
    The sort declaration order and initial scheduler state refer to that same
    graph. The source scanner and checked sort certificate establish
    well-formedness. The bounds cover the scanner, tape and native arena. -/
theorem admitted_start {program : source.SourceProgram} {query : source.Expr}
    {budget : rwlog.validation.ValidationBudget} {created : rwlog_engine.Query}
    (execution : rwlog_engine.start program query budget = .ok (.Ok created))
    (queryRoom : exprCost query ≤ Usize.max) (queryNames : CallsFit query)
    (bodyRoom : ∀ row ∈ program.defs.val, exprCost row.2 ≤ Usize.max)
    (bodyNames : ∀ row ∈ program.defs.val, CallsFit row.2)
    (defNames : ∀ row ∈ program.defs.val, (nameBytes row.1).length ≤ Usize.max)
    (definitionFits : ∀ row ∈ program.defs.val, ExprFits row.2) (queryFits : ExprFits query)
    (tapeRoom : 1 + nodesOf program.defs.val + requiredNodes query ≤ Usize.max)
    (arenaRoom : GraphSortLowering.sourceWork program.sorts.val + arenaOf program.defs.val +
      arenaNeeded query ≤ Usize.max) :
    (decodeProgram program.defs.val (rawSorts program)).WellFormed (decodeExpr query) ∧
      ∃ compiled prepared,
        rwlog.validation.prepare_sorts compiled budget = .ok (.Ok prepared) ∧
        rwlog_engine.StartupAt compiled prepared created.engine ∧
        ∃ frame : NativePlanBridge.CompileFrame program query compiled,
          (frame.finalPlan (NativePlanBridge.readTerm decodeName compiled.arena) (rawSorts program)).SourceAt
            (decodeProgram program.defs.val (rawSorts program)) (decodeExpr query) ∧
          ∃ names : Option Nat → Sym, Function.Injective names ∧
            (∀ code spelling, (compiled.arena.symbols.val.map decodeName)[code]? = some spelling →
              names (some code) = spelling) ∧
            compiled.sorts.val.map (GraphSortLowering.internedDeclaration names) = rawSorts program := by
  obtain ⟨compiled, prepared, scanned, lowered, sorted, started⟩ := rwlog_engine.start_success execution
  have checks := NativeValidationEntry.validate_structure_spec program query (rawSorts program)
    queryRoom queryNames bodyRoom bodyNames defNames
  rw [scanned, WP.spec_ok] at checks
  obtain ⟨frame⟩ := NativePlanBridge.compile_frame program query compiled lowered
  have sortRoom : GraphSortLowering.sourceWork program.sorts.val ≤ Usize.max := by omega
  obtain ⟨valid, used, named⟩ := NativeCompilerModel.lowered_sorts frame sortRoom
  change NativeCompilerModel.footprint (NativePlanBridge.loweringInput frame.sortedArena).store ≤
    GraphSortLowering.sourceWork program.sorts.val at used
  have termRoom : NativeCompilerModel.footprint
      (NativePlanBridge.loweringInput frame.sortedArena).store + arenaOf program.defs.val +
      arenaNeeded query ≤ Usize.max := by omega
  obtain ⟨kept, unique, meaning⟩ :=
    NativeCompilerModel.admitted_frame frame valid definitionFits queryFits tapeRoom termRoom
  let names := interpretSymbols (compiled.arena.symbols.val.map decodeName)
  have injective : Function.Injective names := interpretSymbols_injective unique
  have reads (code : Nat) (spelling : Name)
      (stored : (compiled.arena.symbols.val.map decodeName)[code]? = some spelling) :
      names (some code) = spelling := interpretSymbols_read stored
  have sortedRead : SortNamesAt frame.sortedArena names := by
    intro code spelling stored
    change (frame.sortedArena.symbols.val.map decodeName)[code]? = some spelling at stored
    obtain ⟨suffix, appended⟩ := kept.map decodeName
    have inside := (List.getElem?_eq_some_iff.mp stored).1
    apply reads
    rw [← appended, List.getElem?_append_left inside, stored]
  have order := named names sortedRead
  exact ⟨source_wellFormed injective (checks.mp rfl) sorted order, compiled, prepared, sorted, started, frame,
    meaning (rawSorts program), names, injective, reads, order⟩

/-- Public startup gives the exact prepared columns for its source sorts.
    The same symbol interpretation agrees with every returned public spelling. -/
theorem admitted_start_columns {program : source.SourceProgram} {query : source.Expr}
    {budget : rwlog.validation.ValidationBudget} {created : rwlog_engine.Query}
    (execution : rwlog_engine.start program query budget = .ok (.Ok created))
    (queryRoom : exprCost query ≤ Usize.max) (queryNames : CallsFit query)
    (bodyRoom : ∀ row ∈ program.defs.val, exprCost row.2 ≤ Usize.max)
    (bodyNames : ∀ row ∈ program.defs.val, CallsFit row.2)
    (defNames : ∀ row ∈ program.defs.val, (nameBytes row.1).length ≤ Usize.max)
    (definitionFits : ∀ row ∈ program.defs.val, ExprFits row.2) (queryFits : ExprFits query)
    (tapeRoom : 1 + nodesOf program.defs.val + requiredNodes query ≤ Usize.max)
    (arenaRoom : GraphSortLowering.sourceWork program.sorts.val + arenaOf program.defs.val +
      arenaNeeded query ≤ Usize.max) :
    ∃ names : Option Nat → Sym, Function.Injective names ∧
      (∀ code spelling, created.symbol code = .ok (some spelling) →
        names (some code.val) = decodeName spelling) ∧
      Nonempty (NativePreparedColumns.ColumnsAt (rawSorts program) names created.engine.sorts) := by
  obtain ⟨_, compiled, prepared, sorted, started, _, _, names, injective, reads, ordered⟩ :=
    admitted_start execution queryRoom queryNames bodyRoom bodyNames defNames definitionFits queryFits tapeRoom arenaRoom
  refine ⟨names, injective, ?_, ?_⟩
  · intro code spelling returned
    rw [rwlog_engine.Query.symbol_readout, started.captures.1] at returned
    have issued := Result.ok_injective returned
    apply reads
    rw [List.getElem?_map, issued, Option.map_some]
  · rw [started.captures.2]
    exact NativePreparedColumns.prepare_columns compiled budget sorted injective (rawSorts program) ordered

/-- A healthy startup publishes no rows at any table address. -/
theorem initial_rows {created : rwlog_engine.Query}
    (opened : rwlog_engine.OpenStartup created.engine) (slot : Usize) :
    NativeObservation.tableRows created slot = [] := by
  obtain ⟨table, tables, initial⟩ := opened.table
  unfold NativeObservation.tableRows
  rw [tables]
  cases slot.val <;> simp [initial.rows]

theorem initial_root_empty {created : rwlog_engine.Query}
    (opened : rwlog_engine.OpenStartup created.engine) (M : Interp) (names : Nat → Sym) :
    NativeObservation.rootDenotation M names created = ∅ := by
  rw [NativeObservation.rootDenotation_at_table M names opened.root]
  funext σ
  change (∃ row ∈ NativeObservation.tableRows created 0#usize,
    NativeObservation.answerDenotation M names created row σ) = False
  simp [initial_rows opened]

/-- The keyed observation of a fresh query is empty at every demand. -/
theorem initial_demands_empty {created : rwlog_engine.Query} (opened : rwlog_engine.OpenStartup created.engine)
    (M : Interp) (names : Nat → Sym) (demand : NativeDirectory.Demand) :
    NativeDirectory.demandDenotation M names created demand = ∅ := by
  funext σ
  change (∃ slot, NativeDirectory.lookup demand created.engine.table_ids = some slot ∧
    ∃ row ∈ NativeObservation.tableRows created slot,
      NativeObservation.answerDenotation M names created row σ) = False
  simp [initial_rows opened]

end RwLogVerified.NativeSourceStartup
