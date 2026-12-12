import RwLogVerified.NativeSortPreparation
import RwLogVerified.NativeObservation
import RwlogEngine.Start

open Aeneas Aeneas.Std Result alloc.vec RwLog

noncomputable section

namespace RwLogVerified.NativePreparedColumns

open Runtime.Sorts RwLogAnswers
open NativeSortPreparation (compiledDeclaration encoded_source_exact prepare_sorts_membership
  prepare_sorts_first_names sort_column_first)

private abbrev nameMap :=
  rwlog.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap
    core.cmp.EqU32 rwlog.U32.Insts.CoreHashHash

/-- Read a checked membership column's spelling from the corresponding source declaration. -/
def columnName (source : Sorts) (names : Option Nat → Sym) (column : Usize) : Name :=
  ((source[column.val]?).map Prod.fst).getD (names none)

/-- The membership model's columns are addressed by the actual native sort lookup. -/
structure ColumnsAt (source : Sorts) (names : Option Nat → Sym) (prepared : rwlog_engine.NativeSorts) where
  membership : Projection.MembershipAt source (columnName source names) prepared.members.deref prepared.width.val
  selects : ∀ symbol column,
    rwlog.validation.PreparedSorts.sort_column nameMap prepared symbol = .ok (some column) →
      membership.selected column ∧ columnName source names column = names (some symbol.val)

private theorem checked_spelling {source : Sorts} {names : Option Nat → Sym}
    {declarations : Vec rwlog_sorts.sort_decision.Declaration}
    (aligned : SortDecision.SortsAt names declarations.deref source) {column : Usize} {key : U32}
    (first : SortAutomataNative.FirstAt declarations.val (fun row => row.name = key) column)
    (inside : column.val < declarations.val.length) :
    columnName source names column = SortDecision.symbol names key := by
  have atColumn : declarations.val[column.val]? = some declarations.val[column.val] :=
    List.getElem?_eq_getElem inside
  have nameHere := first.matched inside
  change declarations.deref.val.map (SortDecision.decodeDeclaration names) = source at aligned
  rw [← aligned]
  simp [columnName, List.getElem?_map, Vec.deref, Slice.from_val, atColumn, SortDecision.decodeDeclaration, nameHere]

/-- The name lookup and membership bits refer to the same accepted encoder output. -/
private theorem prepare_columns_nonempty (plan : rwlog_native_graph.plan.Plan) (budget : rwlog.validation.ValidationBudget)
    {prepared : rwlog_engine.NativeSorts} (nonempty : plan.sorts.val ≠ [])
    (returned : rwlog.validation.prepare_sorts plan budget = .ok (.Ok prepared))
    {names : Option Nat → Sym} (injective : Function.Injective names) (source : Sorts)
    (ordered : plan.sorts.val.map (compiledDeclaration names) = source) :
    Nonempty (ColumnsAt source names prepared) := by
  obtain ⟨_, model, encoded, remaining, actual, selects⟩ :=
    prepare_sorts_membership plan budget nonempty returned injective source (columnName source names) ordered
  obtain ⟨indexed, _, created, knownNames⟩ := prepare_sorts_first_names plan budget nonempty returned
  have sameSource : indexed = encoded :=
    core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective (created.symm.trans actual)))
  subst indexed
  have faithful : SortDecision.SortsAt names encoded.declarations.deref source := by
    rw [← ordered]
    simpa only [Vec.deref, Slice.from_val] using
      encoded_source_exact names plan.sorts.deref plan.arena.symbols.len budget.max_sort_work actual
  refine ⟨⟨model, ?_⟩⟩
  intro symbol column stored
  obtain ⟨key, code, first, inside⟩ := sort_column_first prepared encoded.declarations symbol column knownNames stored
  have spelling := checked_spelling faithful first inside
  refine ⟨?_, ?_⟩
  · rw [selects]
    exact ⟨key, by simpa only [Vec.deref, Slice.from_val] using first,
      by simpa only [Vec.deref, Slice.from_val] using inside, spelling⟩
  · simpa [SortDecision.symbol, code] using spelling

private theorem prepare_empty (plan : rwlog_native_graph.plan.Plan) (budget : rwlog.validation.ValidationBudget)
    {prepared : rwlog_engine.NativeSorts} (noSorts : plan.sorts.val = [])
    (returned : rwlog.validation.prepare_sorts plan budget = .ok (.Ok prepared)) :
    prepared.names = [] ∧ prepared.width.val = 1 := by
  unfold rwlog.validation.prepare_sorts at returned
  simp only [rwlog_native_graph.plan.Plan.sort_declarations, rwlog_native_graph.plan.Plan.impl.arena,
    rwlog_native_graph.arena.Arena.symbol_count, Std.bind_ok] at returned
  obtain ⟨disequality, _, checked⟩ := rwlog_engine.returnedBind returned
  unfold rwlog.validation.prepare_sorts_on at checked
  have empty : core.slice.Slice.is_empty plan.sorts.deref = .ok true := by
    simp [core.slice.Slice.is_empty, Slice.length, Vec.deref, Slice.from_val, noSorts]
  simp only [empty, Std.bind_ok, ite_true] at checked
  obtain ⟨emptyTable, exactEmpty, table⟩ := rwlog_engine.returnedBind checked
  have same := core.result.Result.Ok.inj (Result.ok_injective table)
  subst emptyTable
  unfold rwlog.validation.PreparedSorts.impl.empty at exactEmpty
  have fresh : nameMap.empty = .ok [] := rfl
  erw [fresh, Std.bind_ok] at exactEmpty
  obtain ⟨_, _, packed⟩ := rwlog_engine.returnedBind exactEmpty
  cases Result.ok_injective packed
  exact ⟨rfl, rfl⟩

/-- The startup membership witness and the actual name lookup share the
checked source rows. An empty source has one state and selects no columns. -/
theorem prepare_columns (plan : rwlog_native_graph.plan.Plan) (budget : rwlog.validation.ValidationBudget)
    {prepared : rwlog_engine.NativeSorts} (returned : rwlog.validation.prepare_sorts plan budget = .ok (.Ok prepared))
    {names : Option Nat → Sym} (injective : Function.Injective names) (source : Sorts)
    (ordered : plan.sorts.val.map (compiledDeclaration names) = source) :
    Nonempty (ColumnsAt source names prepared) := by
  by_cases noSorts : plan.sorts.val = []
  · have ⟨emptyNames, singleState⟩ := prepare_empty plan budget noSorts returned
    refine ⟨⟨⟨fun _ => 0, fun _ => by simp [singleState], ?_, fun _ => False, ?_⟩, ?_⟩⟩
    · intro state inside
      refine ⟨.sym (names none), ?_⟩
      rw [singleState] at inside
      omega
    · intro _ impossible
      exact impossible.elim
    · intro symbol column lookup
      have noColumns : NativeSortPreparation.FirstNamesAt prepared.names [] := by
        rw [emptyNames]
        intro _
        rfl
      have ⟨_, _, _, inside⟩ := sort_column_first prepared (Vec.new _) symbol column noColumns lookup
      simp [Vec.new] at inside
  · exact prepare_columns_nonempty plan budget noSorts returned injective source ordered

/-- The guarded runtime's concrete column read has the prepared source meaning. -/
theorem ColumnsAt.reads {source : Sorts} {names : Option Nat → Sym}
    {prepared : rwlog_engine.NativeSorts} (exact : ColumnsAt source names prepared)
    (symbol column : Usize) (member : Vec Bool)
    (selected : rwlog.validation.PreparedSorts.sort_column nameMap prepared symbol = .ok (some column))
    (observed : prepared.members.val[column.val]? = some member) :
    Runtime.Guard.Reads source (names (some symbol.val)) member.deref exact.membership.run := by
  obtain ⟨eligible, spelling⟩ := exact.selects symbol column selected
  intro term
  have exactBit := exact.membership.exactBit column eligible term
  rw [spelling] at exactBit
  simpa only [Vec.deref, Slice.from_val, observed, Option.bind_some] using exactBit

open Runtime.Term (TermAt UnaryLocalAt slice_get_list deref_list)
open NativeObservation (termSlice termSlice_values termNode)
open RuntimeRowArena (decode decode_eq)
open rwlog_engine (returnedBind)

abbrev recognize := rwlog_engine.row_constraints.GuardDecoder.Insts.Rwlog_sortsProjectionUnaryGuard

private theorem unary_link (arena : rwlog_native_graph.arena.Arena) (term : Usize) :
    rwlog_engine.rwlog_term.view.unary_local arena.nodes.deref term =
      rwlog_term.view.unary_local (termSlice arena) term := by
  simp only [rwlog_engine.rwlog_term.view.unary_local, rwlog_term.view.unary_local,
    slice_get_list, Std.bind_ok, deref_list, termSlice_values, List.getElem?_map]
  cases stored : arena.nodes.val[term.val]? with
  | none => simp
  | some node =>
    cases node with
    | Var slot => simp [termNode]
    | Sym symbol => simp [termNode]
    | App function argument =>
      simp only [Option.map_some, termNode]
      cases head : arena.nodes.val[function.val]? <;> cases arg : arena.nodes.val[argument.val]? <;>
        try solve | simp_all
      rename_i first second
      cases first <;> cases second <;> simp_all [termNode]

/-- The actual projection decoder records both the local argument and the
successful name lookup on the same prepared table. -/
theorem recognized_unary (prepared : rwlog_engine.NativeSorts) (arena : rwlog_native_graph.arena.Arena)
    (term slot column : Usize) (returned : recognize.decode ⟨prepared, arena⟩ term = .ok (some (slot, column))) :
    ∃ symbol, UnaryLocalAt (termSlice arena) term symbol slot ∧
      rwlog.validation.PreparedSorts.sort_column nameMap prepared symbol = .ok (some column) := by
  change rwlog_engine.row_constraints.GuardDecoder.Insts.Rwlog_sortsProjectionUnaryGuard.decode _ term = _ at returned
  unfold rwlog_engine.row_constraints.GuardDecoder.Insts.Rwlog_sortsProjectionUnaryGuard.decode at returned
  simp only [rwlog_native_graph.arena.Arena.impl.nodes, Std.bind_ok] at returned
  obtain ⟨seen, actual, readName⟩ := returnedBind returned
  cases seen with
  | none => simp [rwlog_engine.core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      rwlog_engine.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at readName
  | some pair =>
    obtain ⟨symbol, foundSlot⟩ := pair
    simp only [rwlog_engine.core.option.Option.Insts.CoreOpsTry_traitTry.branch, Std.bind_ok] at readName
    obtain ⟨entry, readColumn, complete⟩ := returnedBind readName
    cases entry with
    | none => simp [rwlog_engine.core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual] at complete
    | some foundColumn =>
      change Std.bind (.ok (.Continue foundColumn : core.ops.control_flow.ControlFlow (Option Never) Usize)) _ = _ at complete
      rw [Std.bind_ok] at complete
      have same : (foundSlot, foundColumn) = (slot, column) :=
        Option.some.inj (Result.ok_injective complete)
      cases same
      have remembered := Runtime.Term.unary_local_spec (termSlice arena) term
      rw [← unary_link arena term, actual, WP.spec_ok] at remembered
      exact ⟨symbol, (remembered symbol _).mp rfl, readColumn⟩

private theorem recognized_bound {nodes : Slice Runtime.Term.Node} {names : Nat → Sym} {width : Nat}
    {term symbol slot : Usize} {pattern : Pat} (decoded : TermAt nodes names width ⟨term, 0#usize⟩ pattern)
    (observed : UnaryLocalAt nodes term symbol slot) : slot.val < width := by
  obtain ⟨function, argument, stored, _, readLocal⟩ := observed
  cases decoded with
  | var root => simp [Runtime.Term.HeadAt, stored] at root
  | sym root => simp [Runtime.Term.HeadAt, stored] at root
  | app root left right =>
    obtain ⟨read, _, offset, _, _⟩ := root
    obtain ⟨_, equalArg⟩ := rwlog_term.view.Node.App.inj (Option.some.inj (read.symm.trans stored))
    cases right with
    | var rightRoot =>
      obtain ⟨raw, readRaw, shift, bounded⟩ := rightRoot
      rw [equalArg, readLocal] at readRaw
      have same := rwlog_term.view.Node.Var.inj (Option.some.inj readRaw)
      subst raw
      have zero : (0#usize : Usize).val = 0 := rfl
      simp only [offset, zero, Nat.zero_add] at shift
      omega
    | sym rightRoot => simp [Runtime.Term.HeadAt, equalArg, readLocal] at rightRoot
    | app rightRoot _ _ => simp [Runtime.Term.HeadAt, equalArg, readLocal] at rightRoot

/-- A guard accepted by the real projection decoder both selects a checked
column and denotes that column's source membership test on the same local. -/
theorem ColumnsAt.recognizes {source : Sorts} {names : Option Nat → Sym}
    {prepared : rwlog_engine.NativeSorts} (exact : ColumnsAt source names prepared)
    (arena : rwlog_native_graph.arena.Arena) (width : Nat) (term slot column : Usize)
    (returned : recognize.decode ⟨prepared, arena⟩ term = .ok (some (slot, column)))
    {pattern : Pat} (decoded : TermAt (termSlice arena) (fun code => names (some code)) width
      ⟨term, 0#usize⟩ pattern) :
    exact.membership.selected column ∧ pattern = SortProjection.term (slot.val, columnName source names column) := by
  obtain ⟨symbol, observed, readColumn⟩ := recognized_unary prepared arena term slot column returned
  obtain ⟨selected, spelling⟩ := exact.selects symbol column readColumn
  have shape := Runtime.Term.unary_local_term decoded observed (recognized_bound decoded observed)
  exact ⟨selected, by simpa [SortProjection.term, spelling] using shape⟩

end RwLogVerified.NativePreparedColumns
