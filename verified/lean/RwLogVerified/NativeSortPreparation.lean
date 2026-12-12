import RwlogValidation.Funs
import RwlogEngine.Entry
import RwLogVerified.Runtime.Guard
import RwLogVerified.Runtime.Sorts.PreparedProjection
import RwLogVerified.Runtime.Sorts.SortInput

open Aeneas Aeneas.Std Result alloc.vec

noncomputable section

namespace RwLogVerified.NativeSortPreparation

abbrev Column := rwlog_sorts.sort_mutual_automata.DeclarationColumn

/-- An accepting bit is absent from a prepared member column. -/
def emptyColumn (member : Vec Bool) : Bool := decide (true ∉ member.val)

private theorem empty_column_spec (member : Vec Bool) :
    rwlog.rwlog_sorts.guard.column_empty member.deref ⦃ flag => flag = emptyColumn member ⦄ := by
  have same : rwlog.rwlog_sorts.guard.column_empty member.deref =
      _root_.rwlog_sorts.guard.column_empty member.deref := rfl
  rw [same]
  apply WP.spec_mono (Runtime.Guard.column_empty_spec member.deref)
  intro flag exactFlag
  apply Bool.eq_iff_iff.mpr
  rw [exactFlag]
  simp only [emptyColumn, decide_eq_true_eq, Vec.deref, Slice.from_val]
  constructor
  · intro empty present
    obtain ⟨slot, read⟩ := List.getElem?_of_mem present
    exact empty slot (List.getElem?_eq_some_iff.mp read).1 read
  · intro absent slot within read
    exact absent (List.mem_of_getElem? read)

private abbrev ScanState := Slice Column × Vec (Vec Bool) × Vec Bool × Usize

private def MembersAt (original : Slice Column) (state : ScanState) : Prop :=
  let (columns, members, empty, index) := state
  columns.val.length = original.val.length ∧
    members.val.length = index.val ∧
    index.val ≤ columns.val.length ∧
    members.val ++ (columns.val.drop index.val).map (fun column : Column => column.member) = original.val.map (fun column : Column => column.member) ∧
    empty.val = members.val.map emptyColumn

private theorem take_members_loop_spec (columns : Slice Column) :
    rwlog.validation.take_members_loop columns (Vec.new _) (Vec.new _) 0#usize ⦃ out =>
      out.2.1.val = columns.val.map (fun column : Column => column.member) ∧ out.2.2.val = out.2.1.val.map emptyColumn ⦄ := by
  unfold rwlog.validation.take_members_loop
  apply loop.spec_decr_nat (fun state : ScanState => state.1.val.length - state.2.2.2.val)
    (MembersAt columns)
  · rintro ⟨remaining, members, empty, index⟩ ⟨length, counted, bounded, retained, flags⟩
    unfold rwlog.validation.take_members_loop.body
    dsimp only
    split
    · have inside : index.val < remaining.val.length := by scalar_tac
      have memberRoom : members.val.length < Usize.max := by rw [counted]; exact inside.trans_le remaining.property
      have emptyRoom : empty.val.length < Usize.max := by simpa only [flags, List.length_map] using memberRoom
      step with Slice.index_mut_usize_spec remaining index inside as ⟨column, write, read, writes⟩
      step with empty_column_spec column.member as ⟨isEmpty, flag⟩
      step with Vec.push_spec empty isEmpty emptyRoom as ⟨nextEmpty, appendedFlag⟩
      step with Vec.push_spec members column.member memberRoom as ⟨nextMembers, appendedMember⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨nextIndex, advanced⟩
      have next : nextIndex.val = index.val + 1 := by scalar_tac
      have sameLength : (write { column with member := Vec.new Bool }).val.length =
          remaining.val.length := by simp [writes, Slice.set_val_eq]
      have kept : (write { column with member := Vec.new Bool }).val.drop nextIndex.val =
          remaining.val.drop nextIndex.val := by
        rw [writes, Slice.set_val_eq, List.drop_set_of_lt (by omega)]
      have consumed : remaining.val.drop index.val = column :: remaining.val.drop nextIndex.val := by
        rw [List.drop_eq_getElem_cons inside, ← read, next]
      refine ⟨⟨sameLength.trans length, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [appendedMember, List.length_append, List.length_singleton, counted, next]
      · omega
      · rw [appendedMember, kept, List.append_assoc, List.singleton_append, ← List.map_cons, ← consumed]
        exact retained
      · rw [appendedFlag, appendedMember, List.map_append, List.map_singleton, flags, flag]
      · omega
    · rename_i done
      have atEnd : index.val = remaining.val.length := by scalar_tac
      refine (WP.spec_ok _).mpr ⟨?_, flags⟩
      simpa [atEnd] using retained
  · simp [MembersAt, Vec.new]

/-- The actual startup table retains exactly the checked certificate's
membership columns and stores their exact empty flags in the same order. -/
theorem take_members_spec (columns : Slice Column) :
    rwlog.validation.take_members columns ⦃ out =>
      out.1.1.val = columns.val.map (fun column : Column => column.member) ∧ out.1.2.val = out.1.1.val.map emptyColumn ⦄ := by
  unfold rwlog.validation.take_members
  simp only [Vec.with_capacity]
  apply WP.spec_bind (take_members_loop_spec columns)
  intro out exactRows
  rcases out with ⟨_, _, _⟩
  exact (WP.spec_ok _).mpr exactRows

open rwlog.validation
open rwlog_engine (returnedBind)

private theorem accepted {A B E : Type} {value : core.result.Result A E}
    {body : core.ops.control_flow.ControlFlow (core.result.Result Never E) A → Result (core.result.Result B E)}
    {out : B} (returned : Std.bind (core.result.Result.Insts.CoreOpsTry.branch value) body = .ok (.Ok out))
    (refused : ∀ error, body (.Break (.Err error)) ≠ .ok (.Ok out)) :
    ∃ ready, value = .Ok ready ∧ body (.Continue ready) = .ok (.Ok out) := by
  cases value with
  | Ok ready =>
    exact ⟨ready, rfl, by simpa [core.result.Result.Insts.CoreOpsTry.branch] using returned⟩
  | Err error =>
    exact (refused error (by simpa [core.result.Result.Insts.CoreOpsTry.branch] using returned)).elim

private theorem shapes_width {I : Type} (table : ReachableTable I) :
    ReachableTable.shapes table ⦃ shapes => shapes.val.length = table.states.val.length ⦄ := by
  unfold ReachableTable.shapes ReachableTable.shapes_loop
  apply loop.spec_decr_nat (fun (state : Vec rwlog_sorts.sort_automata.Shape × Usize) =>
      table.states.val.length - state.2.val)
    (fun state => state.1.val.length = state.2.val ∧ state.2.val ≤ table.states.val.length)
  · rintro ⟨output, index⟩ ⟨counted, within⟩
    unfold ReachableTable.shapes_loop.body
    dsimp only
    split
    · have inside : index.val < table.states.val.length := by scalar_tac
      have room : output.val.length < Usize.max := by rw [counted]; exact inside.trans_le table.states.property
      step with Vec.index_usize_spec table.states index inside as ⟨row, _⟩
      step with Vec.push_spec output ⟨row.root, row.arity⟩ room as ⟨updated, grows⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, advanced⟩
      all_goals
        have nextIndex : next.val = index.val + 1 := by scalar_tac
        have newLength : updated.val.length = index.val + 1 := by simp [grows, counted]
        omega
    · have endIndex : index.val = table.states.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (counted.trans endIndex)
  · simp [Vec.with_capacity, Vec.new]

private theorem first_present {T : Type} (values : Vec T) (entry : T)
    (returned : Vec.index (core.slice.index.SliceIndexUsizeSlice T) values 0#usize = .ok entry) :
    values.val ≠ [] := by
  intro absent
  change Vec.index_usize values 0#usize = .ok entry at returned
  simp [Vec.index_usize, absent] at returned

/-- A returned prepared sort table with declarations retains the columns of
the exact certificate accepted on the actual encoded source. -/
theorem checked_members_of_success {M C I : Type} (namesMap : ValidationMap M U32)
    (constructors : ConstructorSet C) (stateMap : ValidationMap I SortState)
    (declarations : Slice (Usize × rwlog_native_graph.rwlog_sorts.sort_input.SortDef))
    (symbolCount : Usize) (disequality : Option Usize) (budget : ValidationBudget)
    {prepared : PreparedSorts M} (nonempty : declarations.val ≠ [])
    (returned : prepare_sorts_on namesMap constructors stateMap declarations symbolCount disequality budget =
      .ok (.Ok prepared)) :
    ∃ source initialWork certificate limits,
      SortSource.encode_with namesMap constructors declarations symbolCount budget.max_sort_work =
        .ok (.Ok source, initialWork) ∧
      rwlog_sorts.sort_wellformed.check_prepared source.declarations.deref certificate limits =
        .ok (.Ok true) ∧
      prepared.members.val = certificate.states.columns.val.map (fun column : Column => column.member) ∧
      prepared.empty.val = prepared.members.val.map emptyColumn ∧
      prepared.names = source.first_name ∧ prepared.applications.deref = certificate.states.applications ∧
      prepared.width.val = certificate.states.shapes.val.length ∧ source.declarations.val ≠ [] := by
  unfold prepare_sorts_on at returned
  have haveSorts : core.slice.Slice.is_empty declarations = .ok false := by
    simp [core.slice.Slice.is_empty, Slice.length, nonempty]
  simp only [haveSorts, Std.bind_ok, Bool.false_eq_true, ite_false] at returned
  obtain ⟨⟨encoded, initialWork⟩, encodedAt, afterEncode⟩ := returnedBind returned
  change Std.bind (core.result.Result.Insts.CoreOpsTry.branch encoded) _ = _ at afterEncode
  obtain ⟨source, acceptedSource, discover⟩ := accepted afterEncode (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from])
  rw [acceptedSource] at encodedAt
  change Std.bind (ReachableTable.discover stateMap namesMap source budget.max_sort_states initialWork) _ = _ at discover
  obtain ⟨⟨built, remaining⟩, _, afterDiscover⟩ := returnedBind discover
  change Std.bind (core.result.Result.Insts.CoreOpsTry.branch built) _ = _ at afterDiscover
  obtain ⟨table, _, sized⟩ := accepted afterDiscover (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from])
  change Std.bind (charge_sort_check source table.states.len table.shells.len remaining) _ = _ at sized
  obtain ⟨⟨charged, _⟩, _, checkedBudget⟩ := returnedBind sized
  change Std.bind (core.result.Result.Insts.CoreOpsTry.branch charged) _ = _ at checkedBudget
  obtain ⟨⟨sweeps, triples⟩, _, retained⟩ := accepted checkedBudget (by
    intro error
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from])
  change Std.bind (tracked_symbols source.roots.deref) _ = _ at retained
  obtain ⟨symbols, _, shapes⟩ := returnedBind retained
  obtain ⟨shapes, builtShapes, ordered⟩ := returnedBind shapes
  have width := shapes_width table
  rw [builtShapes, WP.spec_ok] at width
  have shapeWidth : table.states.val.length = shapes.deref.val.length := by
    simpa only [Vec.deref, Slice.from_val] using width.symm
  obtain ⟨ordered, _, applications⟩ := returnedBind ordered
  obtain ⟨applications, _, columns⟩ := returnedBind applications
  obtain ⟨⟨columns, defaults⟩, _, anchor⟩ := returnedBind columns
  obtain ⟨anchor, anchorRead, firstColumn⟩ := returnedBind anchor
  have hasDeclarations : source.declarations.val ≠ [] := first_present source.declarations anchor anchorRead
  obtain ⟨firstColumn, _, automaton⟩ := returnedBind firstColumn
  obtain ⟨automaton, _, synthesize⟩ := returnedBind automaton
  cases automaton with
  | Err error => cases error <;> simp at synthesize
  | Ok machine =>
    obtain ⟨witnessResult, _, certify⟩ := returnedBind synthesize
    cases witnessResult with
    | Err error => cases error <;> simp at certify
    | Ok witnesses =>
      obtain ⟨acceptedFlag, checker, attach⟩ := returnedBind certify
      cases acceptedFlag with
      | Err error =>
        cases error with
        | SortCertificate cause =>
          obtain ⟨_, _, rejected⟩ := returnedBind attach
          simp at rejected
        | Cardinality cause => simp at attach
        | Capacity => simp at attach
      | Ok flag =>
        cases flag
        case false => simp at attach
        case true =>
          obtain ⟨roots, _, readMembers⟩ := returnedBind attach
          simp only [lift, Vec.deref_mut, Std.bind_ok] at readMembers
          change Std.bind (take_members columns.slice) _ = _ at readMembers
          obtain ⟨⟨⟨members, empty⟩, updated⟩, read, packed⟩ := returnedBind readMembers
          have payload := take_members_spec columns.slice
          rw [read, WP.spec_ok] at payload
          have sameValues : columns.slice.val = columns.deref.val := by
            simp only [Vec.deref, Slice.from_val, Vec.val]
          have exactMembers := payload.1.trans (congrArg (List.map fun column : Column => column.member) sameValues)
          cases core.result.Result.Ok.inj (Result.ok_injective packed)
          exact ⟨source, initialWork, _, _, encodedAt, checker, exactMembers, payload.2,
            rfl, rfl, shapeWidth, hasDeclarations⟩

open Runtime.Sorts

/-- A successful native preparation supplies the exact source-sort membership
model once the admitted encoded declarations are read in the source namespace. -/
theorem membership_of_success {M C I : Type} (namesMap : ValidationMap M U32)
    (constructors : ConstructorSet C) (stateMap : ValidationMap I SortState)
    (declarations : Slice (Usize × rwlog_native_graph.rwlog_sorts.sort_input.SortDef))
    (symbolCount : Usize) (disequality : Option Usize) (budget : ValidationBudget)
    {prepared : PreparedSorts M} (nonempty : declarations.val ≠ [])
    (returned : prepare_sorts_on namesMap constructors stateMap declarations symbolCount disequality budget =
      .ok (.Ok prepared)) {names : Option Nat → RwLog.Sym} (injective : Function.Injective names)
    (sorts : RwLog.Sorts) (sortName : Usize → RwLog.Name)
    (faithful : ∀ source remaining, SortSource.encode_with namesMap constructors declarations symbolCount
      budget.max_sort_work = .ok (.Ok source, remaining) → SortDecision.SortsAt names source.declarations.deref sorts) :
    sorts.WellFormed ∧
      ∃ model : Projection.MembershipAt sorts sortName prepared.members.deref prepared.width.val,
        ∃ source remaining, SortSource.encode_with namesMap constructors declarations symbolCount
          budget.max_sort_work = .ok (.Ok source, remaining) ∧
          model.selected = PreparedProjection.Selected names source.declarations.deref sortName := by
  obtain ⟨source, remaining, certificate, limits, encoded, checked, columns, _, _, _, width, hasDeclarations⟩ :=
    checked_members_of_success namesMap constructors stateMap declarations symbolCount disequality budget nonempty returned
  have denotation := faithful source remaining encoded
  have verified := SortWellFormedNative.check_prepared_spec injective source.declarations.deref certificate
    limits sorts denotation
  rw [checked, WP.spec_ok] at verified
  have ⟨certificateAt, inhabited⟩ := verified.2 rfl (by
    simpa only [Vec.deref, Slice.from_val] using hasDeclarations)
  have witnessWidth : certificate.states.shapes.val.length = certificate.states.accepting.val.length := by
    obtain ⟨_, table, _⟩ := certificateAt
    exact table.width
  obtain ⟨model, selected⟩ := PreparedProjection.membership_of_certificate injective source.declarations.deref
    certificate limits sorts denotation certificateAt inhabited sortName prepared.members.deref
    prepared.width.val (by simpa only [Vec.deref, Slice.from_val] using columns) (width.trans witnessWidth)
  exact ⟨verified.1.mp rfl, model, source, remaining, encoded, selected⟩

private abbrev sourceNames := rwlog.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap
  core.cmp.EqU32 rwlog.U32.Insts.CoreHashHash

private abbrev sourceConstructors :=
  rwlog.alloc.collections.btree.set.BTreeSetU32Global.Insts.RwlogValidationConstructorSet

private abbrev reachableStates := rwlog.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap
  SortState.Insts.CoreCmpEq SortState.Insts.CoreHashHash

private theorem lookup_total (key : U32) (entries : List (U32 × Usize)) :
    StdStorage.lookup (core.borrow.Borrow.Blanket U32) core.cmp.EqU32 key entries ⦃ _ => True ⦄ := by
  induction entries with
  | nil => simp [StdStorage.lookup, WP.spec_ok]
  | cons row tail ih =>
    obtain ⟨stored, slot⟩ := row
    simp only [StdStorage.lookup, core.borrow.Borrow.Blanket.borrow, core.cmp.EqU32, core.cmp.PartialEqU32,
      liftFun2, bind_ok]
    split <;> simp_all [WP.spec_ok]

private theorem insert_total (key : U32) (value : Usize) (entries : List (U32 × Usize)) :
    StdStorage.insert core.cmp.EqU32 key value entries ⦃ _ => True ⦄ := by
  induction entries with
  | nil => simp [StdStorage.insert, WP.spec_ok]
  | cons row tail ih =>
    obtain ⟨stored, slot⟩ := row
    simp only [StdStorage.insert, core.cmp.EqU32, core.cmp.PartialEqU32, liftFun2, bind_ok]
    split
    · simp [WP.spec_ok]
    · apply WP.spec_bind ih
      rintro ⟨_, _⟩ _
      simp [WP.spec_ok]

private theorem ascending_total (symbol : U32) (known : List U32) :
    StdStorage.insertAscending core.cmp.OrdU32 symbol known ⦃ _ => True ⦄ := by
  induction known with
  | nil => simp [StdStorage.insertAscending, WP.spec_ok]
  | cons head tail ih =>
    simp only [StdStorage.insertAscending, core.cmp.OrdU32, liftFun2, bind_ok]
    split
    · simp [WP.spec_ok]
    · simp [WP.spec_ok]
    · apply WP.spec_bind ih
      rintro ⟨_, _⟩ _
      simp [WP.spec_ok]

open SourceIndex.Insts.Rwlog_sortsSort_inputInputObserver in
private theorem declaration_total (state : SourceIndex (List (U32 × Usize)) (List U32))
    (key : U32) (position : Usize) :
    declaration sourceNames sourceConstructors state key position ⦃ _ => True ⦄ := by
  unfold declaration
  have read : sourceNames.lookup state.first_name key ⦃ _ => True ⦄ := by
    change (Std.bind (StdStorage.lookup (core.borrow.Borrow.Blanket U32) core.cmp.EqU32 key state.first_name) _) ⦃ _ => True ⦄
    apply WP.spec_bind (lookup_total key state.first_name)
    intro _ _
    simp [WP.spec_ok, core.option.OptionShared0T.copied]
  apply WP.spec_bind read
  intro old _
  dsimp only
  split
  · have writes : sourceNames.write state.first_name key position ⦃ _ => True ⦄ := by
      change (Std.bind (StdStorage.insert core.cmp.EqU32 key position state.first_name) _) ⦃ _ => True ⦄
      apply WP.spec_bind (insert_total key position state.first_name)
      rintro ⟨_, _⟩ _
      simp [WP.spec_ok]
    apply WP.spec_bind writes
    intro next _
    simp [WP.spec_ok]
  · simp [WP.spec_ok]

open SourceIndex.Insts.Rwlog_sortsSort_inputInputObserver in
private theorem constructor_total (state : SourceIndex (List (U32 × Usize)) (List U32))
    (key : U32) :
    constructor sourceNames sourceConstructors state key ⦃ _ => True ⦄ := by
  unfold constructor
  change (Std.bind (Std.bind (StdStorage.insertAscending core.cmp.OrdU32 key state.roots) _) _) ⦃ _ => True ⦄
  apply WP.spec_bind
  · apply WP.spec_bind (ascending_total key state.roots)
    rintro ⟨_, _⟩ _
    exact (WP.spec_ok _).mpr trivial
  · intro _ _
    exact (WP.spec_ok _).mpr trivial

open rwlog.rwlog_sorts.sort_input (checkedView checkedObserver)

abbrev CompiledDeclaration := Usize × rwlog_native_graph.rwlog_sorts.sort_input.SortDef

/-- Decode one compiled declaration using the native arena's symbol names. -/
def compiledDeclaration (names : Option Nat → RwLog.Sym) (row : CompiledDeclaration) :
    RwLog.Name × RwLog.SortDef :=
  SortInput.planDeclaration names (row.1, ⟨row.2.cases, row.2.rest⟩)

private theorem observer_source_exact :
    SortInput.CorrectObserver (checkedObserver (SourceIndex.Insts.Rwlog_sortsSort_inputInputObserver
      sourceNames sourceConstructors)) (fun _ => True) := by
  constructor
  · intro state key position _
    exact declaration_total state key position
  · intro state key _
    exact constructor_total state key

private theorem checked_encode_spec (names : Option Nat → RwLog.Sym)
    (declarations : Slice CompiledDeclaration) (symbolCount work : Usize)
    (index : SourceIndex (List (U32 × Usize)) (List U32)) :
    rwlog.rwlog_sorts.sort_input.encode (SourceIndex.Insts.Rwlog_sortsSort_inputInputObserver
      sourceNames sourceConstructors) index declarations symbolCount work ⦃ out =>
      match out.1 with
      | .Ok input => SortDecision.SortsAt names input.declarations.deref
          (declarations.val.map (compiledDeclaration names))
      | .Err _ => True ⦄ := by
  unfold rwlog.rwlog_sorts.sort_input.encode
  apply WP.spec_bind (SortInput.encode_spec observer_source_exact index trivial names
    (checkedView declarations) symbolCount work)
  rintro ⟨encoded, next, left⟩ ⟨_, faithful⟩
  cases encoded with
  | Err refusal => cases refusal <;> exact (WP.spec_ok _).mpr trivial
  | Ok input =>
    refine (WP.spec_ok _).mpr ?_
    simp only [checkedView, Slice.from_val, List.map_map] at faithful
    exact faithful.1

/-- A successful call to the Rust startup encoder returns the ordered
compiled sort declarations in the arena's symbol interpretation. -/
theorem encoded_source_exact (names : Option Nat → RwLog.Sym)
    (declarations : Slice CompiledDeclaration) (symbolCount work : Usize)
    {source : SortSource (List (U32 × Usize))} {remaining : Usize}
    (returned : SortSource.encode_with sourceNames sourceConstructors declarations symbolCount work =
      .ok (.Ok source, remaining)) :
    SortDecision.SortsAt names source.declarations.deref
      (declarations.val.map (compiledDeclaration names)) := by
  unfold SortSource.encode_with at returned
  obtain ⟨namesIndex, _, afterNames⟩ := returnedBind returned
  obtain ⟨constructorsIndex, _, afterConstructors⟩ := returnedBind afterNames
  obtain ⟨⟨encoded, next, left⟩, actual, finish⟩ := returnedBind afterConstructors
  have exactInput := checked_encode_spec names declarations symbolCount work
    ⟨namesIndex, constructorsIndex⟩
  rw [actual, WP.spec_ok] at exactInput
  cases encoded with
  | Err refusal => cases refusal <;> simp at finish
  | Ok input =>
    obtain ⟨roots, _, packed⟩ := returnedBind finish
    cases Result.ok_injective packed
    exact exactInput

/-- The actual startup wrapper checks the sort declarations and arena in
its compiled plan. Successful membership reads use its prepared table. -/
theorem prepare_sorts_membership (plan : rwlog_native_graph.plan.Plan) (budget : ValidationBudget)
    {prepared : PreparedSorts (List (U32 × Usize))} (nonempty : plan.sorts.val ≠ [])
    (returned : prepare_sorts plan budget = .ok (.Ok prepared))
    {names : Option Nat → RwLog.Sym} (injective : Function.Injective names)
    (sorts : RwLog.Sorts) (sortName : Usize → RwLog.Name)
    (ordered : plan.sorts.val.map (compiledDeclaration names) = sorts) :
    sorts.WellFormed ∧
      ∃ model : Projection.MembershipAt sorts sortName prepared.members.deref prepared.width.val,
        ∃ source remaining, SortSource.encode_with sourceNames sourceConstructors plan.sorts.deref
          plan.arena.symbols.len budget.max_sort_work = .ok (.Ok source, remaining) ∧
          model.selected = PreparedProjection.Selected names source.declarations.deref sortName := by
  unfold prepare_sorts at returned
  simp only [rwlog_native_graph.plan.Plan.sort_declarations, rwlog_native_graph.plan.Plan.impl.arena,
    rwlog_native_graph.arena.Arena.symbol_count, Std.bind_ok] at returned
  obtain ⟨disequality, _, checked⟩ := returnedBind returned
  exact membership_of_success sourceNames sourceConstructors reachableStates plan.sorts.deref
    plan.arena.symbols.len disequality budget (by simpa only [Vec.deref, Slice.from_val] using nonempty)
    checked injective sorts sortName (fun source remaining encoded => by
      rw [← ordered]
      simpa only [Vec.deref, Slice.from_val] using
        encoded_source_exact names plan.sorts.deref plan.arena.symbols.len budget.max_sort_work encoded)

end RwLogVerified.NativeSortPreparation
