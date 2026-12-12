import RwLogVerified.GraphNativeAdapter
import RwLogVerified.NativeCompilerStorage
import RwLogVerified.NativePlanBridge

open Aeneas Aeneas.Std Result alloc.vec rwlog_native_graph RwLog

namespace RwLogVerified.NativeCompilerModel

open GraphAdapterState ArenaInterning
open NativeCompilerStorage (find)
open NativeValidationEntry (nameBytes nameBytes_injective)

set_option allowUnsafeReducibility true in
attribute [local reducible] Str

/-- Maximum occupied cells of any actual compiler vector or map. -/
def footprint (state : plan.Compiler) : Nat :=
  max state.arena.nodes.val.length (max state.arena.widths.val.length (max state.arena.ids.entries.val.length
    (max state.arena.symbols.val.length (max state.arena.symbol_ids.entries.val.length
      (max state.definitions.entries.val.length (max state.locals.entries.val.length
        (max state.join_slots.entries.val.length state.span_ports.entries.val.length)))))))

private theorem all_room (state : plan.Compiler) (room : footprint state < Usize.max) :
    state.arena.nodes.val.length < Usize.max ∧ state.arena.widths.val.length < Usize.max ∧
    state.arena.ids.entries.val.length < Usize.max ∧ state.arena.symbols.val.length < Usize.max ∧
    state.arena.symbol_ids.entries.val.length < Usize.max ∧ state.definitions.entries.val.length < Usize.max ∧
    state.locals.entries.val.length < Usize.max ∧ state.join_slots.entries.val.length < Usize.max ∧
    state.span_ports.entries.val.length < Usize.max := by
  simpa only [footprint, max_lt_iff] using room

/-- The interpretation of an actual borrowed spelling is uniquely determined
    by its UTF-8 bytes. Stored spellings carry an exact source witness. -/
noncomputable def decodeName (bytes : Str) : Name := by
  classical
  exact if witness : ∃ sourceName, bytes.val = nameBytes sourceName then Classical.choose witness else ""

theorem decodeName_exact {bytes : Str} {spelling : Name} (encoded : bytes.val = nameBytes spelling) :
    decodeName bytes = spelling := by
  classical
  have witness : ∃ sourceName, bytes.val = nameBytes sourceName := ⟨spelling, encoded⟩
  unfold decodeName
  rw [dite_eq_left witness]
  exact nameBytes_injective ((Classical.choose_spec witness).symm.trans encoded)

private def queryName (index : native_storage.Index Str Usize) (spelling : Name) : Option Usize :=
  if fits : (nameBytes spelling).length ≤ Usize.max then find index (Slice.from (nameBytes spelling) fits) else none

private theorem queryName_bytes {index : native_storage.Index Str Usize} {bytes : Str} {spelling : Name}
    (encoded : bytes.val = nameBytes spelling) : queryName index spelling = find index bytes := by
  have fits : (nameBytes spelling).length ≤ Usize.max := encoded ▸ Slice.length_ineq bytes
  unfold queryName
  rw [dite_eq_left fits]
  congr 1
  apply Slice.ext
  rw [Slice.from_val, encoded]

private def queryLocal (index : native_storage.Index Usize Usize) (key : Nat) : Option Usize :=
  if fits : key ≤ Usize.max then find index (Usize.ofNatCore key (by scalar_tac)) else none

private theorem queryLocal_id (index : native_storage.Index Usize Usize) (key : Usize) :
    queryLocal index key.val = find index key := by
  unfold queryLocal
  have fits : key.val ≤ Usize.max := by scalar_tac
  rw [dite_eq_left fits]
  congr 1

/-- The bounded proof model reads the native compiler's actual storage fields. -/
noncomputable def model : StorageModel plan.Compiler where
  nodes state := state.arena.nodes.val
  spellings state := state.arena.symbols.val.map decodeName
  nodeIndex state := find state.arena.ids
  symbolIndex state := queryName state.arena.symbol_ids
  localIndex state := queryLocal state.locals
  localSize state := state.locals.entries.val.length
  directory state := find state.definitions
  footprint := footprint
  validNames state := ∀ bytes ∈ state.arena.symbols.val, ∃ sourceName, bytes.val = nameBytes sourceName

private theorem sameArena {old new : plan.Compiler} (same : new.arena = old.arena) : model.SameArena old new := by
  simp [StorageModel.SameArena, model, same]

private theorem entry_law (state : plan.Compiler) (key fallback : Usize)
    (room : model.footprint state < Usize.max) :
    NativeCompilerStorage.compilerStorage.local_entry state key fallback ⦃ out =>
      out.1 = (model.localIndex state key.val).getD fallback ∧
      FirstWrite (model.localIndex state) (model.localIndex out.2) key.val fallback ∧
      model.localSize out.2 = model.localSize state + (if (model.localIndex state key.val).isSome then 0 else 1) ∧
      model.SameArena state out.2 ∧ model.directory out.2 = model.directory state ∧
      model.footprint out.2 ≤ model.footprint state + 1 ⦄ := by
  obtain ⟨slots, ran, length, reads⟩ := NativeCompilerStorage.local_entry state key fallback
    (all_room state room).2.2.2.2.2.2.1
  rw [ran, WP.spec_ok]
  have growth : footprint {state with locals := slots} ≤ footprint state + 1 := by
    have envelope := Nat.le_refl (footprint state)
    simp only [footprint, max_le_iff] at envelope ⊢
    split at length <;> omega
  refine ⟨?_, ?_, ?_, sameArena rfl, rfl, growth⟩
  · simp only [model, queryLocal_id]
  · unfold FirstWrite
    dsimp only [model]
    constructor
    · rw [queryLocal_id, queryLocal_id, reads, ite_eq_left rfl]
      cases find state.locals key <;> rfl
    · intro query distinct
      unfold queryLocal
      split
      · rw [reads, ite_eq_right]
        intro same
        exact distinct (by simpa using (congrArg (fun value : Usize => value.val) same).symm)
      · rfl
  · simpa only [model, queryLocal_id] using length

private theorem reset_law (state : plan.Compiler) :
    NativeCompilerStorage.compilerStorage.new_locals state ⦃ out =>
      model.localSize out = 0 ∧ model.localIndex out = (fun _ => none) ∧
      model.SameArena state out ∧ model.directory out = model.directory state ∧ model.footprint out ≤ model.footprint state ⦄ := by
  rw [NativeCompilerStorage.new_locals, WP.spec_ok]
  refine ⟨rfl, ?_, sameArena rfl, rfl, ?_⟩
  · funext key
    change queryLocal ⟨Vec.new _⟩ key = none
    unfold queryLocal
    split <;> rfl
  · change footprint {state with locals := ⟨Vec.new _⟩} ≤ footprint state
    have envelope := Nat.le_refl (footprint state)
    have empty : (Vec.new (Usize × Usize)).val.length = 0 := rfl
    simp only [footprint, max_le_iff, empty] at envelope ⊢
    omega

private theorem directory_law (state : plan.Compiler) (declaration : String) (address : Usize)
    (room : model.footprint state < Usize.max) :
    NativeCompilerStorage.compilerStorage.record_first state declaration address ⦃ out =>
      FirstWrite (model.directory state) (model.directory out) declaration address ∧
      model.SameArena state out ∧ model.footprint out ≤ model.footprint state + 1 ⦄ := by
  obtain ⟨roots, ran, length, reads⟩ := NativeCompilerStorage.record_first state declaration address
    (all_room state room).2.2.2.2.2.1
  rw [ran, WP.spec_ok]
  refine ⟨?_, sameArena rfl, ?_⟩
  · unfold FirstWrite
    dsimp only [model]
    exact ⟨(reads declaration).trans (by simp), fun query distinct => (reads query).trans (by simp [Ne.symm distinct])⟩
  · change footprint {state with definitions := roots} ≤ footprint state + 1
    have envelope := Nat.le_refl (footprint state)
    simp only [footprint, max_le_iff] at envelope ⊢
    split at length <;> omega

private theorem span_law (state : plan.Compiler) (pc left right : Usize) (room : model.footprint state < Usize.max) :
    NativeCompilerStorage.compilerStorage.note_ports state pc left right ⦃ out =>
      model.SameArena state out ∧ model.directory out = model.directory state ∧
      model.footprint out ≤ model.footprint state + 1 ⦄ := by
  obtain ⟨ports, ran, length, _⟩ := NativeCompilerStorage.note_ports state pc left right
    (all_room state room).2.2.2.2.2.2.2.2
  rw [ran, WP.spec_ok]
  refine ⟨sameArena rfl, rfl, ?_⟩
  change footprint {state with span_ports := ports} ≤ footprint state + 1
  have envelope := Nat.le_refl (footprint state)
  simp only [footprint, max_le_iff] at envelope ⊢
  omega

private theorem join_law (state : plan.Compiler) (pc slot : Usize) (room : model.footprint state < Usize.max) :
    NativeCompilerStorage.compilerStorage.note_boundary state pc slot ⦃ out =>
      model.SameArena state out ∧ model.directory out = model.directory state ∧
      model.footprint out ≤ model.footprint state + 1 ⦄ := by
  obtain ⟨joins, ran, length, _⟩ := NativeCompilerStorage.note_boundary state pc slot
    (all_room state room).2.2.2.2.2.2.2.1
  rw [ran, WP.spec_ok]
  refine ⟨sameArena rfl, rfl, ?_⟩
  change footprint {state with join_slots := joins} ≤ footprint state + 1
  have envelope := Nat.le_refl (footprint state)
  simp only [footprint, max_le_iff] at envelope ⊢
  omega

private theorem node_law (state : plan.Compiler) (requested : Node)
    (valid : model.ArenaAt state) (children : ChildrenBefore requested (model.nodes state).length)
    (room : model.footprint state < Usize.max) :
    NativeCompilerStorage.compilerStorage.intern_node state requested ⦃ out => NodeWritten model state requested out ⦄ := by
  change plan.Compiler.Insts.Rwlog_graphAdapterStorage.intern_node state requested ⦃ _ ⦄
  unfold plan.Compiler.Insts.Rwlog_graphAdapterStorage.intern_node
  have indexed : IndexAt id state.arena.nodes.val (find state.arena.ids) := valid.1
  cases cached : find state.arena.ids requested with
  | some id =>
    have present : state.arena.nodes.val[id.val]? = some requested := by
      simpa using (indexed requested id).mp cached
    have older := (List.getElem?_eq_some_iff.mp present).1
    have neq : id ≠ state.arena.nodes.len := by
      intro eq
      rw [eq, Vec.len_val] at older
      exact Nat.lt_irrefl _ older
    rw [NativeGraph.intern_existing state.arena requested id cached neq, bind_ok]
    change WP.spec (ok (id, state)) _
    rw [WP.spec_ok]
    exact ⟨valid, present, ⟨[], by simp⟩, by simp, rfl, ⟨rfl, rfl⟩, rfl, by simp⟩
  | none =>
    obtain ⟨width, ranWidth⟩ := NativeCompilerStorage.scope_width_return state.arena.widths.deref requested
    have fits := all_room state room
    have bounds : NativeCompilerStorage.ChildrenAdmitted state.arena.nodes requested := by
      cases requested <;> exact children
    step with NativeCompilerStorage.intern_fresh_node state.arena requested width cached fits.1 fits.2.2.1
      fits.2.1 bounds ranWidth
      as ⟨id, after, address, nodes, widths, spellings, nameIds, indexSize, readAt⟩
    have written : MapWrite (find state.arena.ids) (find after.ids) requested id :=
      ⟨(readAt requested).trans (by simp), fun other different =>
        (readAt other).trans (by simp [Ne.symm different])⟩
    have nextIndex : IndexAt _root_.id after.nodes.val (find after.ids) := by
      rw [nodes]
      exact indexed.first cached address written
    have ordered : Ranked after.nodes.val := by
      rw [nodes]
      exact Ranked.append valid.2.2.1 _ children
    have afterAt : model.ArenaAt {state with arena := after} := by
      refine ⟨nextIndex, ?_, ordered, ?_⟩
      · simpa only [model, spellings, nameIds] using valid.2.1
      · simpa only [model, spellings] using valid.2.2.2
    have present : after.nodes.val[id.val]? = some requested := by
      rw [nodes, address, List.getElem?_concat_length]
    have growth : footprint {state with arena := after} ≤ footprint state + 1 := by
      have envelope := Nat.le_refl (footprint state)
      simp only [footprint, max_le_iff, nodes, widths, spellings, nameIds, List.length_append, List.length_cons,
        List.length_nil] at envelope ⊢
      omega
    exact ⟨afterAt, present, ⟨[requested], nodes.symm⟩, by simp [model, nodes],
      by simp [model, spellings], ⟨rfl, rfl⟩, rfl, growth⟩

private theorem queryName_update {old new : native_storage.Index Str Usize} {bytes : Str}
    {spelling : Name} {code : Usize} (encoded : bytes.val = nameBytes spelling)
    (changed : ∀ key, find new key = if bytes = key then some code else find old key)
    (query : Name) : queryName new query = if spelling = query then some code else queryName old query := by
  by_cases fits : (nameBytes query).length ≤ Usize.max
  · unfold queryName
    rw [dite_eq_left fits, dite_eq_left fits, changed]
    have same : bytes = Slice.from (nameBytes query) fits ↔ spelling = query := by
      constructor
      · intro eq
        apply nameBytes_injective
        simpa only [encoded, Slice.from_val] using congrArg Slice.val eq
      · rintro rfl
        apply Slice.ext
        rw [encoded, Slice.from_val]
    simp only [same]
  · unfold queryName
    rw [dite_eq_right fits, dite_eq_right fits, ite_eq_right]
    intro same
    subst query
    exact fits (encoded ▸ Slice.length_ineq bytes)

private theorem name_law (state : plan.Compiler) (spelling : Name) (valid : model.ArenaAt state)
    (byteRoom : (nameBytes spelling).length ≤ Usize.max) (room : model.footprint state < Usize.max) :
    NativeCompilerStorage.compilerStorage.intern_name state spelling ⦃ out => NameWritten model state spelling out ⦄ := by
  change plan.Compiler.Insts.Rwlog_graphAdapterStorage.intern_name state spelling ⦃ _ ⦄
  unfold plan.Compiler.Insts.Rwlog_graphAdapterStorage.intern_name
  step with NativeCompilerStorage.text_view spelling byteRoom as ⟨bytes, encoded⟩
  have relation : queryName state.arena.symbol_ids spelling = find state.arena.symbol_ids bytes := queryName_bytes encoded
  have indexed : IndexAt id (state.arena.symbols.val.map decodeName) (queryName state.arena.symbol_ids) := valid.2.1
  cases cached : find state.arena.symbol_ids bytes with
  | some id =>
    have stored : (model.spellings state)[id.val]? = some spelling := by
      simpa only [model, Option.map_id, id_eq] using (indexed spelling id).mp (relation.trans cached)
    rw [NativeGraph.intern_symbol_existing state.arena bytes id cached, bind_ok]
    change WP.spec (ok (id, state)) _
    rw [WP.spec_ok]
    exact ⟨valid, stored, ⟨[], by simp⟩, by simp, rfl, ⟨rfl, rfl⟩, rfl, by simp⟩
  | none =>
    have fits := all_room state room
    have known := NativeGraph.intern_symbol_new state.arena bytes cached fits.2.2.2.1 fits.2.2.2.2.1
    have bounded := NativeCompilerStorage.fresh_symbol_index_size state.arena bytes cached fits.2.2.2.1 fits.2.2.2.2.1
    have result := WP.spec_and known bounded
    step with result as ⟨id, after, address, appended, nodes, widths, ids, rawUpdate, indexSize⟩
    have updates := queryName_update encoded rawUpdate
    have addedName : decodeName bytes = spelling := decodeName_exact encoded
    have spellings : after.symbols.val.map decodeName = state.arena.symbols.val.map decodeName ++ [spelling] := by
      simp only [appended, List.map_append, List.map_cons, List.map_nil, addedName]
    have wrote : MapWrite (queryName state.arena.symbol_ids) (queryName after.symbol_ids) spelling id :=
      ⟨(updates spelling).trans (by simp), fun other different =>
        (updates other).trans (by simp [Ne.symm different])⟩
    have nextIndex : IndexAt _root_.id (after.symbols.val.map decodeName) (queryName after.symbol_ids) := by
      rw [spellings]
      exact indexed.first (relation.trans cached) (by simpa only [List.length_map] using address) wrote
    have present : (after.symbols.val.map decodeName)[id.val]? = some spelling := by
      simpa only [Option.map_id, id_eq] using (nextIndex spelling id).mp wrote.1
    have afterAt : model.ArenaAt {state with arena := after} := by
      refine ⟨?_, nextIndex, ?_, ?_⟩
      · simpa only [model, nodes, ids] using valid.1
      · simpa only [model, nodes] using valid.2.2.1
      · intro raw seen
        change raw ∈ after.symbols.val at seen
        rw [appended] at seen
        rcases List.mem_append.mp seen with earlier | fresh
        · exact valid.2.2.2 raw earlier
        · obtain rfl := List.mem_singleton.mp fresh
          exact ⟨spelling, encoded⟩
    have growth : footprint {state with arena := after} ≤ footprint state + 1 := by
      have envelope := Nat.le_refl (footprint state)
      simp only [footprint, max_le_iff, appended, nodes, widths, ids, List.length_append, List.length_cons,
        List.length_nil] at envelope ⊢
      omega
    exact ⟨afterAt, present, ⟨[spelling], spellings.symm⟩, by simp [model, spellings], congrArg Vec.val nodes,
      ⟨rfl, rfl⟩, rfl, growth⟩

/-- The actual standard Rust storage adapter satisfies every bounded lowering
    operation required by the canonical native program driver. -/
theorem correctStorage : CorrectStorage plan.Compiler.Insts.Rwlog_graphAdapterStorage model where
  size state := by rw [NativeCompilerStorage.local_size, WP.spec_ok]; exact Vec.len_val _
  entry := entry_law
  reset := reset_law
  lookup state declaration := by rw [NativeCompilerStorage.named_root, WP.spec_ok]; rfl
  remember := directory_law
  node := node_law
  symbol := name_law
  ports := span_law
  boundary := join_law

private theorem source_term (raw : source.SourceTerm) :
    GraphTermLowering.sourcePattern (fun key => key.val) raw = NativeValidationEntry.term raw := by
  induction raw with
  | Var _ | Sym _ => rfl
  | App x y lhs rhs => simp [GraphTermLowering.sourcePattern, NativeValidationEntry.term, lhs, rhs]

private theorem source_expr (raw : source.Expr) :
    GraphExprDriver.decodeExpr raw = NativeValidationEntry.decodeExpr raw := by
  induction raw with
  | Zero | Call _ => rfl
  | Span span => simp [GraphExprDriver.decodeExpr, NativeValidationEntry.decodeExpr,
      GraphSpanDriver.decodeSpan, NativeValidationEntry.decodeSpan, source_term]
  | Or x y lhs rhs | And x y lhs rhs | Seq x y lhs rhs =>
    simp [GraphExprDriver.decodeExpr, NativeValidationEntry.decodeExpr, lhs, rhs]
  | Conv x child => simp [GraphExprDriver.decodeExpr, NativeValidationEntry.decodeExpr, child]

private theorem source_defs (definitions : List (Name × source.Expr)) (sorts : Sorts) :
    (⟨GraphProgramDriver.decodeDefs definitions, sorts⟩ : Program) = NativeValidationEntry.decodeProgram definitions sorts := by
  unfold GraphProgramDriver.decodeDefs NativeValidationEntry.decodeProgram
  simp only [source_expr]

private theorem find_first (entries : List (Name × Usize)) (spelling : Name) :
    native_storage.Model.lookup spelling entries = entries.lookup spelling := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨prior, pc⟩
    by_cases same : prior = spelling
    · subst prior
      simp [native_storage.Model.lookup]
    · have distinct : (spelling == prior) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simp [native_storage.Model.lookup, List.lookup_cons, same, distinct, ih]

private theorem body_read (entries : List (Name × Usize)) (spelling : Name) :
    ((entries.map (fun row => (row.1, row.2.val))).lookup spelling).getD 0 =
      (entries.lookup spelling |>.getD 0#usize).val := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨prior, pc⟩
    cases eq : spelling == prior <;> simp only [List.map_cons, List.lookup_cons, eq, Option.getD_some, ih]

private theorem source_plan_eq {program : source.SourceProgram} {query : source.Expr} {result : plan.Plan}
    (frame : NativePlanBridge.CompileFrame program query result) (roots : GraphSpanDriver.Roots)
    (known : DirectoryAt roots (model.directory frame.lowered.store)) (term : Usize → Pat) (sorts : Sorts) :
    frame.sourcePlan term sorts = GraphProgramDriver.decodePlan frame.sourceTape frame.sourceRoot roots term sorts := by
  unfold NativePlanBridge.CompileFrame.sourcePlan GraphProgramDriver.decodePlan
  congr 1
  funext declaration
  change (((frame.lowered.store.definitions.entries.val.map (fun row => (row.1, row.2.val))).lookup
    declaration).getD 0) = (((roots.map (fun row => (row.1, row.2.val))).lookup declaration).getD 0)
  rw [body_read, body_read, ← find_first]
  exact congrArg (fun result : Option Usize => (result.getD 0#usize).val) (known declaration)

open GraphProgramDriver GraphExprDriver

/-- An admitted actual compiler run has the scoped source relation on its final
    tape and arena. Bounds are on physical stores and source traversal, while
    the input arena is the one produced by this run's earlier sort lowering. -/
theorem sourceAt_of_admitted_frame {program : source.SourceProgram} {query : source.Expr} {result : plan.Plan}
    (frame : NativePlanBridge.CompileFrame program query result) (sorts : Sorts)
    (initialArena : model.ArenaAt (NativePlanBridge.loweringInput frame.sortedArena).store)
    (definitionFits : ∀ pair ∈ program.defs.val, ExprFits pair.2) (queryFits : ExprFits query)
    (room : 1 + nodesOf program.defs.val + requiredNodes query ≤ Usize.max)
    (arenaRoom : footprint (NativePlanBridge.loweringInput frame.sortedArena).store + arenaOf program.defs.val +
      arenaNeeded query ≤ Usize.max) :
    (frame.finalPlan (NativePlanBridge.readTerm decodeName result.arena) sorts).SourceAt
      (NativeValidationEntry.decodeProgram program.defs.val sorts) (NativeValidationEntry.decodeExpr query) := by
  have initial : model.WrappedValid [] (NativePlanBridge.loweringInput frame.sortedArena) :=
    ⟨initialArena, fun _ => rfl⟩
  have runSpec := GraphNativeAdapter.compile_with_storage_spec _ model correctStorage
    (NativePlanBridge.loweringInput frame.sortedArena) frame.definitions program.defs.val query
    frame.orderedDefinitions initial definitionFits queryFits room arenaRoom
  rw [frame.core] at runSpec
  obtain ⟨roots, valid, _, _, _, _, _, _, semantic⟩ := (WP.spec_ok _).mp runSpec
  let term := NativePlanBridge.readTerm decodeName result.arena
  have reads : GraphSpanDriver.DecodesTerms model.WrappedRep frame.lowered term := by
    intro address pattern known
    exact NativePlanBridge.readTerm_exact (frame.pattern_kept decodeName known)
  have exactSource := semantic term reads sorts
  rw [source_defs, source_expr] at exactSource
  apply frame.sourceAt term term sorts (by intros; rfl)
  rw [source_plan_eq frame roots valid.2 term sorts]
  exact exactSource

end RwLogVerified.NativeCompilerModel
