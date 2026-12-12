import RwLogVerified.NativePlanBridge

open Aeneas Aeneas.Std Result ControlFlow rwlog_native_graph alloc.vec

namespace RwLogVerified.NativeBlankPlan

def program : source.SourceProgram := ⟨Vec.new _, Vec.new _⟩

private def singleton {T : Type} (item : T) : Vec T := Vec.from [item] (by scalar_tac)

private theorem fixed {T : Type} (operation : Result T) (desired : T)
    (exactResult : operation ⦃ out => out = desired ⦄) : operation = .ok desired := by
  cases operation <;> simp_all

private theorem push_empty {T : Type} (item : T) : (Vec.new T).push item = .ok (singleton item) := by
  apply fixed
  apply WP.spec_mono (Vec.push_spec (Vec.new T) item (by
    have one := (singleton item).property
    change 0 < Usize.max
    change 1 ≤ Usize.max at one
    omega))
  intro value appended
  exact Vec.ext _ _ appended

private theorem first_add : ((0#usize) + 1#usize : Result Usize) = .ok (1#usize) := by
  apply fixed
  apply WP.spec_mono (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  intro result computed
  exact UScalar.eq_of_val_eq computed

private theorem first_sub : ((1#usize) - 1#usize : Result Usize) = .ok (0#usize) := by rfl

private def blankIndex (K V : Type) : native_storage.Index K V := ⟨Vec.new _⟩

private def baseArena : arena.Arena := ⟨Vec.new _, Vec.new _, blankIndex _ _, Vec.new _, blankIndex _ _⟩

private def compiler : plan.Compiler := ⟨baseArena, blankIndex _ _, blankIndex _ _, blankIndex _ _, blankIndex _ _⟩

private def tape : Vec plan.Instruction := singleton .Empty

def plan : plan.Plan := {
  nodes := tape
  root := 0#usize
  arena := baseArena
  sorts := Vec.new _
  join_slots := blankIndex _ _
  mandatory := singleton none
  constructor_empty := singleton true
  slots := singleton demand.Slots.EMPTY
  completion_probes := Vec.new _
  completion_ports := Vec.new _
}

private theorem loop_done {A B : Type} (body : A → Result (ControlFlow A B)) (initial : A) (answer : B)
    (doneNow : body initial = .ok (.done answer)) : loop body initial = .ok answer := by
  rw [loop, doneNow, bind_ok]

private theorem loop_next {A B : Type} (body : A → Result (ControlFlow A B)) (initial next : A) (answer : B)
    (continued : body initial = .ok (.cont next)) (finished : loop body next = .ok answer) :
    loop body initial = .ok answer := by
  rw [loop, continued, bind_ok]
  exact finished

private def vacant (T : Type) : lowering.Stack T := ⟨Vec.new _, 0#usize⟩
private def loaded {T : Type} (value : T) : lowering.Stack T := ⟨singleton (some value), 1#usize⟩
private def spent (T : Type) : lowering.Stack T := ⟨singleton none, 0#usize⟩

private theorem stack_load {T : Type} (value : T) : lowering.stack_push (vacant T) value = .ok (loaded value) := by
  have zeroLen : (Vec.new (Option T)).len = 0#usize := rfl
  simp only [lowering.stack_push, vacant, loaded, zeroLen, ite_true, push_empty, bind_ok, first_add]

private theorem stack_spend {T : Type} (value : T) :
    lowering.stack_pop (loaded value) = .ok (some value, spent T) := by
  have different : (1#usize) ≠ 0#usize := by decide
  have read : (singleton (some value))[0]? = some (some value) := rfl
  simp only [lowering.stack_pop, loaded, spent, different, ite_false, first_sub, bind_ok,
    Vec.index_mut_slice_index, Vec.index_mut_usize, Vec.index_usize]
  change (do
    let (o, write) ← Aeneas.Std.bind (match (singleton (some value))[0]? with
      | none => Result.fail .arrayOutOfBounds
      | some found => ok found) (fun o => ok (o, (singleton (some value)).set 0#usize))
    ok ((o, {slots := write none, used := 0#usize}) : Option T × lowering.Stack T)) = _
  simp only [bind_tc_eq, read, bind_ok]
  rfl

private theorem stack_empty {T : Type} (slots : Vec (Option T)) :
    lowering.stack_pop ⟨slots, 0#usize⟩ = .ok (none, ⟨slots, 0#usize⟩) := by simp [lowering.stack_pop]

private abbrev adapterAt := (⟨compiler⟩ : adapter.Adapter plan.Compiler)
private abbrev emptyTape : driver.Tape := ⟨tape, Vec.new _⟩
private abbrev graphDriver := adapter.Adapter.Insts.Rwlog_graphDriverPlanAdapter
  plan.Compiler.Insts.Rwlog_graphAdapterStorage

private theorem root_loop : driver.compile_expression_loop graphDriver
    (loaded (.Visit .Zero 0#usize 1#usize)) adapterAt emptyTape (vacant Usize) =
      .ok (adapterAt, emptyTape, loaded 0#usize) := by
  unfold driver.compile_expression_loop
  apply loop_next (next := (spent lowering.ExprJob, adapterAt, emptyTape, loaded 0#usize))
  · simp [driver.compile_expression_loop.body, stack_spend, lowering.schedule_expr, lowering.EMPTY, stack_load]
  · apply loop_done
    simp [driver.compile_expression_loop.body, spent, stack_empty]

private theorem root_lowered : driver.compile_expression graphDriver adapterAt emptyTape .Zero =
    .ok (0#usize, adapterAt, emptyTape) := by
  unfold driver.compile_expression
  change (do
    let jobs ← lowering.stack_push (vacant lowering.ExprJob) (.Visit .Zero 0#usize 1#usize)
    let (state, edges, results) ← driver.compile_expression_loop graphDriver jobs adapterAt emptyTape (vacant Usize)
    let (root, _) ← lowering.stack_pop results
    let id ← core.option.Option.expect root (toStr "compiled expression")
    ok (id, state, edges)) = _
  simp only [bind_tc_eq, stack_load, bind_ok, root_loop, stack_spend, core.option.Option.expect, Result.ofOption]


private theorem singleton_len {T : Type} (item : T) : (singleton item).len = 1#usize := rfl
private theorem singleton_slice_len {T : Type} (item : T) : (singleton item).deref.len = 1#usize := rfl
private theorem singleton_read {T : Type} (item : T) :
    (singleton item).deref.index_usize 0#usize = .ok item := rfl
private theorem empty_len {T : Type} : (Vec.new T).len = 0#usize := rfl
private theorem empty_slice_len {T : Type} : (Vec.new T).deref.len = 0#usize := rfl
private theorem zero_one : (0#usize) < 1#usize := by decide

private theorem no_calls : plan.has_named_calls tape.deref = .ok false := by
  unfold plan.has_named_calls plan.has_named_calls_loop
  apply loop_next (next := 1#usize)
  · simp only [plan.has_named_calls_loop.body, tape, singleton_slice_len, zero_one, ite_true, singleton_read,
      bind_ok, first_add]
  · apply loop_done
    simp only [plan.has_named_calls_loop.body, tape, singleton_slice_len, lt_irrefl, ite_false]

private theorem no_cut : open_calls.build tape.deref = .ok none := by
  have scan : open_calls.build_loop0 tape.deref (Vec.new _) false 0#usize =
      .ok (singleton ⟨false, false, true⟩, false) := by
    unfold open_calls.build_loop0
    apply loop_next (next := (singleton ⟨false, false, true⟩, false, 1#usize))
    · simp only [open_calls.build_loop0.body, tape, singleton_slice_len, zero_one, ite_true, singleton_read,
        bind_ok, open_calls.candidate, open_calls.shape, push_empty, first_add, Bool.false_or]
    · apply loop_done
      simp only [open_calls.build_loop0.body, tape, singleton_slice_len, lt_irrefl, ite_false]
  simp only [open_calls.build, Vec.with_capacity, scan, bind_ok]
  rfl

private abbrev noTermNodes : Slice rwlog_native_graph.rwlog_term.view.Node := (Vec.new _).deref

private theorem no_term_slots : plan.term_slots noTermNodes = .ok (Vec.new _) := by
  unfold plan.term_slots plan.term_slots_loop
  apply loop_done
  simp only [plan.term_slots_loop.body, empty_slice_len, lt_irrefl, ite_false, Vec.with_capacity]

private theorem empty_mandatory_pass (blind : Option (Slice (Option demand.GroundKey))) :
    plan.mandatory_pass noTermNodes tape.deref (Vec.new demand.Slots).deref blind = .ok (singleton none) := by
  unfold plan.mandatory_pass plan.mandatory_pass_loop
  apply loop_next (next := (singleton none, 1#usize))
  · simp only [plan.mandatory_pass_loop.body, tape, singleton_slice_len, zero_one, ite_true, singleton_read,
      bind_ok, plan.mandatory_instruction, Vec.with_capacity, push_empty, first_add]
  · apply loop_done
    simp only [plan.mandatory_pass_loop.body, tape, singleton_slice_len, lt_irrefl, ite_false]

private theorem empty_metadata : plan.source_metadata noTermNodes tape.deref = .ok (Vec.new _, singleton none) := by
  simp only [plan.source_metadata, no_term_slots, bind_ok, plan.mandatory_metadata, empty_mandatory_pass]

private theorem empty_heads {I : Type} (dictionary : constructors.ConstructorIndex I) (index : I) :
    constructors.pattern_heads dictionary noTermNodes index = .ok (Vec.new _, index) := by
  unfold constructors.pattern_heads constructors.pattern_heads_loop
  apply loop_done
  simp only [constructors.pattern_heads_loop.body, empty_slice_len, lt_irrefl, ite_false, Vec.with_capacity]

private theorem empty_bounds (previous : Option (Slice (Option constructors.Bounds))) :
    constructors.pass tape.deref (Vec.new constructors.PatternHead).deref previous = .ok (singleton none) := by
  unfold constructors.pass constructors.pass_loop
  apply loop_next (next := (previous, singleton none, 1#usize))
  · simp only [constructors.pass_loop.body, tape, singleton_slice_len, zero_one, ite_true,
      constructors.read_instruction, singleton_read, bind_ok, Vec.with_capacity, push_empty, first_add]
    rfl
  · apply loop_done
    simp only [constructors.pass_loop.body, tape, singleton_slice_len, lt_irrefl, ite_false]

private theorem empty_heads_flag : constructors.empty_from_heads_loop (singleton none) (Vec.new _) 0#usize =
    .ok (singleton true) := by
  unfold constructors.empty_from_heads_loop
  apply loop_next (next := (singleton true, 1#usize))
  · simp only [constructors.empty_from_heads_loop.body, singleton_len, zero_one, ite_true,
      constructors.read_bounds, singleton_read, bind_ok, push_empty, first_add]
  · apply loop_done
    simp only [constructors.empty_from_heads_loop.body, singleton_len, lt_irrefl, ite_false]

private theorem constructor_flag : constructors.empty_nodes noTermNodes tape.deref = .ok (singleton true) := by
  have flags : constructors.empty_from_heads (Vec.new constructors.PatternHead).deref tape.deref =
      .ok (singleton true) := by
    simp only [constructors.empty_from_heads, empty_bounds, bind_ok, Vec.with_capacity, empty_heads_flag]
  let catalog : constructors.ConstructorMap := ⟨blankIndex _ _, Vec.new _⟩
  have computed : constructors.empty_indexed constructors.ConstructorMap.Insts.Rwlog_graphConstructorsConstructorIndex
      noTermNodes tape.deref catalog = .ok (singleton true, catalog) := by
    unfold constructors.empty_indexed
    rw [empty_heads, bind_ok]
    change Aeneas.Std.bind (constructors.empty_from_heads (Vec.new constructors.PatternHead).deref tape.deref) _ = _
    rw [flags, bind_ok]
  unfold constructors.empty_nodes
  simp only [native_storage.Index.new, native_storage.Model.new, bind_ok]
  change Aeneas.Std.bind
    (constructors.empty_indexed constructors.ConstructorMap.Insts.Rwlog_graphConstructorsConstructorIndex
      noTermNodes tape.deref catalog) _ = _
  rw [computed, bind_ok]
  rfl

private theorem empty_slots : plan.node_slots tape.deref (Vec.new demand.Slots).deref (blankIndex _ _) =
    .ok (singleton demand.Slots.EMPTY) := by
  unfold plan.node_slots plan.node_slots_loop
  apply loop_next (next := (singleton demand.Slots.EMPTY, 1#usize))
  · simp only [plan.node_slots_loop.body, tape, singleton_slice_len, zero_one, ite_true, plan.instruction_at,
      singleton_read, bind_ok, Vec.with_capacity, push_empty, first_add]
  · apply loop_done
    simp only [plan.node_slots_loop.body, tape, singleton_slice_len, lt_irrefl, ite_false]

private theorem initial_arena : arena.Arena.new = .ok baseArena := by
  simp only [arena.Arena.new, native_storage.Index.new, native_storage.Model.new, bind_ok, baseArena, blankIndex]

private theorem no_sort_declarations : sort_lowering.lower_sorts arena.Arena.Insts.Rwlog_graphSort_loweringSymbolSink
    baseArena program.sorts.deref = .ok (Vec.new _, baseArena) := by
  unfold sort_lowering.lower_sorts sort_lowering.lower_sorts_loop
  apply loop_done
  simp only [sort_lowering.lower_sorts_loop.body, program, empty_slice_len, lt_irrefl, ite_false]

private abbrev defs : Vec (Option (String × source.Expr)) := Vec.new _

private theorem no_defs : plan.Plan.compile_loop program.defs defs 0#usize = .ok defs := by
  unfold plan.Plan.compile_loop
  apply loop_done
  simp only [plan.Plan.compile_loop.body, program, empty_len, lt_irrefl, ite_false]

private theorem no_bodies : driver.compile_program_loop graphDriver adapterAt defs.deref emptyTape 0#usize =
    .ok (adapterAt, defs.deref, emptyTape) := by
  unfold driver.compile_program_loop
  apply loop_done
  simp only [driver.compile_program_loop.body, empty_slice_len, lt_irrefl, ite_false]

private theorem no_calls_to_patch : lowering.patch_calls graphDriver.loweringDefinitionLookupInst tape
    (Vec.new lowering.CallFixup).deref adapterAt = .ok (true, tape) := by
  unfold lowering.patch_calls lowering.patch_calls_loop
  apply loop_done
  simp only [lowering.patch_calls_loop.body, empty_slice_len, lt_irrefl, ite_false]

private theorem core_compile : adapter.compile_with_storage plan.Compiler.Insts.Rwlog_graphAdapterStorage
    adapterAt defs.deref .Zero = .ok ((tape, 0#usize), adapterAt, defs.deref) := by
  unfold adapter.compile_with_storage driver.compile_program
  rw [push_empty, bind_ok]
  change Aeneas.Std.bind (driver.compile_program_loop graphDriver adapterAt defs.deref emptyTape 0#usize) _ = _
  rw [no_bodies, bind_ok]
  change Aeneas.Std.bind (driver.compile_expression graphDriver adapterAt emptyTape .Zero) _ = _
  rw [root_lowered, bind_ok]
  change Aeneas.Std.bind (lowering.patch_calls graphDriver.loweringDefinitionLookupInst tape
    (Vec.new lowering.CallFixup).deref adapterAt) _ = _
  rw [no_calls_to_patch, bind_ok]
  simp [massert]

/-- The concrete public compiler executes to the singleton empty-root plan. -/
theorem compiled : plan.Plan.compile program .Zero = .ok plan := by
  unfold plan.Plan.compile
  rw [initial_arena, bind_ok]
  simp only [native_storage.Index.with_capacity, native_storage.Index.new, native_storage.Model.new,
    bind_ok, no_sort_declarations, Vec.with_capacity]
  change Aeneas.Std.bind (plan.Plan.compile_loop program.defs defs 0#usize) _ = _
  rw [no_defs, bind_ok]
  simp only [lift, bind_ok]
  change Aeneas.Std.bind (adapter.compile_with_storage plan.Compiler.Insts.Rwlog_graphAdapterStorage
    adapterAt defs.deref .Zero) _ = _
  rw [core_compile, bind_ok]
  change Aeneas.Std.bind (plan.has_named_calls tape.deref) _ = _
  rw [no_calls, bind_ok]
  simp only [Bool.false_eq_true, ite_false, bind_ok]
  change Aeneas.Std.bind (open_calls.build tape.deref) _ = _
  rw [no_cut, bind_ok]
  change Aeneas.Std.bind (ok (tape, compiler, Vec.new (Option open_calls.CompletionProbe))) _ = _
  rw [bind_ok]
  change Aeneas.Std.bind (arena.Arena.impl.nodes baseArena) _ = _
  rw [arena.Arena.impl.nodes, bind_ok]
  change Aeneas.Std.bind (plan.source_metadata noTermNodes tape.deref) _ = _
  rw [empty_metadata, bind_ok]
  change Aeneas.Std.bind (constructors.empty_nodes noTermNodes tape.deref) _ = _
  rw [constructor_flag, bind_ok]
  change Aeneas.Std.bind (plan.node_slots tape.deref (Vec.new demand.Slots).deref (blankIndex _ _)) _ = _
  rw [empty_slots, bind_ok]
  rfl

@[simp] theorem root_empty : plan.nodes.val[plan.root.val]? = some .Empty := rfl
@[simp] theorem no_ports : plan.completion_ports.val = [] := rfl
@[simp] theorem no_sorts : plan.sorts.val = [] := rfl
@[simp] theorem singleton_nodes : plan.nodes.val = [.Empty] := rfl
@[simp] theorem empty_summary : plan.constructor_empty.val = [true] := rfl

open RwLog RwLog.Runtime

/-- Read the literal plan at its actual issued root address. -/
def decoded : DecodedPlan :=
  GraphProgramDriver.decodePlan (NativePlanBridge.tapeForm plan.nodes) plan.root [] (fun _ => .var 0) []

/-- The complete native compiler trace for the literal empty query supplies a
    closed instance of the scoped source relation. -/
theorem sourceAt : decoded.SourceAt (NativeValidationEntry.decodeProgram program.defs.val [])
    (NativeValidationEntry.decodeExpr .Zero) := by
  refine ⟨rfl, .empty ?_, fun _ => .empty ?_⟩ <;> rfl

end RwLogVerified.NativeBlankPlan
