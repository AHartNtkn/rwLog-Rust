import RwlogNativeGraph.Laws
import RwLogVerified.SourceStructure
import RwLogVerified.GraphProgramDriver
import RwLogVerified.GraphAdapterState

/-! Actual `Plan.compile` success preserves the source lowering boundary. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec RwLog RwLog.Runtime rwlog_native_graph

namespace RwLogVerified.NativePlanBridge

private theorem bind_returns {A B : Type} {operation : Result A} {next : A → Result B} {result : B}
    (ran : Aeneas.Std.bind operation next = .ok result) :
    ∃ middle, operation = .ok middle ∧ next middle = .ok result := by
  cases operation with
  | ret value => exact ⟨value, rfl, by simpa only [bind_ok] using ran⟩
  | vis effect k => simp only [bind_vis, Aeneas.Std.vis_not_ok] at ran
  | div => simp only [bind_div, Aeneas.Std.div_not_ok] at ran

/-- The emitted move loop supplies precisely the original ordered definitions
    to the shared Rust lowering driver, including empty names and bodies. -/
theorem move_definitions_spec (defs : Vec (String × source.Expr)) :
    plan.Plan.compile_loop defs (Vec.with_capacity _ defs.len) 0#usize ⦃ moved =>
      moved.val = defs.val.map some ⦄ := by
  unfold plan.Plan.compile_loop
  let inv : Vec (String × source.Expr) × Vec (Option (String × source.Expr)) × Usize → Prop :=
    fun (source, moved, index) => index.val ≤ defs.val.length ∧
      source.val.length = defs.val.length ∧
      moved.val = (defs.val.take index.val).map some ∧
      ∀ i, index.val ≤ i → source.val[i]? = defs.val[i]?
  apply loop.spec_decr_nat (fun state => defs.val.length - state.2.2.val) inv
  · rintro ⟨source, moved, index⟩ ⟨range, remains, taken, untouched⟩
    unfold plan.Plan.compile_loop.body
    dsimp only
    split
    · have inside : index.val < source.val.length := by scalar_tac
      have prior : index.val < defs.val.length := by omega
      step with Vec.index_mut_usize_spec source index inside as ⟨row, store, read, write⟩
      have exactRow : row = defs.val[index.val] := by
        have same := untouched index.val (Nat.le_refl _)
        rw [List.getElem?_eq_getElem inside, List.getElem?_eq_getElem prior] at same
        exact read.trans (Option.some.inj same)
      have length : moved.val.length = index.val := by simp [taken, Nat.min_eq_left range]
      have room : moved.val.length < Usize.max := by
        have := defs.property
        omega
      simp only [native_storage.empty_text, bind_ok]
      step with Vec.push_spec moved (some row) room as ⟨next, appended⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨nextIndex, increment⟩
      change nextIndex.val = index.val + 1 at increment
      refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
      · simp [write, Vec.set_val_eq, remains]
      · rw [appended, taken, increment, List.take_succ_eq_append_getElem prior, List.map_append, exactRow]
        rfl
      · intro i later
        rw [write, Vec.set_val_eq, List.getElem?_set_ne (by omega : index.val ≠ i)]
        exact untouched i (by omega)
    · have finished : index.val = defs.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa only [finished, List.take_length] using taken)
  · refine ⟨by simp, rfl, rfl, ?_⟩
    intros
    rfl

private theorem push_return {T : Type} {before after : Vec T} {value : T}
    (pushed : Vec.push before value = .ok after) : after.val = before.val ++ [value] := by
  unfold Vec.push at pushed
  dsimp only at pushed
  split at pushed
  · obtain rfl := Result.ok_injective pushed
    simp [List.concat_eq_append]
  · simp at pushed

private theorem emit_prefix {T : Type} {before after : Vec T} {value : T} {address : Usize}
    (ran : lowering.emit before value = .ok (address, after)) : before.val <+: after.val := by
  unfold lowering.emit at ran
  obtain ⟨out, pushed, ret⟩ := bind_returns ran
  have same := congrArg Prod.snd (Result.ok_injective ret)
  dsimp only at same
  subst out
  exact ⟨[value], (push_return pushed).symm⟩

private abbrev Node := rwlog_native_graph.rwlog_term.view.Node

private theorem intern_node_prefix {I : Type} (ops : interning.NodeIndex I) (before : Vec Node)
    (index : I) (node : Node) (id : Usize) (after : Vec Node) (written : I)
    (ran : interning.intern_node ops before index node = .ok (id, after, written)) :
    before.val <+: after.val := by
  unfold interning.intern_node at ran
  obtain ⟨hit, _, ran⟩ := bind_returns ran
  cases hit with
  | some existing =>
    have same := congrArg (fun out : Usize × Vec Node × I => out.2.1) (Result.ok_injective ran)
    dsimp only at same
    rw [← same]
  | none =>
    obtain ⟨emitted, _, ran⟩ := bind_returns ran
    obtain ⟨⟨address, next⟩, writtenNode, ran⟩ := bind_returns ran
    obtain ⟨updated, _, ret⟩ := bind_returns ran
    have same := congrArg (fun out : Usize × Vec Node × I => out.2.1) (Result.ok_injective ret)
    dsimp only at same
    rw [← same]
    exact emit_prefix writtenNode

private def arenaPrefix (before : Vec Node) (widths : Vec (Option Usize))
    (after : Vec Node) (wide : Vec (Option Usize)) : Prop :=
  before.val <+: after.val ∧ widths.val <+: wide.val

private theorem arenaPrefix.trans {before between after : Vec Node}
    {widths middle wide : Vec (Option Usize)}
    (first : arenaPrefix before widths between middle) (second : arenaPrefix between middle after wide) :
    arenaPrefix before widths after wide := ⟨first.1.trans second.1, first.2.trans second.2⟩

private theorem intern_scoped_prefix {I : Type} (ops : interning.NodeIndex I) (before : Vec Node)
    (index : I) (widths : Vec (Option Usize)) (node : Node) (id : Usize) (after : Vec Node)
    (written : I) (wide : Vec (Option Usize))
    (ran : interning.intern_scoped ops before index widths node = .ok (id, after, written, wide)) :
    arenaPrefix before widths after wide := by
  unfold interning.intern_scoped at ran
  obtain ⟨⟨code, stored, nextIndex⟩, interned, ran⟩ := bind_returns ran
  have prefixOf := intern_node_prefix ops before index node code stored nextIndex interned
  change (if code = before.len then (do
      let width ← interning.scope_width widths.deref node
      let next ← Vec.push widths width
      ok (code, stored, nextIndex, next))
    else ok (code, stored, nextIndex, widths)) = .ok (id, after, written, wide) at ran
  split at ran
  · obtain ⟨width, _, ran⟩ := bind_returns ran
    obtain ⟨next, appended, ret⟩ := bind_returns ran
    have same := congrArg (fun out : Usize × Vec Node × I × Vec (Option Usize) => (out.2.1, out.2.2.2))
      (Result.ok_injective ret)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨prefixOf, ⟨[width], (push_return appended).symm⟩⟩
  · have same := congrArg (fun out : Usize × Vec Node × I × Vec (Option Usize) => (out.2.1, out.2.2.2))
      (Result.ok_injective ran)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨prefixOf, List.prefix_rfl⟩

private theorem intern_ports_prefix {I : Type} (ops : interning.NodeIndex I) (before : Vec Node)
    (index : I) (widths : Vec (Option Usize)) (left right : Usize) (ports : Option cut_scope.Ports)
    (after : Vec Node) (written : I) (wide : Vec (Option Usize))
    (ran : cut_scope.intern_ports ops before index widths left right = .ok (ports, after, written, wide)) :
    arenaPrefix before widths after wide := by
  unfold cut_scope.intern_ports at ran
  obtain ⟨leftOffset, _, ran⟩ := bind_returns ran
  cases leftOffset with
  | none =>
    have same := congrArg (fun out : Option cut_scope.Ports × Vec Node × I × Vec (Option Usize) => (out.2.1, out.2.2.2))
      (Result.ok_injective ran)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨List.prefix_rfl, List.prefix_rfl⟩
  | some leftPos =>
    obtain ⟨rightOffset, _, ran⟩ := bind_returns ran
    cases rightOffset with
    | none =>
      have same := congrArg (fun out : Option cut_scope.Ports × Vec Node × I × Vec (Option Usize) => (out.2.1, out.2.2.2))
        (Result.ok_injective ran)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    | some rightPos =>
      obtain ⟨⟨idLeft, nodes1, ids1, widths1⟩, first, ran⟩ := bind_returns ran
      obtain ⟨⟨idOuterLeft, nodes2, ids2, widths2⟩, second, ran⟩ := bind_returns ran
      obtain ⟨⟨idRight, nodes3, ids3, widths3⟩, third, ran⟩ := bind_returns ran
      obtain ⟨⟨idOuterRight, nodes4, ids4, widths4⟩, fourth, returned⟩ := bind_returns ran
      have same := congrArg (fun out : Option cut_scope.Ports × Vec Node × I × Vec (Option Usize) => (out.2.1, out.2.2.2))
        (Result.ok_injective returned)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact arenaPrefix.trans (intern_scoped_prefix ops before index widths _ idLeft nodes1 ids1 widths1 first)
        (arenaPrefix.trans (intern_scoped_prefix ops nodes1 ids1 widths1 _ idOuterLeft nodes2 ids2 widths2 second)
        (arenaPrefix.trans (intern_scoped_prefix ops nodes2 ids2 widths2 _ idRight nodes3 ids3 widths3 third)
        (intern_scoped_prefix ops nodes3 ids3 widths3 _ idOuterRight nodes4 ids4 widths4 fourth)))

private theorem prepare_at_prefix {I : Type} (ops : interning.NodeIndex I) (before : Vec Node)
    (index : I) (widths : Vec (Option Usize)) (instruction : plan.Instruction)
    (ports : Option cut_scope.Ports) (after : Vec Node) (written : I) (wide : Vec (Option Usize))
    (ran : cut_scope.prepare_at ops before index widths instruction = .ok (ports, after, written, wide)) :
    arenaPrefix before widths after wide := by
  cases instruction with
  | Call _ lhs rhs => exact intern_ports_prefix ops before index widths lhs rhs ports after written wide ran
  | _ =>
    have same := congrArg (fun out : Option cut_scope.Ports × Vec Node × I × Vec (Option Usize) => (out.2.1, out.2.2.2))
      (Result.ok_injective ran)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨List.prefix_rfl, List.prefix_rfl⟩

private theorem prepare_ports_loop_prefix {I : Type} (ops : interning.NodeIndex I)
    (source : Slice plan.Instruction) (before : Vec Node) (index : I) (widths : Vec (Option Usize))
    (buffer done : Vec (Option cut_scope.Ports)) (pc : Usize)
    (after : Vec Node) (written : I) (wide : Vec (Option Usize))
    (ran : cut_scope.prepare_ports_loop ops before index widths source buffer pc =
      .ok (done, after, written, wide)) : arenaPrefix before widths after wide := by
  unfold cut_scope.prepare_ports_loop loop at ran
  obtain ⟨step, stepRan, rest⟩ := bind_returns ran
  unfold cut_scope.prepare_ports_loop.body at stepRan
  dsimp only at stepRan
  split at stepRan
  · rename_i inside
    obtain ⟨instruction, _, stepRan⟩ := bind_returns stepRan
    obtain ⟨⟨ports, moreNodes, moreIds, moreWidths⟩, prepared, stepRan⟩ := bind_returns stepRan
    obtain ⟨morePorts, _, stepRan⟩ := bind_returns stepRan
    obtain ⟨next, increased, ret⟩ := bind_returns stepRan
    have same := Result.ok_injective ret
    subst step
    have prefixOf := prepare_at_prefix ops before index widths instruction ports moreNodes moreIds moreWidths prepared
    have incr := Usize.add_spec (x := pc) (y := 1#usize) (by scalar_tac)
    rw [increased] at incr
    have nextPc : next.val = pc.val + 1 := (WP.spec_ok next).mp incr
    have indexFits : pc.val < source.val.length := by scalar_tac
    exact arenaPrefix.trans prefixOf
      (prepare_ports_loop_prefix ops source moreNodes moreIds moreWidths morePorts done next after written wide rest)
  · have same := Result.ok_injective stepRan
    subst step
    have unchanged := congrArg (fun out : Vec (Option cut_scope.Ports) × Vec Node × I ×
      Vec (Option Usize) => (out.2.1, out.2.2.2)) (Result.ok_injective rest)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj unchanged
    exact ⟨List.prefix_rfl, List.prefix_rfl⟩
termination_by source.val.length - pc.val

decreasing_by omega

/-- Preparing completion ports can append arena terms and keeps every original
    node, its stored scope width, and symbol reads unchanged. -/
theorem prepare_ports_preserves (source : Slice plan.Instruction) (before after : arena.Arena)
    (ports : Vec (Option cut_scope.Ports))
    (ran : arena.Arena.prepare_ports before source = .ok (ports, after)) :
    (before.nodes.val <+: after.nodes.val) ∧ (before.widths.val <+: after.widths.val) ∧
      after.symbols = before.symbols := by
  unfold arena.Arena.prepare_ports cut_scope.prepare_ports at ran
  obtain ⟨⟨done, nodes, ids, widths⟩, prepared, ret⟩ := bind_returns ran
  have same := congrArg Prod.snd (Result.ok_injective ret)
  dsimp only at same
  subst after
  obtain ⟨oldNodes, oldWidths⟩ := prepare_ports_loop_prefix _ source before.nodes before.ids before.widths
    _ done 0#usize nodes ids widths prepared
  exact ⟨oldNodes, oldWidths, rfl⟩

private theorem extend_tape {before after : Vec plan.Instruction} {suffix : Slice plan.Instruction}
    (ran : Vec.extend_from_slice plan.Instruction.Insts.CoreCloneClone before suffix = .ok after) :
    before.val <+: after.val := by
  unfold Vec.extend_from_slice at ran
  dsimp only at ran
  split at ran
  · obtain ⟨copied, cloned, ret⟩ := bind_returns ran
    have same := Result.ok_injective ret
    have faithful := List.clone_spec (l := suffix.val)
      (clone := plan.Instruction.Insts.CoreCloneClone.clone) (fun _ _ => rfl)
    rw [cloned] at faithful
    have retained := (WP.spec_ok copied).mp faithful
    rw [← same, Vec.from_val]
    exact ⟨suffix.val, by rw [retained.1]⟩
  · simp at ran

private abbrev emptyIndex (K V : Type) : native_storage.Index K V := ⟨Vec.new _⟩

/-- The initial actual compiler fields immediately after sort interning. -/
def loweringInput (symbols : arena.Arena) : adapter.Adapter plan.Compiler :=
  ⟨{arena := symbols, definitions := emptyIndex _ _, locals := emptyIndex _ _,
    join_slots := emptyIndex _ _, span_ports := emptyIndex _ _}⟩

/-- Exact operations on the source-compiling portion of a successful public
    `Plan.compile`, and the physical prefix after completion preparation. -/
structure CompileFrame (program : source.SourceProgram) (query : source.Expr) (result : plan.Plan) where
  emptyArena : arena.Arena
  sortedArena : arena.Arena
  definitions : Slice (Option (String × source.Expr))
  lowered : adapter.Adapter plan.Compiler
  sourceTape : Vec plan.Instruction
  sourceRoot : Usize
  afterDefinitions : Slice (Option (String × source.Expr))
  started : arena.Arena.new = .ok emptyArena
  sorted : sort_lowering.lower_sorts arena.Arena.Insts.Rwlog_graphSort_loweringSymbolSink emptyArena
    program.sorts.deref = .ok (result.sorts, sortedArena)
  orderedDefinitions : definitions.val = program.defs.val.map some
  core : adapter.compile_with_storage plan.Compiler.Insts.Rwlog_graphAdapterStorage
    (loweringInput sortedArena) definitions query = .ok ((sourceTape, sourceRoot), lowered, afterDefinitions)
  root : result.root = sourceRoot
  tape : sourceTape.val <+: result.nodes.val
  terms : lowered.store.arena.nodes.val <+: result.arena.nodes.val
  widths : lowered.store.arena.widths.val <+: result.arena.widths.val
  symbols : result.arena.symbols = lowered.store.arena.symbols
  metadata : ∃ termSlots, plan.source_metadata result.arena.nodes.deref result.nodes.deref =
    .ok (termSlots, result.mandatory)

/-- Project the compiler's actual source-lowering result from an exact execution
    of the public Rust function, through all subsequent metadata work. -/
theorem compile_frame (program : source.SourceProgram) (query : source.Expr) (result : plan.Plan)
    (ran : plan.Plan.compile program query = .ok result) : Nonempty (CompileFrame program query result) := by
  unfold plan.Plan.compile at ran
  obtain ⟨empty, started, ran⟩ := bind_returns ran
  simp only [native_storage.Index.with_capacity, native_storage.Index.new, native_storage.Model.new,
    bind_ok] at ran
  obtain ⟨⟨sortTable, sortedArena⟩, sorted, ran⟩ := bind_returns ran
  obtain ⟨moved, movedOk, ran⟩ := bind_returns ran
  have movedExact := move_definitions_spec program.defs
  rw [movedOk] at movedExact
  have ordered := (WP.spec_ok moved).mp movedExact
  obtain ⟨⟨defs, writeBack⟩, asSlice, ran⟩ := bind_returns ran
  have readDefs : defs = moved.slice := by
    change ok (Vec.deref_mut moved) = ok (defs, writeBack) at asSlice
    have same := congrArg Prod.fst (Result.ok_injective asSlice)
    exact same.symm
  have defOrder : defs.val = program.defs.val.map some := readDefs.symm ▸ ordered
  obtain ⟨⟨⟨sourceTape, root⟩, lowered, remainder⟩, core, ran⟩ := bind_returns ran
  obtain ⟨calls, _, ran⟩ := bind_returns ran
  obtain ⟨cycle, _, ran⟩ := bind_returns ran
  obtain ⟨⟨portsCompiler, completionPorts⟩, prepared, ran⟩ := bind_returns ran
  have portsKept : (lowered.store.arena.nodes.val <+: portsCompiler.arena.nodes.val) ∧
      (lowered.store.arena.widths.val <+: portsCompiler.arena.widths.val) ∧
      portsCompiler.arena.symbols = lowered.store.arena.symbols := by
    change (if cycle = true then (do
        let (ports, arena) ← arena.Arena.prepare_ports lowered.store.arena sourceTape.deref
        ok ({ lowered.store with arena := arena }, ports))
      else ok (lowered.store, Vec.new (Option cut_scope.Ports))) =
        .ok (portsCompiler, completionPorts) at prepared
    cases cycle with
    | false =>
      have same := congrArg Prod.fst (Result.ok_injective prepared)
      change lowered.store = portsCompiler at same
      subst portsCompiler
      exact ⟨List.prefix_rfl, List.prefix_rfl, rfl⟩
    | true =>
      simp only [ite_true] at prepared
      obtain ⟨⟨ports, addedArena⟩, paired, finished⟩ := bind_returns prepared
      have same := congrArg Prod.fst (Result.ok_injective finished)
      change { lowered.store with arena := addedArena } = portsCompiler at same
      subst portsCompiler
      exact prepare_ports_preserves sourceTape.deref lowered.store.arena addedArena ports paired
  obtain ⟨cut, _, ran⟩ := bind_returns ran
  obtain ⟨⟨readyTape, readyCompiler, probes⟩, installed, ran⟩ := bind_returns ran
  have cutKept : sourceTape.val <+: readyTape.val ∧ readyCompiler.arena = portsCompiler.arena := by
    cases cut with
    | none =>
      have same := Result.ok_injective installed
      change (sourceTape, portsCompiler, Vec.new (Option open_calls.CompletionProbe)) =
        (readyTape, readyCompiler, probes) at same
      obtain ⟨rfl, rfl, _⟩ := Prod.mk.injEq _ _ _ _ ▸ same
      exact ⟨⟨[], by simp⟩, rfl⟩
    | some cut =>
      obtain ⟨_, _, installed⟩ := bind_returns installed
      obtain ⟨extended, appended, finished⟩ := bind_returns installed
      have same := Result.ok_injective finished
      obtain ⟨rfl, rfl, _⟩ := Prod.mk.injEq _ _ _ _ ▸ same
      exact ⟨extend_tape appended, rfl⟩
  obtain ⟨rawTerms, readTerms, ran⟩ := bind_returns ran
  have exactTerms : rawTerms = readyCompiler.arena.nodes.deref :=
    (Result.ok_injective readTerms).symm
  subst rawTerms
  obtain ⟨⟨termSlots, mandatory⟩, builtMetadata, ran⟩ := bind_returns ran
  obtain ⟨_, _, ran⟩ := bind_returns ran
  obtain ⟨_, _, returned⟩ := bind_returns ran
  obtain rfl := Result.ok_injective returned
  exact ⟨⟨empty, sortedArena, defs, lowered, sourceTape, root, remainder, started, sorted,
    defOrder, core, rfl, cutKept.1, by simpa only [cutKept.2] using portsKept.1,
    by simpa only [cutKept.2] using portsKept.2.1,
    by simpa only [cutKept.2] using portsKept.2.2, ⟨termSlots, builtMetadata⟩⟩⟩

/-- The concrete arena term readout is indexed by the issued physical handle. -/
def PatternIn (spelling : Str → Sym) (arena : arena.Arena) : Usize → Pat → Prop :=
  GraphAdapterState.PatternAt arena.nodes.val (arena.symbols.val.map spelling)

theorem CompileFrame.pattern_kept {program : source.SourceProgram} {query : source.Expr} {plan : plan.Plan}
    (frame : CompileFrame program query plan) (spelling : Str → Sym) {id : Usize} {pattern : Pat}
    (read : PatternIn spelling frame.lowered.store.arena id pattern) :
    PatternIn spelling plan.arena id pattern := by
  apply read.extend frame.terms
  rw [frame.symbols]

/-- Logical decoding from the immutable arena relation. Unused addresses have
    a fixed fallback. This definition is for proofs alone. -/
noncomputable def readTerm (spelling : Str → Sym) (arena : arena.Arena) (id : Usize) : Pat := by
  classical
  exact if known : ∃ pattern, PatternIn spelling arena id pattern then
    Classical.choose known else .var 0

theorem readTerm_exact {spelling : Str → Sym} {arena : arena.Arena} {id : Usize} {pattern : Pat}
    (known : PatternIn spelling arena id pattern) : readTerm spelling arena id = pattern := by
  classical
  unfold readTerm
  have existsRead : ∃ decoded, PatternIn spelling arena id decoded := ⟨_, known⟩
  rw [dite_eq_left existsRead]
  exact (Classical.choose_spec existsRead).unique known

/-- The original decoded compiler tape before optimization-only appends. -/
def CompileFrame.sourcePlan {program : source.SourceProgram} {query : source.Expr} {plan : plan.Plan}
    (frame : CompileFrame program query plan) (term : Usize → Pat) (sorts : Sorts) : DecodedPlan :=
  GraphProgramDriver.decodePlan frame.sourceTape frame.sourceRoot
    frame.lowered.store.definitions.entries.val term sorts

/-- A view of the actual returned plan, using the directory from its source
    lowering as the witness for resolved calls. -/
def CompileFrame.finalPlan {program : source.SourceProgram} {query : source.Expr} {plan : plan.Plan}
    (frame : CompileFrame program query plan) (term : Usize → Pat) (sorts : Sorts) : DecodedPlan :=
  GraphProgramDriver.decodePlan plan.nodes plan.root
    frame.lowered.store.definitions.entries.val term sorts

/-- The actual compiler's postprocessing preserves scoped source semantics of
    its lowering. The initial proof only concerns the witnessed `frame.core`
    call, and arena reads at the original instruction operands may be reused. -/
theorem CompileFrame.sourceAt {program : source.SourceProgram} {query : source.Expr} {plan : plan.Plan}
    (frame : CompileFrame program query plan) (earlier later : Usize → Pat) (sorts : Sorts)
    (agree : ∀ row ∈ frame.sourceTape.val,
      GraphLowering.decodeInstruction earlier row =
      GraphLowering.decodeInstruction later row)
    (meaning : (frame.sourcePlan earlier sorts).SourceAt
      (NativeValidationEntry.decodeProgram program.defs.val sorts) (NativeValidationEntry.decodeExpr query)) :
    (frame.finalPlan later sorts).SourceAt
      (NativeValidationEntry.decodeProgram program.defs.val sorts) (NativeValidationEntry.decodeExpr query) := by
  unfold CompileFrame.finalPlan
  rw [frame.root]
  exact GraphProgramDriver.decodePlan_extend_readout _ _ _ _ _ _ _ frame.tape agree meaning

/-- If the core tape's operands come from its actual arena, any faithful
    decoding of the final arena supplies the same scoped source meanings. -/
theorem CompileFrame.sourceAt_of_patterns {program : source.SourceProgram} {query : source.Expr} {plan : plan.Plan}
    (frame : CompileFrame program query plan) (spelling : Str → Sym) (earlier : Usize → Pat) (sorts : Sorts)
    (terms : ∀ row ∈ frame.sourceTape.val, match row with
      | .Equation left right => PatternIn spelling frame.lowered.store.arena left (earlier left) ∧
          PatternIn spelling frame.lowered.store.arena right (earlier right)
      | .Domain constraint => PatternIn spelling frame.lowered.store.arena constraint (earlier constraint)
      | _ => True)
    (meaning : (frame.sourcePlan earlier sorts).SourceAt
      (NativeValidationEntry.decodeProgram program.defs.val sorts) (NativeValidationEntry.decodeExpr query)) :
    (frame.finalPlan (readTerm spelling plan.arena) sorts).SourceAt
      (NativeValidationEntry.decodeProgram program.defs.val sorts) (NativeValidationEntry.decodeExpr query) := by
  apply frame.sourceAt earlier (readTerm spelling plan.arena) sorts ?_ meaning
  intro row seen
  have represented := terms row seen
  cases row with
  | Equation left right =>
    have lhs := readTerm_exact (frame.pattern_kept spelling represented.1)
    have rhs := readTerm_exact (frame.pattern_kept spelling represented.2)
    simp only [GraphLowering.decodeInstruction, lhs, rhs]
  | Domain constraint =>
    have read := readTerm_exact (frame.pattern_kept spelling represented)
    simp only [GraphLowering.decodeInstruction, read]
  | _ => rfl


end RwLogVerified.NativePlanBridge
