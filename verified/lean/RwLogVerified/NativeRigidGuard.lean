import RwLogVerified.NativeReduction
import RwLogVerified.NativeObservation

open Aeneas Aeneas.Std Result RwLog

namespace RwLogVerified.NativeRigidGuard

open NativeReduction (Arena Answer Prepared Constraint Index Poll)
open RuntimeRowArena (decode decode_eq)
open RwLogAnswers.ScopeAssembly (localView)
open rwlog
open Runtime.Term

noncomputable section

set_option maxRecDepth 2048

private abbrev storage :=
  rwlog.std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.RwlogValidationGroundStorage

private abbrev nameMap :=
  rwlog.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap
    core.cmp.EqU32 U32.Insts.CoreHashHash

private abbrev observer (prepared : Prepared) (arena : Arena) (cache : Index)
    (frames : alloc.vec.Vec rwlog.rwlog_term.ground.GroundFrame) : validation.ConstraintObserver
      (std.collections.hash.map.HashMap U32 Usize std.hash.random.RandomState alloc.alloc.Global) Index :=
  ⟨prepared, arena.nodes.deref, arena.symbols.len, cache, frames⟩

private abbrev guardWork :=
  validation.ConstraintObserver.Insts.Rwlog_sortsGuardGuardWorkGuardScanConstraintError nameMap storage

private abbrev rootJob (handle : Usize) : Constraint :=
  ⟨.Head (.Root handle), alloc.vec.Vec.new _⟩

/-- The reducer and publication observe the same native arena. -/
theorem source_term_slice (arena : Arena) :
    NativeReduction.nodes arena = NativeObservation.termSlice arena := by
  apply Slice.ext
  simp only [NativeObservation.termSlice, NativeReduction.nodes, NativeHeadIndex.portableNodes,
    Slice.from_val, deref_list]
  apply List.map_congr_left
  intro node _
  cases node <;> rfl

/-- The reducer and publication observe the same native row. -/
theorem source_row_fields (row : Answer) : NativeReduction.sourceRow row = NativeObservation.rowFields row := rfl

private theorem credit_spent : (1#usize - 1#usize : Result Usize) = .ok 0#usize := by
  rfl

private theorem one_refuting_step (prepared : Prepared) (arena : Arena) (cache : Index)
    (frames : alloc.vec.Vec rwlog.rwlog_term.ground.GroundFrame) (scan : rwlog.rwlog_term.guard_head.GuardScan)
    (head : rwlog.rwlog_sorts.guard.GuardHeadObservation)
    (seen : validation.inspect_head nameMap prepared arena.nodes.deref arena.symbols.len scan = .ok (.Ok (.Observed head)))
    (refused : rwlog.rwlog_sorts.guard.classify head = .ok .Refuted) :
    validation.ConstraintJob.advance ⟨.Head scan, frames⟩ prepared arena (some cache) 1#usize =
      .ok (.Ok (.Holds false), ⟨.Ready (.Holds false), frames⟩, some cache, 0#usize) := by
  let obs := observer prepared arena cache frames
  have first : validation.ConstraintJob.advance_on_loop.body nameMap storage (.Head scan) 1#usize obs =
      .ok (.cont (.Ready (.Holds false), 0#usize, obs)) := by
    simp [validation.ConstraintJob.advance_on_loop.body, credit_spent, rwlog.rwlog_sorts.guard.step,
      validation.ConstraintObserver.Insts.Rwlog_sortsGuardGuardWorkGuardScanConstraintError.inspect,
      seen, refused, obs, core.result.Result.Insts.CoreOpsTry.branch]
  have second : validation.ConstraintJob.advance_on_loop.body nameMap storage (.Ready (.Holds false)) 0#usize obs =
      .ok (.done (.Ready (.Holds false), 0#usize, obs, .Ok (.Holds false))) := rfl
  have run : validation.ConstraintJob.advance_on_loop nameMap storage (.Head scan) 1#usize obs =
      .ok (.Ready (.Holds false), 0#usize, obs, .Ok (.Holds false)) := by
    unfold validation.ConstraintJob.advance_on_loop
    rw [loop]
    change Std.bind (validation.ConstraintJob.advance_on_loop.body nameMap storage (.Head scan) 1#usize obs) _ = _
    rw [first, Std.bind_ok]
    change loop (fun inp => _) (rwlog.rwlog_sorts.guard.GuardPhase.Ready (.Holds false), 0#usize, obs) = _
    rw [loop]
    change Std.bind (validation.ConstraintJob.advance_on_loop.body nameMap storage (.Ready (.Holds false)) 0#usize obs) _ = _
    rw [second, Std.bind_ok]
  simp only [validation.ConstraintJob.advance, rwlog_native_graph.arena.Arena.impl.nodes,
    rwlog_native_graph.arena.Arena.symbol_count, validation.ConstraintJob.advance_on, core.mem.replace, Std.bind_ok]
  change Std.bind (validation.ConstraintJob.advance_on_loop nameMap storage (.Head scan) 1#usize obs) _ = _
  rw [run, Std.bind_ok]
  rfl

private theorem poll_refuted (state : Poll) (handle : Usize) (cache : Index)
    (scan : rwlog.rwlog_term.guard_head.GuardScan) (frames : alloc.vec.Vec rwlog.rwlog_term.ground.GroundFrame)
    (current : state.current = some ⟨.Head scan, frames⟩) (cached : state.states = some cache)
    (head : rwlog.rwlog_sorts.guard.GuardHeadObservation)
    (seen : validation.inspect_head nameMap state.sorts state.arena.nodes.deref state.arena.symbols.len scan =
      .ok (.Ok (.Observed head)))
    (refused : rwlog.rwlog_sorts.guard.classify head = .ok .Refuted) :
    NativeReduction.poller.poll state handle = .ok (.Ok (.Holds false), { state with current := none }) := by
  have advanced := one_refuting_step state.sorts state.arena cache frames scan head seen refused
  have discriminants :
      (read_discriminant (rwlog.rwlog_sorts.filter.GuardStep.Holds false)).val ≠
        (read_discriminant rwlog.rwlog_sorts.filter.GuardStep.Pending).val := by
    simp [Discriminant.read_discriminant, rwlog.rwlog_sorts.filter.GuardStep.read_discriminant]
  have raw : rwlog_engine.row_constraints.GuardCheck.Insts.Rwlog_sortsFilterGuardPollConstraintError.poll state handle =
      .ok (.Ok (.Holds false), { state with current := none }) := by
    simp [rwlog_engine.row_constraints.GuardCheck.Insts.Rwlog_sortsFilterGuardPollConstraintError.poll,
      rwlog_engine.core.option.Option.as_mut, current, cached, advanced,
      core.result.Result.Insts.CoreOpsTry.branch, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      rwlog_engine.rwlog_sorts.filter.GuardStep.Insts.CoreCmpPartialEqGuardStep.eq,
      discriminants]
  unfold NativeReduction.poller
  change Std.bind (rwlog_engine.row_constraints.GuardCheck.Insts.Rwlog_sortsFilterGuardPollConstraintError.poll
    state handle) _ = _
  rw [raw, Std.bind_ok]
  rfl

/-- A bare symbol is refuted by the actual one-credit GuardCheck, with the
    exact original cache. Its public arena reading cannot satisfy any sort. -/
theorem poll_atom (source : Sorts) (state : Poll) (names : Nat → Sym) (width : Nat)
    (handle symbol : Usize) (cache : Index)
    (current : state.current = some (rootJob handle)) (cached : state.states = some cache)
    (read : state.arena.nodes.val[handle.val]? = some (.Sym symbol))
    (inScope : symbol < state.arena.symbols.len) :
    NativeReduction.poller.poll state handle = .ok (.Ok (.Holds false), { state with current := none }) ∧
    Runtime.Guard.Exact source (decode (NativeObservation.termSlice state.arena) names width (localView handle)) false := by
  constructor
  · have symbolBound : symbol.val < state.arena.symbols.val.length := by simpa using inScope
    apply poll_refuted state handle cache (.Root handle) _ current cached .Atom _ rfl
    simp [validation.inspect_head, rwlog.rwlog_term.guard_head.step, slice_get_list,
      deref_list, read, symbolBound]
  · have readTerm : TermAt (NativeObservation.termSlice state.arena) names width
      ⟨handle, 0#usize⟩ (.sym (names symbol.val)) := by
      apply TermAt.sym
      rw [← source_term_slice state.arena]
      simp [HeadAt, NativeReduction.nodes, NativeHeadIndex.portableNodes, NativeHeadIndex.portableNode, deref_list, read]
    rw [decode_eq (view := localView handle) readTerm]
    intro substitution
    exact ⟨fun held => (RuntimeValidation.impossible_rigid_atom source (names symbol.val) substitution held).elim,
      fun impossible => Bool.noConfusion impossible⟩

/-- An idle native poll stores the exact guard handle for the next tick. -/
theorem poll_start (state : Poll) (handle : Usize) (idle : state.current = none) :
    NativeReduction.poller.poll state handle =
      .ok (.Ok .Pending, { state with current := some (rootJob handle) }) := by
  have raw : rwlog_engine.row_constraints.GuardCheck.Insts.Rwlog_sortsFilterGuardPollConstraintError.poll state handle =
      .ok (.Ok .Pending, { state with current := some (rootJob handle) }) := by
    simp [rwlog_engine.row_constraints.GuardCheck.Insts.Rwlog_sortsFilterGuardPollConstraintError.poll,
      rwlog_engine.core.option.Option.as_mut, idle, rwlog_engine.validation.PreparedSorts.start_constraint,
      validation.PreparedSorts.start_constraint]
  unfold NativeReduction.poller
  change Std.bind (rwlog_engine.row_constraints.GuardCheck.Insts.Rwlog_sortsFilterGuardPollConstraintError.poll
    state handle) _ = _
  rw [raw, Std.bind_ok]
  rfl

/-- A bare symbol is rejected after the two actual native polls from idle. -/
theorem poll_atom_from_idle (source : Sorts) (state : Poll) (names : Nat → Sym) (width : Nat)
    (handle symbol : Usize) (cache : Index) (idle : state.current = none) (cached : state.states = some cache)
    (read : state.arena.nodes.val[handle.val]? = some (.Sym symbol))
    (inScope : symbol < state.arena.symbols.len) :
    (do
      let (_, next) ← NativeReduction.poller.poll state handle
      NativeReduction.poller.poll next handle) = .ok (.Ok (.Holds false), state) ∧
    Runtime.Guard.Exact source (decode (NativeObservation.termSlice state.arena) names width (localView handle)) false := by
  have observed := poll_atom source { state with current := some (rootJob handle) } names width handle symbol cache
    rfl cached read inScope
  refine ⟨?_, observed.2⟩
  rw [poll_start state handle idle]
  simp only [bind_tc_ok]
  rw [observed.1]
  cases state
  simp_all

private theorem read_node (arena : Arena) (handle : Usize) (node : NativeHeadIndex.NativeNode)
    (stored : arena.nodes.val[handle.val]? = some node) :
    (NativeObservation.termSlice arena).val[handle.val]? = some (NativeHeadIndex.portableNode node) := by
  rw [← source_term_slice arena]
  simp [NativeReduction.nodes, NativeHeadIndex.portableNodes, deref_list, stored]

/-- An empty prepared column refutes a unary guard before attempting its ground
    argument. The source argument may contain locals. The three physical
    reads here are the checked name index, its empty flag, and the member bits. -/
theorem poll_empty_unary (source : Sorts) (state : Poll) (names : Nat → Sym) (width : Nat)
    (handle function argument symbol column : Usize) (cache : Index)
    (frames : alloc.vec.Vec rwlog.rwlog_term.ground.GroundFrame) (members : alloc.vec.Vec Bool)
    (current : state.current = some ⟨.Head (.Function function argument), frames⟩)
    (cached : state.states = some cache)
    (outer : state.arena.nodes.val[handle.val]? = some (.App function argument))
    (head : state.arena.nodes.val[function.val]? = some (.Sym symbol))
    (leftOlder : function.val < handle.val) (rightOlder : argument.val < handle.val)
    (inScope : symbol.val < state.arena.symbols.val.length)
    (named : validation.PreparedSorts.sort_column nameMap state.sorts symbol = .ok (some column))
    (flag : state.sorts.empty.val[column.val]? = some true)
    (memberColumn : state.sorts.members.val[column.val]? = some members)
    (tested : rwlog.rwlog_sorts.guard.column_empty members.deref = .ok true)
    (stateOf : GTerm → Nat)
    (exactColumn : ∀ entries, state.sorts.members.val[column.val]? = some entries →
      Runtime.Guard.Reads source (names symbol.val) entries.deref stateOf)
    {pattern : Pat} (arg : TermAt (NativeObservation.termSlice state.arena) names width ⟨argument, 0#usize⟩ pattern) :
    NativeReduction.poller.poll state handle = .ok (.Ok (.Holds false), { state with current := none }) ∧
    Runtime.Guard.Exact source (decode (NativeObservation.termSlice state.arena) names width (localView handle)) false := by
  constructor
  · have flagIndex : state.sorts.empty.index_usize column = .ok true := by
      obtain ⟨inside, bit⟩ := List.getElem?_eq_some_iff.mp flag
      simp [alloc.vec.Vec.index_usize, inside, bit]
    apply poll_refuted state handle cache (.Function function argument) frames current cached (.EmptyUnary argument) _ rfl
    simp [validation.inspect_head, rwlog.rwlog_term.guard_head.step, slice_get_list, deref_list,
      head, inScope, validation.unary_head, named, flagIndex]
  · have noMembers := Runtime.Guard.column_empty_sound source (names symbol.val) members.deref stateOf (exactColumn members memberColumn)
    change rwlog_sorts.guard.column_empty members.deref = .ok true at tested
    rw [tested, WP.spec_ok] at noMembers
    have functionTerm : TermAt (NativeObservation.termSlice state.arena) names width
        ⟨function, 0#usize⟩ (.sym (names symbol.val)) :=
      .sym (read_node state.arena function (.Sym symbol) head)
    have application : TermAt (NativeObservation.termSlice state.arena) names width
        ⟨handle, 0#usize⟩ (.app (.sym (names symbol.val)) pattern) :=
      .app (left := ⟨function, 0#usize⟩) (right := ⟨argument, 0#usize⟩)
        ⟨read_node state.arena handle (.App function argument) outer, rfl, rfl, leftOlder, rightOlder⟩ functionTerm arg
    rw [decode_eq (view := localView handle) application]
    intro substitution
    exact ⟨fun held => (noMembers rfl (pattern.bind substitution) held).elim, fun impossible => Bool.noConfusion impossible⟩

end
end RwLogVerified.NativeRigidGuard
