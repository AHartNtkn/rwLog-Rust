import RwlogEngine.Start
import RwLogVerified.NativeObservation

open Aeneas Aeneas.Std Result

noncomputable section

namespace rwlog_engine

private theorem graph_empty {nodes : Slice rwlog_native_graph.plan.Instruction}
    {constructorEmpty : Slice Bool}
    {mandatory : Slice (Option rwlog_native_graph.demand.GroundKey)}
    {slots : Slice rwlog_native_graph.demand.Slots}
    {pc : Usize} {key : rwlog_native_graph.demand.GroundKey}
    {result : core.result.Result rwlog_native_graph.activation.Activation rwlog_native_graph.activation.ActivationError}
    (found : nodes.val[pc.val]? = some .Empty)
    (returned : rwlog_native_graph.activation.activation_at nodes constructorEmpty mandatory slots pc key =
      .ok result) :
    result = .Ok .Empty := by
  obtain ⟨bound, instruction⟩ := List.getElem?_eq_some_iff.mp found
  have room : ¬pc ≥ Slice.len nodes := by scalar_tac
  unfold rwlog_native_graph.activation.activation_at at returned
  rw [ite_eq_right room] at returned
  obtain ⟨refuted, _, rest⟩ := returnedBind returned
  cases refuted with
  | true =>
    exact (Result.ok_injective rest).symm
  | false =>
    simp only [Bool.false_eq_true, ite_false] at rest
    obtain ⟨permits, _, called⟩ := returnedBind rest
    cases permits with
    | false =>
      exact (Result.ok_injective called).symm
    | true =>
      simp only [ite_true] at called
      obtain ⟨read, readAt, branch⟩ := returnedBind called
      unfold rwlog_native_graph.activation.read_instruction at readAt
      have exactRead := Slice.index_usize_spec nodes pc bound
      rw [readAt] at exactRead
      have picked : read = nodes.val[pc.val] := (WP.spec_ok (p := fun i => i = nodes.val[pc.val]) read).mp exactRead
      rw [picked, instruction] at branch
      exact (Result.ok_injective branch).symm

/-- The native preparation of a literal empty instruction selects Empty
regardless of whether a preceding pruning check has already rejected it. -/
theorem literal_empty_prepared {plan : rwlog_native_graph.plan.Plan} {demand : NativeDemand}
    {result : core.result.Result rwlog_native_graph.activation.Prepared rwlog_native_graph.activation.ActivationError}
    (found : plan.nodes.val[demand.instruction.val]? = some .Empty)
    (returned : plan.prepare_activation demand none = .ok result) :
    result = .Ok (.Install .Empty) := by
  unfold rwlog_native_graph.plan.Plan.prepare_activation rwlog_native_graph.activation.prepare at returned
  simp only [Std.bind_ok] at returned
  obtain ⟨activated, called, rest⟩ := returnedBind returned
  have cursor : (alloc.vec.Vec.deref plan.nodes).val[demand.instruction.val]? = some .Empty := by
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using found
  have empty := graph_empty cursor called
  subst activated
  simpa [core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_none, eq_comm] using rest

private theorem prepare_empty {before : NativeEngine} {target : Usize} {table : engine.Table}
    {result : core.result.Result (NativeDemand × rwlog_native_graph.activation.Prepared) engine.EngineError}
    (registered : before.tables.val[target.val]? = some table)
    (literal : before.plan.nodes.val[table.demand.instruction.val]? = some .Empty)
    (prepared : engine.Engine.prepare_activation nativeStorage before target none = .ok result) :
    result = .Ok (table.demand, .Install .Empty) := by
  have fetched :
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice engine.Table)
        (alloc.vec.Vec.deref before.tables) target = .ok (some table) := by
    change Result.ok (alloc.vec.Vec.deref before.tables).val[target.val]? = .ok (some table)
    simpa only [alloc.vec.Vec.deref, Slice.from_val] using congrArg Result.ok registered
  unfold engine.Engine.prepare_activation at prepared
  simp only [fetched, Std.bind_ok, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch] at prepared
  obtain ⟨activation, called, left⟩ := returnedBind prepared
  have installed := literal_empty_prepared literal called
  subst activation
  simpa [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, eq_comm] using left

private theorem retire_positive (outstanding : Usize) (positive : 0 < outstanding.val) :
    ∃ remaining, rwlog_agenda.producer.retire outstanding = .ok (.Ok (), remaining) ∧
      remaining.val + 1 = outstanding.val := by
  have spec := Usize.checked_sub_bv_spec outstanding 1#usize
  cases checked : Usize.checked_sub outstanding 1#usize with
  | none =>
    rw [checked] at spec
    scalar_tac
  | some remaining =>
    rw [checked] at spec
    refine ⟨remaining, by simp [rwlog_agenda.producer.retire, Std.lift, checked], ?_⟩
    scalar_tac

/-- A literal Empty activation retires its aggregate charge without installing
a reader, creating an answer, or changing any other engine field. -/
theorem engine.Engine.dispatch_literal_empty {before after : NativeEngine} {target : Usize}
    {table : engine.Table} {result : core.result.Result engine.StepEffect engine.EngineError}
    (registered : before.tables.val[target.val]? = some table)
    (literal : before.plan.nodes.val[table.demand.instruction.val]? = some .Empty)
    (positive : 0 < before.outstanding.activations.val)
    (dispatched : engine.Engine.dispatch nativeStorage before (.Activate target) = .ok (result, after)) :
    ∃ remaining, remaining.val + 1 = before.outstanding.activations.val ∧
      result = .Ok (.Activated target (Array.make 2#usize [none, none])) ∧
      after = { before with outstanding := { before.outstanding with activations := remaining } } := by
  change engine.Engine.activate nativeStorage before target none = .ok (result, after) at dispatched
  unfold engine.Engine.activate at dispatched
  obtain ⟨prepared, selected, rest⟩ := returnedBind dispatched
  have empty := prepare_empty registered literal selected
  subst prepared
  obtain ⟨remaining, retired, counted⟩ := retire_positive before.outstanding.activations positive
  refine ⟨remaining, counted, ?_⟩
  simpa [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err, retired, eq_comm] using rest

/-- Literal Empty activation leaves the observations of the preexisting root
relation unchanged. -/
theorem engine.Engine.dispatch_literal_empty_denotation
    {before after : NativeEngine} {target : Usize}
    {table : engine.Table} {result : core.result.Result engine.StepEffect engine.EngineError}
    (registered : before.tables.val[target.val]? = some table)
    (literal : before.plan.nodes.val[table.demand.instruction.val]? = some .Empty)
    (positive : 0 < before.outstanding.activations.val)
    (dispatched : engine.Engine.dispatch nativeStorage before (.Activate target) = .ok (result, after))
    (M : RwLog.Interp) (names : Nat → RwLog.Sym) :
    RwLogVerified.NativeObservation.rootDenotation M names ⟨after⟩ =
      RwLogVerified.NativeObservation.rootDenotation M names ⟨before⟩ := by
  obtain ⟨_, _, _, rfl⟩ := engine.Engine.dispatch_literal_empty registered literal positive dispatched
  rfl

/-- Dispatching a newly opened root at a literal Empty implements the empty
relation for every interpretation. -/
theorem engine.Engine.dispatch_literal_empty_root
    {before after : NativeEngine} {target : Usize}
    {table : engine.Table} {result : core.result.Result engine.StepEffect engine.EngineError}
    (root : before.root = some target)
    (registered : before.tables.val[target.val]? = some table)
    (literal : before.plan.nodes.val[table.demand.instruction.val]? = some .Empty)
    (vacant : table.rows.val = [])
    (positive : 0 < before.outstanding.activations.val)
    (dispatched : engine.Engine.dispatch nativeStorage before (.Activate target) = .ok (result, after))
    (M : RwLog.Interp) (names : Nat → RwLog.Sym) :
    RwLogVerified.NativeObservation.rootDenotation M names ⟨after⟩ = ∅ := by
  rw [engine.Engine.dispatch_literal_empty_denotation registered literal positive dispatched M names]
  ext assignment
  change (∃ row ∈ (⟨before⟩ : Query).rootRows,
    RwLogVerified.NativeObservation.answerDenotation M names ⟨before⟩ row assignment) ↔ False
  simp [Query.rootRows, root, registered, vacant]

end rwlog_engine
