import RwlogEngine.Start
import RwLogVerified.NativeObservation
import RwLogVerified.SourceStructure
import RwLogVerified.NativeBlankPlan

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


private abbrev zeroDebt : rwlog_agenda.Outstanding :=
  ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩

private def singletonTable (table : engine.Table) : alloc.vec.Vec engine.Table :=
  alloc.vec.Vec.from [table] (by scalar_tac)

private theorem singleton_index (v : alloc.vec.Vec engine.Table) (table : engine.Table)
    (single : v.val = [table]) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice engine.Table) v 0#usize = .ok table := by
  simp [alloc.vec.Vec.index_usize, single]

private theorem singleton_get (v : alloc.vec.Vec engine.Table) (table : engine.Table)
    (single : v.val = [table]) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice engine.Table)
      (alloc.vec.Vec.deref v) 0#usize = .ok (some table) := by
  change Result.ok (alloc.vec.Vec.deref v).val[(0#usize).val]? = _
  simp [alloc.vec.Vec.deref, single]

private theorem singleton_set (v : alloc.vec.Vec engine.Table) {table : engine.Table}
    (single : v.val = [table]) (updated : engine.Table) :
    v.set 0#usize updated = singletonTable updated := by
  apply alloc.vec.Vec.ext
  simp [single, singletonTable]

private def sealedState (state : NativeEngine) (table : engine.Table) : NativeEngine :=
  { state with tables := singletonTable { table with producer := { table.producer with closed := true } } }

private theorem seal_singleton {state : NativeEngine} {table : engine.Table}
    (single : state.tables.val = [table]) (openBit : table.producer.closed = false)
    (idle : table.producer.outstanding = 0#usize) (noReaders : table.readers.val = []) :
    engine.Engine.seal_table nativeStorage state 0#usize = .ok (.Ok (), sealedState state table) := by
  unfold engine.Engine.seal_table
  simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, single, sealedState, idle, openBit,
    rwlog_agenda.delivery.seal_active, core.result.Result.Insts.CoreOpsTry.branch, noReaders,
    singleton_set _ single]

private theorem independent_inputs {state : NativeEngine} {table : engine.Table}
    (single : state.tables.val = [table]) (independent : table.inputs = .Independent) :
    engine.Engine.inputs nativeStorage state 0#usize = .ok (.Ok (false, .Drained, .Drained)) := by
  simp [engine.Engine.inputs, singleton_index _ _ single, independent, engine.Inputs.readers,
    Array.index_usize, Array.make, rwlog_agenda.completion.registered_progress,
    rwlog_agenda.completion.registered_input, core.result.Result.Insts.CoreOpsTry.branch]

private theorem close_singleton {state : NativeEngine} {table : engine.Table}
    (root : state.root = some 0#usize) (single : state.tables.val = [table])
    (completion : state.completion = none) (independent : table.inputs = .Independent)
    (openBit : table.producer.closed = false) (idle : table.producer.outstanding = 0#usize)
    (noReaders : table.readers.val = []) :
    engine.Engine.try_close nativeStorage state 0#usize =
      .ok (.Ok (), sealedState state table) := by
  have sealed : engine.Engine.sealed nativeStorage state 0#usize = .ok (.Ok false) := by
    simp [engine.Engine.sealed, singleton_get _ _ single, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch, openBit]
  have probeRead : engine.Engine.local_probe nativeStorage state 0#usize = .ok (.Ok none) := by
    simp [engine.Engine.local_probe, singleton_index _ _ single, independent]
  simp [engine.Engine.try_close, sealed, root, core.option.Option.Insts.CoreCmpPartialEqOption.eq,
    engine.Engine.observe_completion, completion, alloc.vec.Vec.index_usize, single, idle, probeRead, independent_inputs single independent,
    core.result.Result.Insts.CoreOpsTry.branch, rwlog_agenda.completion.can_close,
    rwlog_agenda.completion.drained, seal_singleton single openBit idle noReaders]

private theorem retireOne : rwlog_agenda.producer.retire 1#usize = .ok (.Ok (), 0#usize) := by
  obtain ⟨remaining, issued, counted⟩ := retire_positive 1#usize (by scalar_tac)
  have zero : remaining = 0#usize := UScalar.eq_of_val_eq (by scalar_tac)
  simpa only [zero] using issued

private theorem empty_dispatch {state : NativeEngine} {table : engine.Table}
    (single : state.tables.val = [table]) (one : state.outstanding.activations = 1#usize)
    (prepared : state.plan.prepare_activation table.demand none = .ok (.Ok (.Install .Empty))) :
    engine.Engine.dispatch nativeStorage state (.Activate 0#usize) =
      .ok (.Ok (.Activated 0#usize (Array.make 2#usize [none, none])),
        { state with outstanding := { state.outstanding with activations := 0#usize } }) := by
  simp [engine.Engine.dispatch, engine.Engine.activate, engine.Engine.prepare_activation,
    singleton_get _ _ single, core.option.Option.ok_or, prepared, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, one, retireOne]

private theorem singleton_get_mut {v : alloc.vec.Vec engine.Table} {table : engine.Table}
    (single : v.val = [table]) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice engine.Table)
      v.slice 0#usize = .ok (some table, v.slice.set_opt 0#usize) := by
  change Result.ok (v.val[(0#usize).val]?, _) = _
  simp [single]

private theorem singleton_write {v : alloc.vec.Vec engine.Table} {table : engine.Table}
    (single : v.val = [table]) (updated : engine.Table) :
    ({ slice := v.slice.set_opt 0#usize (some updated) } : alloc.vec.Vec engine.Table) =
      singletonTable updated := by
  apply alloc.vec.Vec.ext
  change (v.slice.set_opt 0#usize (some updated)).val = [updated]
  have cells : v.slice.val = [table] := single
  simp [cells]

private def retiredTable (table : engine.Table) : engine.Table :=
  { table with producer := { table.producer with outstanding := 0#usize } }

private def retiredState (state : NativeEngine) (table : engine.Table) : NativeEngine :=
  { state with tables := singletonTable (retiredTable table), outstanding := zeroDebt }

private theorem finish_empty_service {state : NativeEngine} {table : engine.Table}
    (root : state.root = some 0#usize) (single : state.tables.val = [table])
    (completion : state.completion = none) (initial : InitialTable table.demand table)
    (debt : state.outstanding = { zeroDebt with activations := 1#usize })
    (prepared : state.plan.prepare_activation table.demand none = .ok (.Ok (.Install .Empty))) :
    engine.Engine.service nativeStorage state (.Activate 0#usize) =
      .ok (.Ok (.Activated 0#usize (Array.make 2#usize [none, none])),
        sealedState (retiredState state table) (retiredTable table)) := by
  have close : engine.Engine.try_close nativeStorage (retiredState state table) 0#usize =
      .ok (.Ok (), sealedState (retiredState state table) (retiredTable table)) :=
    close_singleton root rfl completion initial.inputs (by simp [retiredTable, initial.producer]) rfl initial.readers
  have dispatched :
      engine.Engine.dispatch nativeStorage state (.Activate 0#usize) =
        .ok (.Ok (.Activated 0#usize (Array.make 2#usize [none, none])),
          { state with outstanding := zeroDebt }) := by
    simpa only [debt] using empty_dispatch single (by simp [debt]) prepared
  have localDebt : table.producer.outstanding = 1#usize := by rw [initial.producer]
  dsimp [retiredState, retiredTable] at close
  unfold engine.Engine.service
  simp [rwlog_agenda.producer.Work.owner, dispatched, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, Std.lift, alloc.vec.Vec.deref_mut,
    singleton_get_mut single, localDebt, retireOne, singleton_write single, close]
  rfl

private theorem root_closed_single {state : NativeEngine} {table : engine.Table}
    (root : state.root = some 0#usize) (single : state.tables.val = [table]) :
    engine.Engine.root_closed nativeStorage state = .ok table.producer.closed := by
  simp [engine.Engine.root_closed, root, rwlog_agenda.registry.query_progress,
    rwlog_agenda.registry.source_progress, Slice.index_usize, alloc.vec.Vec.deref,
    single, engine.Table.Insts.Rwlog_agendaRegistryTableReaders.closed,
    engine.Table.Insts.Rwlog_agendaRegistryTableReaders.retained, core.result.Result.expect]

private theorem root_rows_empty {state : NativeEngine} {table : engine.Table}
    (root : state.root = some 0#usize) (single : state.tables.val = [table])
    (vacant : table.rows.val = []) :
    engine.Engine.root_rows nativeStorage state = .ok 0#usize := by
  have count : alloc.vec.Vec.len table.rows = 0#usize := UScalar.eq_of_val_eq (by simp [vacant])
  simp only [engine.Engine.root_rows, root, singleton_get _ _ single, Std.bind_ok, count]

private theorem root_status_complete {state : NativeEngine}
    (closed : engine.Engine.root_closed nativeStorage state = .ok true)
    (queued : state.pending = []) (healthy : state.failure = none)
    (debt : state.outstanding = zeroDebt) (tickets : state.first_ticket = state.next_ticket) :
    engine.Engine.status nativeStorage state = .ok .Complete := by
  simp [engine.Engine.status,
    alloc.collections.vec_deque.VecDequeTGlobal.Insts.RwlogEngineEngineQueue.is_empty,
    alloc.collections.vec_deque.VecDeque.is_empty, queued, closed, healthy, debt, tickets,
    rwlog_agenda.advance.query_status, rwlog_agenda.completion.query_lifecycle,
    rwlog_agenda.checked_lifecycle, rwlog_agenda.classify, rwlog_agenda.Outstanding.is_empty]

private theorem returns {A : Type} {call : Result A} {P : A → Prop}
    (total : call ⦃ out => P out ⦄) : ∃ out, call = .ok out ∧ P out := by
  cases executed : call using Result.cases with
  | ret out => exact ⟨out, rfl, (WP.spec_ok out).mp (executed ▸ total)⟩
  | div => exact ((WP.spec_div).mp (executed ▸ total)).elim
  | vis effect continuation => exact ((WP.spec_vis effect continuation).mp (executed ▸ total)).elim

private theorem one_offer :
    rwlog_agenda.queue.offer
      (alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo StartupTicket)
      [⟨0#u64, .Activate 0#usize⟩] 0#u64 1#u64 = .ok (.Ready (.Activate 0#usize), [], 1#u64) := by
  simp [rwlog_agenda.queue.offer,
    alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo.take_front,
    alloc.collections.vec_deque.VecDeque.pop_front, StdStorage.removeFirst,
    rwlog_agenda.dispatch_ticket]
  obtain ⟨ticket, issued, counted⟩ := returns (U64.add_spec (x := 0#u64) (y := 1#u64) (by scalar_tac))
  have next : ticket = 1#u64 := UScalar.eq_of_val_eq (by scalar_tac)
  rw [issued, next, Std.bind_ok]

private theorem one_step_loop {before after : NativeEngine} {effect : engine.StepEffect}
    (pumped : engine.Engine.pump nativeStorage before = .ok (some effect, after)) :
    engine.Engine.advance_loop nativeStorage before 1#usize 0#usize = .ok (after, 1#usize) := by
  have more : (0#usize) < 1#usize := by scalar_tac
  obtain ⟨spent, added, counted⟩ := returns (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have exactSpent : spent = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
  subst spent
  have first : engine.Engine.advance_loop.body nativeStorage 1#usize before 0#usize =
      .ok (.cont (after, 1#usize)) := by
    simp [engine.Engine.advance_loop.body, more, pumped, core.option.Option.is_none, added]
  have last : engine.Engine.advance_loop.body nativeStorage 1#usize after 1#usize =
      .ok (.done (after, 1#usize)) := by
    simp [engine.Engine.advance_loop.body]
  unfold engine.Engine.advance_loop
  rw [loop]
  simp only [first, Std.bind_ok]
  rw [loop]
  simp only [last, Std.bind_ok]

private def emptyReport : engine.Advance :=
  { status := .Complete, spent := 1#usize, emitted := { start := 0#usize, «end» := 0#usize } }

/-- One native credit closes a freshly initialized, independent Empty root. -/
theorem Query.advance_fresh_empty {query : Query} {plan : rwlog_native_graph.plan.Plan}
    {sorts : NativeSorts} (startup : StartupAt plan sorts query.engine) (space : StartupRoom = true)
    (noLayers : plan.completion_ports.val = [])
    (literal : plan.nodes.val[plan.root.val]? = some .Empty)
    (prepared : plan.prepare_activation (rootDemand plan) none = .ok (.Ok (.Install .Empty))) :
    ∃ final, query.advance 1#usize = .ok (emptyReport, final) ∧ final.rootRows = [] := by
  have valid : plan.root < alloc.vec.Vec.len plan.nodes := by
    have bound := (List.getElem?_eq_some_iff.mp literal).1
    scalar_tac
  have openRoot : OpenStartup query.engine := by
    have outcome := startup.outcome
    simpa only [ite_eq_left valid, ite_eq_left space] using outcome
  have completion : query.engine.completion = none := by
    have needed := startup.completion.needed
    cases selected : query.engine.completion <;> simp [selected, noLayers] at needed ⊢
  obtain ⟨table, single, initial⟩ := openRoot.table
  have initialized : InitialTable table.demand table := by rw [initial.key]; exact initial
  have installed : query.engine.plan.prepare_activation table.demand none = .ok (.Ok (.Install .Empty)) := by
    rw [initial.key, startup.captures.1]
    exact prepared
  have queued : query.engine.pending = [⟨0#u64, .Activate 0#usize⟩] := by
    have pending := openRoot.agenda
    rw [completion] at pending
    exact pending
  have next : query.engine.next_ticket = 1#u64 := by
    have frontier := openRoot.cursor
    rw [completion] at frontier
    exact frontier
  let running : NativeEngine := { query.engine with pending := [], first_ticket := 1#u64 }
  let finished := sealedState (retiredState running table) (retiredTable table)
  have service : engine.Engine.service nativeStorage running (.Activate 0#usize) =
      .ok (.Ok (.Activated 0#usize (Array.make 2#usize [none, none])), finished) :=
    finish_empty_service openRoot.root single completion initialized openRoot.debt installed
  have startOpen : engine.Engine.root_closed nativeStorage query.engine = .ok false := by
    rw [root_closed_single openRoot.root single, initial.producer]
  have pumped : engine.Engine.pump nativeStorage query.engine =
      .ok (some (.Activated 0#usize (Array.make 2#usize [none, none])), finished) := by
    have offered : rwlog_agenda.queue.offer
        (alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo StartupTicket)
        query.engine.pending query.engine.first_ticket query.engine.next_ticket =
          .ok (.Ready (.Activate 0#usize), [], 1#u64) := by
      rw [queued, startup.first, next]
      exact one_offer
    dsimp only [running] at service
    simpa [engine.Engine.pump, startOpen, offered, service] using openRoot.healthy
  let closedTable := { retiredTable table with producer := { (retiredTable table).producer with closed := true } }
  have closeRoot : finished.root = some 0#usize := openRoot.root
  have closeTable : finished.tables.val = [closedTable] := rfl
  have closeRows : closedTable.rows.val = [] := initial.rows
  have doneStatus := root_status_complete (state := finished)
    (root_closed_single closeRoot closeTable) rfl openRoot.healthy rfl next.symm
  refine ⟨⟨finished⟩, ?_, ?_⟩
  · simp [Query.advance, engine.Engine.advance, root_rows_empty openRoot.root single initial.rows,
      one_step_loop pumped, doneStatus, root_rows_empty closeRoot closeTable closeRows, emptyReport]
  · simp [Query.rootRows, closeRoot, closeTable, closeRows]

private theorem prepare_marked_empty (plan : rwlog_native_graph.plan.Plan)
    (literal : plan.nodes.val[plan.root.val]? = some .Empty)
    (flags : plan.constructor_empty.val.length = plan.nodes.val.length)
    (emptyFlag : plan.constructor_empty.val[plan.root.val]? = some true) :
    plan.prepare_activation (rootDemand plan) none = .ok (.Ok (.Install .Empty)) := by
  let nodes := alloc.vec.Vec.deref plan.nodes
  let empty := alloc.vec.Vec.deref plan.constructor_empty
  have sameCount : Slice.len empty = Slice.len nodes := UScalar.eq_of_val_eq (by
    simpa [empty, nodes, alloc.vec.Vec.deref] using flags)
  have flag :
      core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Bool) empty plan.root =
        .ok (some true) := by
    change Result.ok empty.val[plan.root.val]? = _
    simpa [empty, alloc.vec.Vec.deref] using congrArg Result.ok emptyFlag
  have found :
      rwlog_native_graph.constructors.refutes empty (Slice.len nodes) plan.root = .ok true := by
    simp [rwlog_native_graph.constructors.refutes, sameCount, flag]
  have bound : ¬(alloc.vec.Vec.deref plan.nodes).val.length ≤ plan.root.val := by
    have stored : nodes.val[plan.root.val]? = some rwlog_native_graph.plan.Instruction.Empty := by
      simpa [nodes, alloc.vec.Vec.deref] using literal
    have size := (List.getElem?_eq_some_iff.mp stored).1
    scalar_tac
  simp [rwlog_native_graph.plan.Plan.prepare_activation, rwlog_native_graph.activation.prepare,
    rwlog_native_graph.activation.activation_at, rootDemand, nodes, empty, bound, found,
    core.result.Result.Insts.CoreOpsTry.branch, core.option.Option.is_none]

private abbrev blankSource := RwLogVerified.NativeBlankPlan.program

private theorem checked_blank :
    rwlog_validation_source.validation.validate_structure blankSource .Zero = .ok (.Ok ()) := by
  open RwLogVerified.NativeValidationEntry in
  have scan := validate_structure_spec blankSource .Zero []
    (by simp only [exprCost]; scalar_tac) (by simp [CallsFit, decodeExpr, RwLog.RelOf.calls])
    (by simp [blankSource, RwLogVerified.NativeBlankPlan.program])
    (by simp [blankSource, RwLogVerified.NativeBlankPlan.program])
    (by simp [blankSource, RwLogVerified.NativeBlankPlan.program])
  obtain ⟨result, returned, exactCheck⟩ := returns scan
  rw [returned, exactCheck.mpr (by rfl)]

private theorem prepare_no_sorts (plan : rwlog_native_graph.plan.Plan)
    (budget : rwlog.validation.ValidationBudget) (noneDeclared : plan.sorts.val = []) :
    ∃ sorts, rwlog.validation.prepare_sorts plan budget = .ok (.Ok sorts) := by
  have room : 1 ≤ U32.max ∨ 1 ≤ Usize.max := by right; scalar_tac
  have noSorts : (alloc.vec.Vec.deref plan.sorts).val = [] := by
    simpa [alloc.vec.Vec.deref] using noneDeclared
  simp [rwlog.validation.prepare_sorts, rwlog_native_graph.plan.Plan.sort_declarations,
    rwlog_native_graph.plan.Plan.impl.arena, rwlog_native_graph.arena.Arena.symbol_count,
    rwlog_native_graph.arena.Arena.symbol_id, native_storage.IndexSharedNameUsize.get_spelling,
    native_storage.Model.get, rwlog.validation.prepare_sorts_on, core.slice.Slice.is_empty,
    noSorts, rwlog.validation.PreparedSorts.impl.empty,
    rwlog.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap.empty,
    std.collections.hash.map.HashMapKVRandomStateGlobal.new, rwlog.validation.singleton_state,
    alloc.vec.Vec.push, alloc.vec.Vec.with_capacity, room]

open RwLogVerified.NativeBlankPlan in
/-- One actual public advance of a blank program's zero query returns Complete
and no rows, with its root denotation equal to the language reference. -/
theorem start_blank_zero_complete
    (budget : rwlog.validation.ValidationBudget) (space : StartupRoom = true) :
    ∃ query final, start RwLogVerified.NativeBlankPlan.program .Zero budget = .ok (.Ok query) ∧
      query.advance 1#usize = .ok
        ({ status := .Complete, spent := 1#usize, emitted := { start := 0#usize, «end» := 0#usize } }, final) ∧
      (∃ rows, final.answers = .ok rows ∧ rows.val = []) ∧
      ∀ (P : RwLog.Program) (M : RwLog.Interp) (names : Nat → RwLog.Sym) (σ : RwLogAnswers.Assignment),
        RwLogVerified.NativeObservation.rootDenotation M names final σ ↔
          (σ 0, σ 1) ∈ P.semAt M .zero := by
  obtain ⟨sorts, sorted⟩ := prepare_no_sorts plan budget no_sorts
  obtain ⟨result, actual, query, ready, startup⟩ := returns (start_new_spec program .Zero budget
    checked_blank compiled sorted)
  subst result
  have selected := prepare_marked_empty plan root_empty rfl rfl
  obtain ⟨final, advanced, noRows⟩ := query.advance_fresh_empty startup space no_ports root_empty selected
  obtain ⟨rows, read, agrees⟩ := returns (Query.answers_readout final)
  refine ⟨query, final, actual, advanced, ⟨rows, read, agrees.trans noRows⟩, ?_⟩
  intro P M names σ
  change (∃ row ∈ final.rootRows, RwLogVerified.NativeObservation.answerDenotation M names final row σ) ↔ False
  simp [noRows]

end rwlog_engine
