import RwlogEngine.Entry

open Aeneas Aeneas.Std Result

noncomputable section

namespace rwlog_engine

abbrev StartupWork := rwlog_agenda.producer.Work rwlog_native_answers.AnswerJob
  (rwlog_agenda.publication.RowPublication (alloc.sync.Arc rwlog_native_answers.Answer))
  (rwlog_agenda.reduction.ReductionJob row_constraints.RowReduction) rwlog_term.view.JoinHead

abbrev StartupTicket := rwlog_agenda.queue.Ticketed StartupWork
abbrev NativeDemand := rwlog_native_graph.activation.Demand
abbrev NativeEngine := engine.Engine engine.StdStorage (List (NativeDemand × Usize))
  (List StartupTicket) (List Usize)
abbrev NativeSorts := rwlog.validation.PreparedSorts (List (U32 × Usize))

/-- The initial demand selects the compiled root and binds neither coordinate. -/
def rootDemand (plan : rwlog_native_graph.plan.Plan) : NativeDemand :=
  ⟨plan.root, ⟨none, none⟩⟩

/-- The two resource checks reached when opening the first table. -/
def StartupRoom : Bool :=
  StdStorage.allocationAllowed .vector engine.Table 0 1 &&
  StdStorage.allocationAllowed .hashMap (NativeDemand × Usize) 0 1

private abbrev firstDebt : rwlog_agenda.Outstanding :=
  ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩

private def initialTickets (build : Bool) : List StartupTicket :=
  [⟨0#u64, .Activate 0#usize⟩] ++ if build then [⟨1#u64, .BuildCompletion⟩] else []

private def initialCursor (build : Bool) : U64 := if build then 2#u64 else 1#u64

/-- The physical table is open and holds exactly its queued activation. -/
structure InitialTable (demand : NativeDemand) (table : engine.Table) : Prop where
  key : table.demand = demand
  inputs : table.inputs = .Independent
  producer : table.producer = ⟨false, 1#usize, 0#u64⟩
  closure : table.closure_requested = false
  rows : table.rows.val = []
  readers : table.readers.val = []
  index : table.index.leaves.val = [none] ∧ table.index.edges = []
  joins : table.left_seen = 0#usize ∧ table.right_seen = 0#usize ∧
    table.left_index.buckets = [] ∧ table.right_index.buckets = []

private abbrev directory :=
  nativeStorage.rwlog_agendaregistryDemandMapSelf_DirectoryDemandInst

private abbrev agenda :=
  nativeStorage.EngineQueueSelf_AgendaTicketedWorkAnswerJobRowPublicationArcAnswerReductionJobRowReductionJoinHeadInst.rwlog_agendaqueueFifoInst

private abbrev entries := engine.Table.Insts.Rwlog_agendaRegistryTableEntryDemand

private def KernelAt (key : NativeDemand) (build : Bool)
    (out : (Option Usize × core.result.Result Unit rwlog_agenda.producer.ProducerError) ×
      alloc.vec.Vec engine.Table × List (NativeDemand × Usize) × rwlog_agenda.Outstanding ×
      List StartupTicket × U64) : Prop :=
  let (result, tables, ids, debt, queued, cursor) := out
  if StartupRoom then
    result = (some 0#usize, .Ok ()) ∧ (∃ table, tables.val = [table] ∧ InitialTable key table) ∧
      ids = [(key, 0#usize)] ∧ debt = { firstDebt with activations := 1#usize } ∧
      queued = initialTickets build ∧ cursor = initialCursor build
  else
    result = (none, .Err .Capacity) ∧ tables.val = [] ∧ ids = [] ∧ debt = firstDebt ∧
      queued = [] ∧ cursor = 0#u64

theorem initial_table (key : NativeDemand) :
    entries.empty key ⦃ table => InitialTable key table ⦄ := by
  have room : 1 ≤ U32.max ∨ 1 ≤ Usize.max := by right; scalar_tac
  simp [engine.Table.Insts.Rwlog_agendaRegistryTableEntryDemand.empty,
    rwlog_agenda.publication.RowIndex.Insts.CoreDefaultDefault.default,
    join_index.HeadIndex.Insts.CoreDefaultDefault.default,
    alloc.vec.Vec.push, alloc.vec.Vec.new,
    std.collections.hash.map.HashMapKVRandomStateGlobal.new,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
    room]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

private theorem zero_usize_add : Usize.checked_add 0#usize 1#usize = some 1#usize := by
  have spec := Usize.checked_add_bv_spec 0#usize 1#usize
  cases added : Usize.checked_add 0#usize 1#usize with
  | none =>
    rw [added] at spec
    scalar_tac
  | some value =>
    rw [added] at spec
    exact congrArg some (UScalar.eq_of_val_eq (by simpa using spec.2.1))

private theorem zero_u64_add : U64.checked_add 0#u64 1#u64 = some 1#u64 := by rfl

private theorem one_u64_add : U64.checked_add 1#u64 1#u64 = some 2#u64 := by rfl

set_option linter.unusedSimpArgs false in
private theorem initial_kernel (key : NativeDemand) (build : Bool) :
    rwlog_agenda.producer.start_query rwlog_graph.activation.Demand.Insts.CoreMarkerCopy
      entries directory agenda key build (alloc.vec.Vec.new engine.Table)
      [] firstDebt [] 0#u64 ⦃ out => KernelAt key build out ⦄ := by
  unfold rwlog_agenda.producer.start_query rwlog_agenda.registry.demand_active
    rwlog_agenda.registry.demand
  have oneFits : 1 ≤ Usize.max := by scalar_tac
  have ticketRoom : (0#u64) ≠ core.num.U64.MAX := by decide
  have slotRoom : (0#usize) ≠ core.num.Usize.MAX := by scalar_tac
  have slotZero (h : 0 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 0 h = 0#usize :=
    UScalar.eq_of_val_eq rfl
  have room : 0 < U32.max ∨ 0 < Usize.max := Or.inr (by omega)
  cases v : StdStorage.allocationAllowed .vector engine.Table 0 1 <;>
    cases h : StdStorage.allocationAllowed .hashMap (NativeDemand × Usize) 0 1 <;>
    cases build <;>
    simp [std.collections.hash.map.HashMapKeyUsizeRandomStateGlobal.Insts.Rwlog_agendaRegistryDemandMap.find,
      std.collections.hash.map.HashMap.get, _root_.std.collections.hash.map.HashMap.get,
      StdStorage.lookup, core.option.OptionShared0T.copied, Std.lift,
      zero_usize_add, zero_u64_add, one_u64_add, ticketRoom, slotRoom, slotZero,
      engine.Table.Insts.Rwlog_agendaRegistryTableEntryDemand.reserve_one,
      std.collections.hash.map.HashMapKeyUsizeRandomStateGlobal.Insts.Rwlog_agendaRegistryDemandMap.reserve_one,
      std.collections.hash.map.HashMap.try_reserve, _root_.std.collections.hash.map.HashMap.try_reserve,
      alloc.vec.Vec.try_reserve, StdStorage.reserve, core.result.Result.is_ok, oneFits, v, h,
      std.collections.hash.map.HashMapKeyUsizeRandomStateGlobal.Insts.Rwlog_agendaRegistryDemandMap.record,
      std.collections.hash.map.HashMap.insert, _root_.std.collections.hash.map.HashMap.insert, StdStorage.insert,
      rwlog_agenda.queue.schedule,
      rwlog_agenda.producer.Work.Insts.Rwlog_agendaRegistryActivateWork.activate,
      alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo.append,
      alloc.collections.vec_deque.VecDeque.push_back, alloc.vec.Vec.push, room,
      KernelAt, StartupRoom, initialTickets, initialCursor]
  all_goals
    apply WP.spec_bind (initial_table key)
    intro table ready
    simp [ready, one_u64_add]

/-- Native completion starts in Build exactly when the compiled plan has ports. -/
structure InitialCompletion (plan : rwlog_native_graph.plan.Plan)
    (completion : Option engine.CompletionSearch) : Prop where
  needed : completion.isSome = !plan.completion_ports.val.isEmpty
  seed : ∀ search, completion = some search →
    search.phase = .Build ∧ search.layers.previous.val = [] ∧
    search.layers.current.val = [] ∧ search.layers.source_has_call.val = [] ∧
    search.layers.hole = none

private theorem completion_seed (plan : rwlog_native_graph.plan.Plan) :
    (do
      let layers ← rwlog_native_graph.plan.Plan.completion_layers plan
      match layers with
      | none => ok none
      | some ls => ok (some ({ layers := ls, phase := .Build } : engine.CompletionSearch)))
    ⦃ completion => InitialCompletion plan completion ⦄ := by
  cases ports : plan.completion_ports.val with
  | nil =>
    simp [rwlog_native_graph.plan.Plan.completion_layers, alloc.vec.Vec.is_empty,
      alloc.vec.Vec.length, ports]
    exact ⟨by simp [ports], fun _ impossible => by cases impossible⟩
  | cons head tail =>
    simp [rwlog_native_graph.plan.Plan.completion_layers, alloc.vec.Vec.is_empty,
      alloc.vec.Vec.length, ports, rwlog_native_graph.open_calls.CompletionLayers.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      _root_.core.option.Option.Insts.CoreDefaultDefault.default]
    refine ⟨by simp [ports], ?_⟩
    intro search atSearch
    cases Option.some.inj atSearch
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- An unsuccessful startup leaves no physical root, issued ticket, or producer debt. -/
structure VacantStartup (state : NativeEngine) (error : engine.EngineError) : Prop where
  failure : state.failure = some error
  root : state.root = none
  tables : state.tables.val = []
  directory : state.table_ids = []
  agenda : state.pending = []
  cursor : state.next_ticket = 0#u64
  debt : state.outstanding = firstDebt

/-- A successful startup installs slot zero and owns only its activation.
A completion build, when needed, is queued behind that activation. -/
structure OpenStartup (state : NativeEngine) : Prop where
  healthy : state.failure = none
  root : state.root = some 0#usize
  directory : state.table_ids = [(rootDemand state.plan, 0#usize)]
  table : ∃ table, state.tables.val = [table] ∧ InitialTable (rootDemand state.plan) table
  agenda : state.pending = initialTickets state.completion.isSome
  cursor : state.next_ticket = initialCursor state.completion.isSome
  debt : state.outstanding = { firstDebt with activations := 1#usize }

/-- The fields returned by the actual constructor before any credit is spent. -/
structure StartupAt (plan : rwlog_native_graph.plan.Plan) (sorts : NativeSorts)
    (state : NativeEngine) : Prop where
  captures : state.plan = plan ∧ state.sorts = sorts
  ground : state.ground_states = some []
  closure : state.closure_probe = none ∧ state.closure_waiting = [] ∧ state.closure_scheduled = false
  first : state.first_ticket = 0#u64
  completion : InitialCompletion plan state.completion
  outcome : if plan.root < alloc.vec.Vec.len plan.nodes then
      if StartupRoom then OpenStartup state else VacantStartup state .Capacity
    else VacantStartup state .InvalidPlan

private theorem initial_ground :
    validation.GroundStates.Insts.CoreDefaultDefault.default
      std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.RwlogValidationGroundStorage =
    .ok (some []) := by
  simp [validation.GroundStates.Insts.CoreDefaultDefault.default,
    validation.groundDictionary, validation.mapDictionary,
    rwlog.validation.GroundStates.Insts.CoreDefaultDefault.default,
    rwlog.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap.empty,
    _root_.std.collections.hash.map.HashMapKVRandomStateGlobal.new]

private theorem initial_directory :
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
      NativeDemand Usize std.hash.random.RandomState.Insts.CoreDefaultDefault = .ok [] := by
  simp [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    std.hash.random.RandomState.Insts.CoreDefaultDefault.default]

private theorem initial_debt :
    rwlog_agenda.Outstanding.Insts.CoreDefaultDefault.default = .ok firstDebt := rfl

/-- Native startup either selects and schedules its exact root, or records a
failure before publishing any registry entry or agenda credit. -/
theorem engine.Engine.new_spec (plan : rwlog_native_graph.plan.Plan) (sorts : NativeSorts) :
    engine.Engine.new nativeStorage plan sorts ⦃ state => StartupAt plan sorts state ⦄ := by
  unfold engine.Engine.new
  simp only [rwlog_native_graph.plan.Plan.root_instruction, Std.bind_ok]
  rw [← Std.bind_assoc]
  refine WP.spec_bind (completion_seed plan) ?_
  intro completion prepared
  simp only [initial_ground, initial_directory, initial_debt,
    alloc.collections.vec_deque.VecDequeTGlobal.Insts.CoreDefaultDefault.default, Std.bind_ok]
  unfold engine.Engine.check_node
  simp only [rwlog_native_graph.plan.Plan.instruction_count, Std.bind_ok]
  by_cases valid : plan.root < alloc.vec.Vec.len plan.nodes
  · simp only [ite_eq_left valid, Std.bind_ok]
    have emptyKey : rwlog_graph.demand.GroundKey.Insts.CoreDefaultDefault.default =
        .ok (⟨none, none⟩ : rwlog_native_graph.demand.GroundKey) := by
      simp [rwlog_graph.demand.GroundKey.Insts.CoreDefaultDefault.default,
        core.option.Option.Insts.CoreDefaultDefault.default]
    simp only [emptyKey, Std.bind_ok]
    refine WP.spec_bind (initial_kernel (rootDemand plan) completion.isSome) ?_
    rintro ⟨⟨root, started⟩, tables, ids, debt, pending, cursor⟩ receipt
    by_cases room : StartupRoom = true
    · simp only [KernelAt, ite_eq_left room] at receipt
      rcases receipt with ⟨returned, chosen, indexed, charged, queued, frontier⟩
      cases returned
      refine (WP.spec_ok _).mpr ⟨⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, rfl, prepared, ?_⟩
      simpa only [ite_eq_left valid, ite_eq_left room] using
        (show OpenStartup _ from ⟨rfl, rfl, indexed, chosen, queued, frontier, charged⟩)
    · simp only [KernelAt, ite_eq_right room] at receipt
      rcases receipt with ⟨returned, noTables, noIds, noDebt, noWork, noTickets⟩
      cases returned
      have mapped :
          engine.producer_error .Capacity ⦃ error => error = .Capacity ⦄ :=
        (WP.spec_ok _).mpr rfl
      refine WP.spec_bind mapped ?_
      intro error same
      subst error
      refine (WP.spec_ok _).mpr ⟨⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, rfl, prepared, ?_⟩
      simp only [ite_eq_left valid, ite_eq_right room]
      exact ⟨rfl, rfl, noTables, noIds, noWork, noTickets, noDebt⟩
  · simp only [ite_eq_right valid, Std.bind_ok]
    refine (WP.spec_ok _).mpr ⟨⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl⟩, rfl, prepared, ?_⟩
    simp only [ite_eq_right valid]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A returned state with no latched error has the installed root and its tickets. -/
theorem StartupAt.opened {plan : rwlog_native_graph.plan.Plan} {sorts : NativeSorts}
    {state : NativeEngine} (started : StartupAt plan sorts state) (healthy : state.failure = none) :
    OpenStartup state := by
  have outcome := started.outcome
  split at outcome
  · split at outcome
    · exact outcome
    · exact False.elim (by simpa [healthy] using outcome.failure)
  · exact False.elim (by simpa [healthy] using outcome.failure)

/-- Successful source validation and sort preparation pass the exact newly
compiled plan to native startup. -/
theorem start_new_spec (program : rwlog_native_graph.source.SourceProgram)
    (query : rwlog_native_graph.source.Expr) (budget : rwlog.validation.ValidationBudget)
    {plan : rwlog_native_graph.plan.Plan} {sorts : NativeSorts}
    (checked : rwlog_validation_source.validation.validate_structure program query = .ok (.Ok ()))
    (lowered : rwlog_native_graph.plan.Plan.compile program query = .ok plan)
    (prepared : rwlog.validation.prepare_sorts plan budget = .ok (.Ok sorts)) :
    start program query budget ⦃ result => ∃ created, result = .Ok created ∧
      StartupAt plan sorts created.engine ⦄ := by
  simp only [start, checked, lowered, prepared, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  refine WP.spec_bind (engine.Engine.new_spec plan sorts) ?_
  intro state initialized
  exact (WP.spec_ok _).mpr ⟨⟨state⟩, rfl, initialized⟩

/-- A successful public start comes from the actual source scanner, compiler
    and sort preparation and installs their exact plan and membership table. -/
theorem start_success {program : rwlog_native_graph.source.SourceProgram}
    {query : rwlog_native_graph.source.Expr} {budget : rwlog.validation.ValidationBudget}
    {created : Query} (execution : start program query budget = .ok (.Ok created)) :
    ∃ plan sorts, rwlog_validation_source.validation.validate_structure program query = .ok (.Ok ()) ∧
      rwlog_native_graph.plan.Plan.compile program query = .ok plan ∧
      rwlog.validation.prepare_sorts plan budget = .ok (.Ok sorts) ∧
      StartupAt plan sorts created.engine := by
  unfold start at execution
  obtain ⟨checked, source, execution⟩ := returnedBind execution
  cases checked with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at execution
  | Ok passed =>
    cases passed
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at execution
    obtain ⟨plan, lowered, execution⟩ := returnedBind execution
    obtain ⟨prepared, sorted, execution⟩ := returnedBind execution
    cases prepared with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at execution
    | Ok sorts =>
      simp only [Std.bind_ok] at execution
      obtain ⟨state, run, packaged⟩ := returnedBind execution
      have next : ({ engine := state } : Query) = created := by
        cases Result.ok_injective packaged
        rfl
      subst created
      have initialized := engine.Engine.new_spec plan sorts
      rw [run, WP.spec_ok] at initialized
      exact ⟨plan, sorts, source, lowered, sorted, initialized⟩

end rwlog_engine
