import RwlogEngine.Start
import RwlogNativeAnswers.StorageLaw
import RwLogVerified.NativeObservation
import RwLogVerified.RuntimeRegistry

open Aeneas Aeneas.Std Result rwlog_engine

namespace RwLogVerified.NativeDirectory

noncomputable section

abbrev Demand := NativeDemand
abbrev GroundKey := rwlog_native_graph.demand.GroundKey
abbrev Directory := List (Demand × Usize)
abbrev Tables := alloc.vec.Vec engine.Table
abbrev Queue := List StartupTicket
abbrev Outcome := Option Usize × Tables × Directory × Usize × Queue × U64

instance : DecidableEq GroundKey := fun left right =>
  decidable_of_iff (left.first = right.first ∧ left.second = right.second) (by cases left; cases right; simp)

private instance : DecidableEq Demand := fun left right =>
  decidable_of_iff (left.instruction = right.instruction ∧ left.key = right.key) (by cases left; cases right; simp)

private theorem binding_eq (lhs rhs : Option (Usize × Usize)) :
    rwlog_graph.demand.same_binding lhs rhs = .ok (decide (lhs = rhs)) := by
  cases lhs with
  | none => cases rhs <;> rfl
  | some lhs =>
    cases rhs with
    | none => rfl
    | some rhs =>
      obtain ⟨leftSlot, leftTerm⟩ := lhs
      obtain ⟨rightSlot, rightTerm⟩ := rhs
      by_cases same : leftSlot = rightSlot <;> simp [rwlog_graph.demand.same_binding, same]

theorem key_eq (lhs rhs : GroundKey) :
    rwlog_graph.demand.GroundKey.Insts.CoreCmpPartialEqGroundKey.eq lhs rhs = .ok (decide (lhs = rhs)) := by
  obtain ⟨first, second⟩ := lhs
  obtain ⟨otherFirst, otherSecond⟩ := rhs
  by_cases same : first = otherFirst <;>
    simp [rwlog_graph.demand.GroundKey.Insts.CoreCmpPartialEqGroundKey.eq, binding_eq, same]

private theorem demand_eq (lhs rhs : Demand) :
    rwlog_graph.activation.Demand.Insts.CoreCmpPartialEqDemand.eq lhs rhs = .ok (decide (lhs = rhs)) := by
  obtain ⟨instruction, key⟩ := lhs
  obtain ⟨otherInstruction, otherKey⟩ := rhs
  by_cases same : instruction = otherInstruction <;>
    simp [rwlog_graph.activation.Demand.Insts.CoreCmpPartialEqDemand.eq, key_eq, same]

/-- Read the checked native HashMap abstraction by concrete demand equality. -/
def lookup (demand : Demand) : Directory → Option Usize
  | [] => none
  | (entry, slot) :: remaining => if demand = entry then some slot else lookup demand remaining

private abbrev directory := nativeStorage.rwlog_agendaregistryDemandMapSelf_DirectoryDemandInst
private abbrev entries := engine.Table.Insts.Rwlog_agendaRegistryTableEntryDemand
private abbrev agenda :=
  nativeStorage.EngineQueueSelf_AgendaTicketedWorkAnswerJobRowPublicationArcAnswerReductionJobRowReductionJoinHeadInst.rwlog_agendaqueueFifoInst
private abbrev activation :=
  rwlog_engine.rwlog_agenda.producer.Work.Insts.Rwlog_agendaRegistryActivateWork rwlog_native_answers.AnswerJob
    (rwlog_engine.rwlog_agenda.publication.RowPublication (alloc.sync.Arc rwlog_native_answers.Answer))
    (rwlog_engine.rwlog_agenda.reduction.ReductionJob row_constraints.RowReduction) rwlog_engine.rwlog_term.view.JoinHead
private abbrev copyDemand := rwlog_graph.activation.Demand.Insts.CoreMarkerCopy
private abbrev eqDemand := rwlog_graph.activation.Demand.Insts.CoreCmpEq

private theorem map_get (demand : Demand) (ids : Directory) :
    StdStorage.lookup (core.borrow.Borrow.Blanket Demand) eqDemand demand ids = .ok (lookup demand ids) := by
  induction ids with
  | nil => rfl
  | cons entry remaining ih =>
    obtain ⟨key, slot⟩ := entry
    by_cases same : demand = key <;>
      simp [StdStorage.lookup, core.borrow.Borrow.Blanket.borrow, demand_eq, lookup, same, ih]

theorem find_spec (ids : Directory) (demand : Demand) :
    directory.find ids demand = .ok (lookup demand ids) := by
  simp [std.collections.hash.map.HashMapKeyUsizeRandomStateGlobal.Insts.Rwlog_agendaRegistryDemandMap.find,
    rwlog_engine.std.collections.hash.map.HashMap.get, _root_.std.collections.hash.map.HashMap.get,
    map_get, core.option.OptionShared0T.copied]

private theorem insert_absent (ids : Directory) (demand : Demand) (slot : Usize)
    (absent : lookup demand ids = none) :
    StdStorage.insert eqDemand demand slot ids = .ok (none, ids ++ [(demand, slot)]) := by
  induction ids with
  | nil => rfl
  | cons entry remaining ih =>
    obtain ⟨key, old⟩ := entry
    have fresh : demand ≠ key := by
      intro same
      simp [lookup, same] at absent
    have tail : lookup demand remaining = none := by simpa [lookup, fresh] using absent
    simp [StdStorage.insert, demand_eq, fresh, ih tail]

theorem record_fresh (ids : Directory) (demand : Demand) (slot : Usize) (absent : lookup demand ids = none) :
    directory.record ids demand slot = .ok (ids ++ [(demand, slot)]) := by
  simp [std.collections.hash.map.HashMapKeyUsizeRandomStateGlobal.Insts.Rwlog_agendaRegistryDemandMap.record,
    rwlog_engine.std.collections.hash.map.HashMap.insert, _root_.std.collections.hash.map.HashMap.insert,
    insert_absent ids demand slot absent]

/-- Successful native registrations and failed capacity checks are observable
    at the exact counter, table, map, and FIFO boundary. -/
inductive DemandAt (demand : Demand) (tables : Tables) (ids : Directory) (activations : Usize)
    (pending : Queue) (ticket : U64) : Outcome → Prop where
  | known (slot : Usize) (found : lookup demand ids = some slot) :
      DemandAt demand tables ids activations pending ticket (some slot, tables, ids, activations, pending, ticket)
  | refused (absent : lookup demand ids = none) :
      DemandAt demand tables ids activations pending ticket (none, tables, ids, activations, pending, ticket)
  | fresh (after : Tables) (table : engine.Table) (owed : Usize) (next : U64)
      (absent : lookup demand ids = none) (apps : Usize.checked_add activations 1#usize = some owed)
      (ticketed : U64.checked_add ticket 1#u64 = some next)
      (initial : InitialTable demand table) (appends : after.val = tables.val ++ [table]) :
      DemandAt demand tables ids activations pending ticket
        (some tables.len, after, ids ++ [(demand, tables.len)], owed, pending ++ [⟨ticket, .Activate tables.len⟩], next)

private theorem reserve_tables (tables : Tables) :
    ∃ status, entries.reserve_one tables = .ok (status, tables) := by
  obtain ⟨status, reserve⟩ := StdStorage.reserve_payload .vector engine.Table tables tables.val.length 1#usize
  cases status <;> simp [engine.Table.Insts.Rwlog_agendaRegistryTableEntryDemand.reserve_one,
    alloc.vec.Vec.try_reserve, reserve, core.result.Result.is_ok]

private theorem reserve_directory (ids : Directory) :
    ∃ status, directory.reserve_one ids = .ok (status, ids) := by
  obtain ⟨status, reserve⟩ := StdStorage.reserve_payload .hashMap (Demand × Usize) ids ids.length 1#usize
  cases status <;> simp [std.collections.hash.map.HashMapKeyUsizeRandomStateGlobal.Insts.Rwlog_agendaRegistryDemandMap.reserve_one,
    rwlog_engine.std.collections.hash.map.HashMap.try_reserve, _root_.std.collections.hash.map.HashMap.try_reserve,
    reserve, core.result.Result.is_ok]

private theorem schedule_activate (pending : Queue) (slot : Usize) (ticket : U64)
    (room : ticket ≠ core.num.U64.MAX) :
    ∃ next, U64.checked_add ticket 1#u64 = some next ∧
      rwlog_engine.rwlog_agenda.queue.schedule agenda pending ticket (rwlog_engine.rwlog_agenda.producer.Work.Activate slot : StartupWork) =
        .ok (some next, pending ++ [⟨ticket, .Activate slot⟩]) := by
  have checked := U64.checked_add_bv_spec ticket 1#u64
  cases added : U64.checked_add ticket 1#u64 with
  | none =>
    rw [added] at checked
    have maximum : ticket.val = U64.max := by scalar_tac
    exact (room (UScalar.eq_of_val_eq (by rw [maximum, U64.max_eq]; rfl))).elim
  | some next =>
    refine ⟨next, rfl, ?_⟩
    simp [rwlog_engine.rwlog_agenda.queue.schedule, added, Std.lift,
      alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo.append,
      alloc.collections.vec_deque.VecDeque.push_back]

private inductive ResolvedAt (demand : Demand) (tables : Tables) (ids : Directory)
    (activations : Usize) (ticket : U64) : Option rwlog_engine.rwlog_agenda.registry.Resolved × Tables × Directory → Prop where
  | known (slot : Usize) (found : lookup demand ids = some slot) :
    ResolvedAt demand tables ids activations ticket (some (.Known slot), tables, ids)
  | refused (absent : lookup demand ids = none) :
    ResolvedAt demand tables ids activations ticket (none, tables, ids)
  | fresh (after : Tables) (table : engine.Table) (owed : Usize) (absent : lookup demand ids = none)
      (adds : Usize.checked_add activations 1#usize = some owed) (ticketRoom : ticket ≠ core.num.U64.MAX)
      (initial : InitialTable demand table) (appends : after.val = tables.val ++ [table]) :
    ResolvedAt demand tables ids activations ticket
      (some (.Opened tables.len owed), after, ids ++ [(demand, tables.len)])

private theorem demand_spec (demand : Demand) (tables : Tables) (ids : Directory) (activations : Usize) (ticket : U64) :
    rwlog_engine.rwlog_agenda.registry.demand copyDemand entries directory demand tables ids activations ticket ⦃
      ResolvedAt demand tables ids activations ticket ⦄ := by
  unfold rwlog_engine.rwlog_agenda.registry.demand
  rw [find_spec, Std.bind_ok]
  cases found : lookup demand ids with
  | some slot => exact (WP.spec_ok _).mpr (ResolvedAt.known slot found)
  | none =>
    simp only [Std.lift, Std.bind_ok]
    cases added : Usize.checked_add activations 1#usize with
    | none => exact (WP.spec_ok _).mpr (ResolvedAt.refused found)
    | some owed =>
      by_cases ticketFull : ticket = core.num.U64.MAX
      · have refused : ResolvedAt demand tables ids activations ticket (none, tables, ids) := .refused found
        simpa [ticketFull] using refused
      · by_cases slotsFull : tables.len = core.num.Usize.MAX
        · have refused : ResolvedAt demand tables ids activations ticket (none, tables, ids) := .refused found
          simpa [ticketFull, slotsFull] using refused
        · obtain ⟨tableRoom, reservingTables⟩ := reserve_tables tables
          obtain ⟨mapRoom, reservingMap⟩ := reserve_directory ids
          have room : tables.val.length < Usize.max := by
            have bounded := tables.property
            have neq : tables.val.length ≠ Usize.max := fun eq => slotsFull (UScalar.eq_of_val_eq eq)
            omega
          simp only [ite_eq_right ticketFull, ite_eq_right slotsFull]
          change WP.spec (Std.bind (entries.reserve_one tables) _) _
          rw [reservingTables, Std.bind_ok]
          cases tableRoom with
          | false => exact (WP.spec_ok _).mpr (ResolvedAt.refused found)
          | true =>
            change WP.spec (Std.bind (directory.reserve_one ids) _) _
            rw [reservingMap, Std.bind_ok]
            cases mapRoom with
            | false => exact (WP.spec_ok _).mpr (ResolvedAt.refused found)
            | true =>
              change WP.spec (Std.bind (entries.empty demand) _) _
              refine WP.spec_bind (initial_table demand) fun table initialized => ?_
              change WP.spec (Std.bind (directory.record ids demand tables.len) _) _
              rw [record_fresh ids demand tables.len found, Std.bind_ok]
              refine WP.spec_bind (alloc.vec.Vec.push_spec tables table room) fun after appended => ?_
              exact (WP.spec_ok _).mpr (.fresh after table owed found added ticketFull initialized appended)

/-- The Engine's concrete directory reuses a known slot verbatim. A new slot
    appends one initialized table and exactly one activation to the FIFO. -/
theorem demand_active_spec (demand : Demand) (tables : Tables) (ids : Directory) (activations : Usize)
    (pending : Queue) (ticket : U64) :
    rwlog_engine.rwlog_agenda.registry.demand_active copyDemand entries directory activation agenda
      demand tables ids activations pending ticket ⦃ DemandAt demand tables ids activations pending ticket ⦄ := by
  unfold rwlog_engine.rwlog_agenda.registry.demand_active
  refine WP.spec_bind (demand_spec demand tables ids activations ticket) fun observed receipt => ?_
  cases receipt with
  | known slot found => exact (WP.spec_ok _).mpr (DemandAt.known slot found)
  | refused absent => exact (WP.spec_ok _).mpr (DemandAt.refused absent)
  | fresh after table owed absent added ticketRoom initialized appended =>
    obtain ⟨next, addedTicket, queued⟩ := schedule_activate pending tables.len ticket ticketRoom
    simp [rwlog_engine.rwlog_agenda.producer.Work.Insts.Rwlog_agendaRegistryActivateWork.activate, queued]
    exact .fresh after table owed next absent added addedTicket initialized appended

/-- The real directory points back to precisely the table carrying the same
    concrete Demand. In particular, duplicate producer keys are impossible. -/
def DirectoryAt (tables : Tables) (ids : Directory) : Prop :=
  RuntimeRegistry.At (fun demand => lookup demand ids) (tables.val.map engine.Table.demand)

private theorem lookup_append (demand : Demand) (before after : Directory) :
    lookup demand (before ++ after) = (lookup demand before).or (lookup demand after) := by
  induction before with
  | nil => rfl
  | cons entry tail ih =>
    obtain ⟨key, slot⟩ := entry
    by_cases same : demand = key <;> simp [lookup, same, ih]

theorem DirectoryAt.unique {tables : Tables} {ids : Directory} (directory : DirectoryAt tables ids)
    {demand : Demand} {left right : Usize}
    (lhs : (tables.val.map engine.Table.demand)[left.val]? = some demand)
    (rhs : (tables.val.map engine.Table.demand)[right.val]? = some demand) : left = right :=
  Option.some.inj (((directory demand left).mpr lhs).symm.trans ((directory demand right).mpr rhs))

theorem DirectoryAt.empty : DirectoryAt (alloc.vec.Vec.new engine.Table) [] := by
  intro demand slot
  simp [lookup, alloc.vec.Vec.new]

/-- The concrete startup directory contains exactly the initial table key. -/
theorem DirectoryAt.startup {state : NativeEngine} (opened : OpenStartup state) :
    DirectoryAt state.tables state.table_ids := by
  obtain ⟨table, tables, initial⟩ := opened.table
  unfold DirectoryAt
  rw [tables, opened.directory]
  simp only [List.map_cons, List.map_nil, initial.key]
  exact RuntimeRegistry.append_directory (key := rootDemand state.plan) (table := 0#usize)
    DirectoryAt.empty rfl (by simp [lookup]) rfl
    (by intro prior distinct; simp [lookup, distinct])

theorem DemandAt.directory {demand : Demand} {tables : Tables} {ids : Directory} {activations : Usize}
    {pending : Queue} {ticket : U64} {out : Outcome}
    (receipt : DemandAt demand tables ids activations pending ticket out)
    (before : DirectoryAt tables ids) : DirectoryAt out.2.1 out.2.2.1 := by
  cases receipt with
  | known | refused => exact before
  | fresh after table owed next absent _ _ initial appended =>
    unfold DirectoryAt
    simp only [appended, List.map_append, List.map_cons, List.map_nil, initial.key]
    apply RuntimeRegistry.append_directory before absent (table := tables.len)
    · simp [lookup_append, absent, lookup]
    · simp [alloc.vec.Vec.len]
    · intro previous distinct
      simp [lookup_append, lookup, distinct]

theorem DemandAt.keeps_tables {demand : Demand} {tables : Tables} {ids : Directory} {activations : Usize}
    {pending : Queue} {ticket : U64} {out : Outcome}
    (receipt : DemandAt demand tables ids activations pending ticket out) : tables.val <+: out.2.1.val := by
  cases receipt with
  | known | refused => exact List.prefix_rfl
  | fresh _ table _ _ _ _ _ _ appended => exact ⟨[table], appended.symm⟩

theorem DemandAt.resolved {demand : Demand} {tables : Tables} {ids : Directory} {activations : Usize}
    {pending : Queue} {ticket : U64} {out : Outcome}
    (receipt : DemandAt demand tables ids activations pending ticket out) (before : DirectoryAt tables ids)
    {slot : Usize} (selected : out.1 = some slot) :
    lookup demand out.2.2.1 = some slot ∧ (out.2.1.val.map engine.Table.demand)[slot.val]? = some demand := by
  have directory := receipt.directory before
  suffices found : lookup demand out.2.2.1 = some slot from ⟨found, (directory demand slot).mp found⟩
  cases receipt with
  | known index found => exact found.trans selected
  | refused => cases selected
  | fresh _ _ _ _ absent _ _ _ _ => simpa [lookup_append, absent, lookup] using selected

/-- The exact Rust registration preserves the directory's bijection and the
    entire prefix of physical tables, in addition to its exact queue receipt. -/
theorem demand_active_directory (demand : Demand) (tables : Tables) (ids : Directory) (activations : Usize)
    (pending : Queue) (ticket : U64) (before : DirectoryAt tables ids) :
    rwlog_engine.rwlog_agenda.registry.demand_active copyDemand entries directory activation agenda
      demand tables ids activations pending ticket ⦃ out =>
      DemandAt demand tables ids activations pending ticket out ∧ DirectoryAt out.2.1 out.2.2.1 ∧
      tables.val <+: out.2.1.val ⦄ :=
  WP.spec_mono (demand_active_spec demand tables ids activations pending ticket) fun _ receipt =>
    ⟨receipt, receipt.directory before, receipt.keeps_tables⟩

section Subscribe

abbrev Consumer := rwlog_engine.rwlog_agenda.delivery.Consumer
abbrev Readers := alloc.vec.Vec (rwlog_engine.rwlog_agenda.delivery.Reader Consumer)
abbrev Debt := rwlog_engine.rwlog_agenda.Outstanding
abbrev Registration := rwlog_engine.rwlog_agenda.registry.Registration
abbrev DeliveryError := rwlog_engine.rwlog_agenda.delivery.DeliveryError
abbrev Subscription := core.result.Result Registration DeliveryError × Tables × Directory × Debt × Queue × U64

private abbrev deliveryWork :=
  rwlog_engine.rwlog_agenda.producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork rwlog_native_answers.AnswerJob
    (rwlog_engine.rwlog_agenda.publication.RowPublication (alloc.sync.Arc rwlog_native_answers.Answer))
    (rwlog_engine.rwlog_agenda.reduction.ReductionJob row_constraints.RowReduction) rwlog_engine.rwlog_term.view.JoinHead

private theorem schedule_suffix (pending : Queue) (ticket : U64) (work : StartupWork) {out : Option U64 × Queue}
    (returned : rwlog_engine.rwlog_agenda.queue.schedule agenda pending ticket work = .ok out) :
    out.2 = pending ∨ out.2 = pending ++ [⟨ticket, work⟩] := by
  unfold rwlog_engine.rwlog_agenda.queue.schedule at returned
  simp only [lift, Std.bind_ok] at returned
  cases added : U64.checked_add ticket 1#u64 with
  | none =>
    rw [added] at returned
    cases Result.ok_injective returned
    exact Or.inl rfl
  | some next =>
    simp [added, alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo.append,
      alloc.collections.vec_deque.VecDeque.push_back] at returned
    cases returned
    exact Or.inr rfl

private theorem register_suffix (readers : Readers) (retained source : Usize) (consumer : Consumer)
    (debt : Usize) (pending : Queue) (ticket : U64)
    {out : core.result.Result rwlog_engine.rwlog_agenda.delivery.Registered DeliveryError × Readers × Usize × Queue × U64}
    (returned : rwlog_engine.rwlog_agenda.delivery.register_active deliveryWork agenda readers retained source
      consumer debt pending ticket = .ok out) :
    out.2.2.2.1 = pending ∨ ∃ reader,
      out.2.2.2.1 = pending ++ [⟨ticket, .Consume source reader⟩] := by
  unfold rwlog_engine.rwlog_agenda.delivery.register_active at returned
  obtain ⟨blocked, _, rule⟩ := returnedBind returned
  cases blocked with
  | true =>
    cases Result.ok_injective rule
    exact Or.inl rfl
  | false =>
    obtain ⟨⟨status, afterReaders⟩, _, registered⟩ := returnedBind rule
    cases status with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at registered
      cases registered
      exact Or.inl rfl
    | Ok observation =>
      by_cases queued : observation.queued = true
      · simp [core.result.Result.Insts.CoreOpsTry.branch, queued] at registered
        change Std.bind (deliveryWork.consume source observation.reader) _ = _ at registered
        obtain ⟨work, selectedWork, withWork⟩ := returnedBind registered
        obtain ⟨⟨allocated, after⟩, scheduled, withTicket⟩ := returnedBind withWork
        have selected : work = .Consume source observation.reader := by
          exact (Result.ok_injective selectedWork).symm
        have retainedAgenda := schedule_suffix pending ticket work scheduled
        subst work
        have readersOnly : after = pending ∨ ∃ reader, after = pending ++ [⟨ticket, .Consume source reader⟩] :=
          retainedAgenda.imp_right fun queued => ⟨observation.reader, queued⟩
        cases allocated <;> simp [core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at withTicket <;>
          cases withTicket <;> exact readersOnly
      · simp [core.result.Result.Insts.CoreOpsTry.branch, queued] at registered
        cases registered
        exact Or.inl rfl

/-- Reader registration either leaves the queue or appends the one native
    Consume ticket for the selected table. -/
def ReaderTailAt (source : Option Usize) (before : Queue) (ticket : U64) (after : Queue) : Prop :=
  after = before ∨ ∃ table reader, source = some table ∧ after = before ++ [⟨ticket, .Consume table reader⟩]

theorem ReaderTailAt.keeps {source : Option Usize} {before after : Queue} {ticket : U64}
    (receipt : ReaderTailAt source before ticket after) : before <+: after := by
  rcases receipt with same | ⟨table, reader, _, appended⟩
  · rw [same]
  · exact ⟨[⟨ticket, .Consume table reader⟩], appended.symm⟩

/-- Reader registration can change a captured table's reader vector. It
    preserves the installed identities, directory, and exact activation prefix. -/
def SubscribedAt (demand : Demand) (tables : Tables) (ids : Directory) (before : Debt)
    (pending : Queue) (ticket : U64) (out : Subscription) : Prop :=
  ∃ captured : Outcome, DemandAt demand tables ids before.activations pending ticket captured ∧
    out.2.1.val.map engine.Table.demand = captured.2.1.val.map engine.Table.demand ∧
    out.2.2.1 = captured.2.2.1 ∧
    ReaderTailAt captured.1 captured.2.2.2.2.1 captured.2.2.2.2.2 out.2.2.2.2.1 ∧
    ∀ registered, out.1 = .Ok registered → captured.1 = some registered.source

theorem registry_subscribe_at (demand : Demand) (consumer : Consumer)
    (tables : Tables) (ids : Directory) (debt : Debt) (pending : Queue) (ticket : U64)
    (before : DirectoryAt tables ids) {out : Subscription}
    (returned : rwlog_engine.rwlog_agenda.registry.subscribe copyDemand entries
      engine.Table.Insts.Rwlog_agendaRegistryTableReaders directory activation deliveryWork agenda
      demand consumer tables ids debt pending ticket = .ok out) :
    SubscribedAt demand tables ids debt pending ticket out := by
  unfold rwlog_engine.rwlog_agenda.registry.subscribe at returned
  obtain ⟨⟨slot, openedTables, openedIds, owed, queued, cursor⟩, allocated, rest⟩ := returnedBind returned
  have allocatedAt := demand_active_spec demand tables ids debt.activations pending ticket
  rw [allocated, WP.spec_ok] at allocatedAt
  refine ⟨(slot, openedTables, openedIds, owed, queued, cursor), allocatedAt, ?_⟩
  cases slot with
  | none =>
    cases Result.ok_injective rest
    exact ⟨rfl, rfl, Or.inl rfl, by simp⟩
  | some source =>
    have sourceAt := allocatedAt.resolved before (slot := source) rfl
    have bound := (List.getElem?_eq_some_iff.mp sourceAt.2).1
    simp only [List.length_map] at bound
    have inside : ¬ source ≥ openedTables.len := by scalar_tac
    change (if source ≥ openedTables.len then
      Result.ok (.Err .Invalid, openedTables, openedIds, { debt with activations := owed }, queued, cursor) else _) =
        .ok out at rest
    rw [ite_eq_right inside] at rest
    obtain ⟨⟨table, write⟩, read, remainder⟩ := returnedBind rest
    have indexed : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice engine.Table) openedTables source =
        .ok openedTables.val[source.val] := by
      change openedTables.index_usize source = _
      simp [alloc.vec.Vec.index_usize, bound]
    have sliceIndex : Slice.index_mut_usize openedTables.slice source =
        .ok (openedTables.val[source.val], openedTables.slice.set source) := by
      unfold Slice.index_mut_usize
      change Std.bind (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice engine.Table) openedTables source) _ = _
      rw [indexed, Std.bind_ok]
    have actualIndex : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice engine.Table) openedTables source =
        .ok (openedTables.val[source.val], openedTables.set source) := by
      unfold alloc.vec.Vec.index_mut
      change Std.bind (Slice.index_mut_usize openedTables.slice source) _ = _
      rw [sliceIndex, Std.bind_ok]
      rfl
    rw [actualIndex] at read
    cases Result.ok_injective read
    simp only [engine.Table.Insts.Rwlog_agendaRegistryTableReaders.retained,
      engine.Table.Insts.Rwlog_agendaRegistryTableReaders.readers_mut, Std.bind_ok] at remainder
    obtain ⟨⟨status, nextReaders, deliveries, afterAgenda, nextTicket⟩, ran, finished⟩ := returnedBind remainder
    have inherited := register_suffix _ _ _ _ _ _ _ ran
    have onlyReader : ReaderTailAt (some source) queued cursor afterAgenda :=
      inherited.imp_right fun ⟨id, appended⟩ => ⟨source, id, rfl, appended⟩
    have sameKeys : ((openedTables.set source { openedTables.val[source.val] with readers := nextReaders }).val.map
        engine.Table.demand) = openedTables.val.map engine.Table.demand := by
      have selectedKey : (openedTables.val.map engine.Table.demand)[source.val]'(by simpa using bound) =
          openedTables.val[source.val].demand := by simp
      rw [alloc.vec.Vec.set_val_eq, List.map_set]
      change (openedTables.val.map engine.Table.demand).set source.val openedTables.val[source.val].demand = _
      rw [← selectedKey, List.set_getElem_self]
    cases status with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at finished
      cases finished
      exact ⟨sameKeys, rfl, onlyReader, by simp⟩
    | Ok registered =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at finished
      cases finished
      refine ⟨sameKeys, rfl, onlyReader, ?_⟩
      intro observed selected
      cases selected
      rfl

theorem DemandAt.keeps_agenda {demand : Demand} {tables : Tables} {ids : Directory} {activations : Usize}
    {pending : Queue} {ticket : U64} {out : Outcome}
    (receipt : DemandAt demand tables ids activations pending ticket out) : pending <+: out.2.2.2.2.1 := by
  cases receipt with
  | known | refused => exact List.prefix_rfl
  | fresh => exact ⟨_, rfl⟩

/-- The production wrapper preserves every previous demand address, even when
    reader admission fails after the producer's activation has been enqueued. -/
theorem engine_subscribe_at (state : NativeEngine) (instruction : Usize) (key : GroundKey)
    (consumer : Consumer) (before : DirectoryAt state.tables state.table_ids)
    {diagnostic : core.result.Result Registration engine.EngineError} {next : NativeEngine}
    (returned : engine.Engine.subscribe nativeStorage state instruction key consumer = .ok (diagnostic, next)) :
    DirectoryAt next.tables next.table_ids ∧
    state.tables.val.map engine.Table.demand <+: next.tables.val.map engine.Table.demand ∧
    state.pending <+: next.pending ∧
    ∀ registration, diagnostic = .Ok registration →
      lookup ⟨instruction, key⟩ next.table_ids = some registration.source ∧
      (next.tables.val.map engine.Table.demand)[registration.source.val]? = some ⟨instruction, key⟩ := by
  unfold engine.Engine.subscribe at returned
  obtain ⟨checked, _, continuation⟩ := returnedBind returned
  cases checked with
  | Err invalid =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at continuation
    obtain ⟨rfl, rfl⟩ := continuation
    exact ⟨before, List.prefix_rfl, List.prefix_rfl, by simp⟩
  | Ok accepted =>
    cases accepted
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at continuation
    obtain ⟨⟨outcome, tables, ids, owed, pending, ticket⟩, registered, forward⟩ := returnedBind continuation
    have actual := registry_subscribe_at ⟨instruction, key⟩ consumer state.tables state.table_ids
      state.outstanding state.pending state.next_ticket before registered
    obtain ⟨captured, allocation, keys, maps, agenda, resolved⟩ := actual
    change tables.val.map engine.Table.demand = captured.2.1.val.map engine.Table.demand at keys
    change ids = captured.2.2.1 at maps
    obtain ⟨result, didMap, packed⟩ := returnedBind forward
    cases Result.ok_injective packed
    have directory := allocation.directory before
    have paired : DirectoryAt tables ids := by
      unfold DirectoryAt at directory ⊢
      rw [keys, maps]
      exact directory
    obtain ⟨suffix, previous⟩ := allocation.keeps_tables
    refine ⟨paired, ⟨suffix.map engine.Table.demand, ?_⟩, allocation.keeps_agenda.trans agenda.keeps, ?_⟩
    · rw [keys, ← previous, List.map_append]
    · intro registration success
      have observed : outcome = .Ok registration := by
        rw [success] at didMap
        cases outcome with
        | Ok val => simpa using Result.ok_injective didMap
        | Err error =>
          unfold core.result.Result.map_err at didMap
          obtain ⟨_, _, impossible⟩ := returnedBind didMap
          cases Result.ok_injective impossible
      have source := resolved registration observed
      obtain ⟨found, table⟩ := allocation.resolved before source
      change lookup ⟨instruction, key⟩ ids = some registration.source ∧
        (tables.val.map engine.Table.demand)[registration.source.val]? = some ⟨instruction, key⟩
      rw [maps, keys]
      exact ⟨found, table⟩

end Subscribe

/-- Observe the table reached by the actual demand directory. -/
def demandDenotation (M : RwLog.Interp) (names : Nat → RwLog.Sym) (query : Query)
    (demand : Demand) : Set RwLogAnswers.Assignment :=
  fun σ => ∃ slot, lookup demand query.engine.table_ids = some slot ∧
    NativeObservation.tableDenotation M names query slot σ

theorem demandDenotation_at_table (M : RwLog.Interp) (names : Nat → RwLog.Sym)
    {query : Query} {slot : Usize} {table : engine.Table}
    (directory : DirectoryAt query.engine.tables query.engine.table_ids)
    (present : query.engine.tables.val[slot.val]? = some table) :
    demandDenotation M names query table.demand = NativeObservation.tableDenotation M names query slot := by
  have found : lookup table.demand query.engine.table_ids = some slot := by
    apply (directory table.demand slot).mpr
    simp [List.getElem?_map, present]
  apply Set.ext
  intro σ
  change (∃ address, lookup table.demand query.engine.table_ids = some address ∧
    NativeObservation.tableDenotation M names query address σ) ↔ _
  rw [found]
  exact ⟨fun ⟨address, same, row⟩ => (Option.some.inj same).symm ▸ row, fun row => ⟨slot, rfl, row⟩⟩

theorem rootDenotation_at_demand (M : RwLog.Interp) (names : Nat → RwLog.Sym)
    {query : Query} {slot : Usize} {table : engine.Table}
    (directory : DirectoryAt query.engine.tables query.engine.table_ids)
    (root : query.engine.root = some slot)
    (present : query.engine.tables.val[slot.val]? = some table) :
    NativeObservation.rootDenotation M names query = demandDenotation M names query table.demand := by
  rw [NativeObservation.rootDenotation_at_table M names root,
    demandDenotation_at_table M names directory present]

end
end RwLogVerified.NativeDirectory
