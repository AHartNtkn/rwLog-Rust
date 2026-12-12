import RwlogEngine.Pump
import RwLogVerified.NativeDirectory
import RwLogVerified.NativePublication

open Aeneas Aeneas.Std Result alloc.vec

noncomputable section

namespace rwlog_engine

open _root_.rwlog_engine.rwlog_agenda

private abbrev fifo :=
  nativeStorage.EngineQueueSelf_AgendaTicketedWorkAnswerJobRowPublicationArcAnswerReductionJobRowReductionJoinHeadInst.rwlog_agendaqueueFifoInst

/-- Existing physical table rows and pending tickets are retained by a native
    mutation. The root remains attached to its original table slot. -/
structure StateFrame (before after : NativeEngine) : Prop where
  root : after.root = before.root
  queue : before.pending <+: after.pending
  rows : ∀ (slot : Nat) (table : engine.Table), before.tables.val[slot]? = some table →
    ∃ (later : engine.Table), after.tables.val[slot]? = some later ∧ table.rows.val <+: later.rows.val

theorem StateFrame.refl (state : NativeEngine) : StateFrame state state :=
  ⟨rfl, List.prefix_rfl, fun _ table stored => ⟨table, stored, List.prefix_rfl⟩⟩

theorem StateFrame.trans {prior middle after : NativeEngine} (first : StateFrame prior middle)
    (second : StateFrame middle after) : StateFrame prior after := by
  refine ⟨second.root.trans first.root, first.queue.trans second.queue, ?_⟩
  intro slot table stored
  obtain ⟨thenTable, thenAt, retained⟩ := first.rows slot table stored
  obtain ⟨lastTable, lastAt, tail⟩ := second.rows slot thenTable thenAt
  exact ⟨lastTable, lastAt, retained.trans tail⟩

private theorem frame_same_tables {before after : NativeEngine}
    (root : after.root = before.root) (queue : before.pending <+: after.pending)
    (tables : before.tables.val <+: after.tables.val) : StateFrame before after := by
  refine ⟨root, queue, ?_⟩
  intro slot table stored
  obtain ⟨added, kept⟩ := tables
  have inside := (List.getElem?_eq_some_iff.mp stored).1
  exact ⟨table, by rw [← kept, List.getElem?_append_left inside, stored], List.prefix_rfl⟩

private theorem set_opt_some {A : Type} (values : List A) (index : Nat) (value : A) :
    values.set_opt index (some value) = values.set index value := by
  induction values generalizing index with
  | nil => rfl
  | cons first rest ih =>
    cases index with
    | zero => rfl
    | succ index => simpa [List.set_opt, List.set] using congrArg (first :: ·) (ih index)

private theorem set_opt_none {A : Type} (values : List A) (index : Nat)
    (outside : values[index]? = none) : values.set_opt index none = values := by
  induction values generalizing index with
  | nil => rfl
  | cons first rest ih =>
    cases index with
    | zero => simp at outside
    | succ index => simpa [List.set_opt] using congrArg (first :: ·) (ih index (by simpa using outside))

private theorem frame_set {before after : NativeEngine} {target : Usize} {table updated : engine.Table}
    (root : after.root = before.root) (queue : before.pending <+: after.pending)
    (beforeAt : before.tables.val[target.val]? = some table)
    (afterAt : after.tables.val = before.tables.val.set target.val updated)
    (kept : table.rows.val <+: updated.rows.val) : StateFrame before after := by
  refine ⟨root, queue, ?_⟩
  intro slot prior stored
  by_cases same : slot = target.val
  · subst slot
    have entry := Option.some.inj (stored.symm.trans beforeAt)
    subst prior
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp beforeAt
    exact ⟨updated, by rw [afterAt, List.getElem?_set_self inside], kept⟩
  · exact ⟨prior, by rw [afterAt, List.getElem?_set_ne (Ne.symm same), stored], List.prefix_rfl⟩

/-- Use a mutable slice lookup that can replace only one table. -/
private theorem frame_set_opt {before after : NativeEngine} {target : Usize} {updated : Option engine.Table}
    (root : after.root = before.root) (queue : before.pending <+: after.pending)
    (written : after.tables.val = before.tables.val.set_opt target.val updated)
    (kept : match before.tables.val[target.val]?, updated with
      | some before, some after => before.rows.val <+: after.rows.val
      | none, none => True
      | _, _ => False) : StateFrame before after := by
  cases stored : before.tables.val[target.val]? with
  | none =>
    rw [stored] at kept
    cases updated with
    | none => exact frame_same_tables root queue (by rw [written, set_opt_none _ _ stored])
    | some entry => exact False.elim kept
  | some table =>
    rw [stored] at kept
    cases updated with
    | none => exact False.elim kept
    | some entry => exact frame_set root queue stored (by rw [written, set_opt_some]) kept

private theorem schedule_prefix {before after : List StartupTicket} {ticket : U64}
    {next : Option U64} {work : StartupWork}
    (returned : queue.schedule fifo before ticket work = .ok (next, after)) :
    before <+: after := by
  unfold queue.schedule at returned
  simp only [lift, Std.bind_ok] at returned
  cases issued : ticket.checked_add 1#u64 with
  | none =>
    simp [issued] at returned
    rw [← returned.2]
  | some next =>
    simp [issued, alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo.append,
      alloc.collections.vec_deque.VecDeque.push_back] at returned
    rw [← returned.2]
    exact List.prefix_append _ _

private theorem admit_prefix {before after : List StartupTicket} {ticket next : U64}
    {probe nextProbe : Option completion.ComponentProbe} {work : StartupWork}
    {owner updated : Option producer.Producer} {status : core.result.Result Unit producer.ProducerError}
    (returned : producer.admit fifo before probe ticket work owner = .ok (status, after, nextProbe, next, updated)) :
    before <+: after := by
  unfold producer.admit at returned
  cases owner with
  | none =>
    obtain ⟨⟨issued, queued⟩, schedule, packed⟩ := returnedBind returned
    have kept := schedule_prefix schedule
    cases issued <;> simp at packed <;> rw [← packed.2.1] <;> exact kept
  | some owner =>
    cases closed : owner.closed with
    | true => simp [closed] at returned; rw [← returned.2.1]
    | false =>
      simp only [closed, Bool.false_eq_true, ite_false, lift, Std.bind_ok] at returned
      cases count : owner.outstanding.checked_add 1#usize with
      | none => simp [count] at returned; rw [← returned.2.1]
      | some owed =>
        rw [count] at returned
        obtain ⟨⟨issued, queued⟩, schedule, packed⟩ := returnedBind returned
        have kept := schedule_prefix schedule
        cases issued with
        | none => simp at packed; rw [← packed.2.1]; exact kept
        | some next =>
          cases probe with
          | none => simp at packed; rw [← packed.2.1]; exact kept
          | some component =>
            obtain ⟨_, _, finished⟩ := returnedBind packed
            cases Result.ok_injective finished
            exact kept

private theorem start_owned_prefix {before after : List StartupTicket} {ticket next : U64}
    {probe nextProbe : Option completion.ComponentProbe} {work : StartupWork}
    {owner updated : Option producer.Producer} {count newCount : Usize}
    {status : core.result.Result Unit producer.ProducerError}
    (returned : producer.start_owned fifo work owner count before probe ticket =
      .ok (status, updated, newCount, after, nextProbe, next)) : before <+: after := by
  unfold producer.start_owned at returned
  simp only [lift, Std.bind_ok] at returned
  cases add : count.checked_add 1#usize with
  | none => simp [add] at returned; rw [← returned.2.2.2.1]
  | some count =>
    simp only [add] at returned
    cases owner with
    | none => simp at returned; rw [← returned.2.2.2.1]
    | some owner =>
      obtain ⟨⟨reply, queued, active, issued, wrote⟩, ran, finished⟩ := returnedBind returned
      have kept := admit_prefix ran
      cases reply <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at finished <;>
        rw [← finished.2.2.2.1] <;> exact kept

/-- The actual scheduling entry preserves all retained buffers and the FIFO
    prefix, including capacity and missing-owner returns. -/
theorem push_frame {before after : NativeEngine} {work : StartupWork}
    {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.push nativeStorage before work = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.push at returned
  obtain ⟨owner, _, rest⟩ := returnedBind returned
  cases owner with
  | none =>
    obtain ⟨⟨_, queued, _, _, _⟩, admitted, rest⟩ := returnedBind rest
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    exact frame_same_tables rfl (admit_prefix admitted) List.prefix_rfl
  | some target =>
    simp only [Vec.deref_mut, lift, Std.bind_ok] at rest
    obtain ⟨⟨entry, replace⟩, selected, rest⟩ := returnedBind rest
    change Result.ok (before.tables.val[target.val]?, before.tables.slice.set_opt target) = _ at selected
    cases Result.ok_injective selected
    cases found : before.tables.val[target.val]? with
    | none =>
      simp only [found] at rest
      cases Result.ok_injective rest
      exact frame_set_opt (target := target) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [found])
    | some table =>
      simp only [found] at rest
      obtain ⟨⟨_, queued, _, _, owner⟩, admitted, rest⟩ := returnedBind rest
      obtain ⟨_, _, packed⟩ := returnedBind rest
      cases Result.ok_injective packed
      exact frame_set_opt (target := target) rfl (admit_prefix admitted) (Slice.set_opt_val_eq ..)
        (by simp [found])

theorem start_publication_frame {before after : NativeEngine} {target : Usize}
    {row : rwlog_native_answers.Answer} {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.start_publication nativeStorage before target row = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.start_publication at returned
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨entry, replace⟩, selected, rest⟩ := returnedBind returned
  change Result.ok (before.tables.val[target.val]?, before.tables.slice.set_opt target) = _ at selected
  cases Result.ok_injective selected
  cases found : before.tables.val[target.val]? with
  | none =>
    simp only [found] at rest
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    exact frame_set_opt (target := target) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [found])
  | some table =>
    simp only [found] at rest
    obtain ⟨⟨_, _, _, queued, _, _⟩, scheduled, rest⟩ := returnedBind rest
    unfold producer.start_publication at scheduled
    obtain ⟨⟨reply, owner, outstanding, nextQueue, probe, ticket⟩, launched, ready⟩ := returnedBind scheduled
    cases Result.ok_injective ready
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    exact frame_set_opt (target := target) rfl (start_owned_prefix launched) (Slice.set_opt_val_eq ..)
      (by simp [found])

theorem schedule_kernel_frame {before after : NativeEngine} {target : Usize}
    {job : rwlog_native_answers.AnswerJob} {key : Bool} {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.schedule_kernel nativeStorage before target job key = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.schedule_kernel at returned
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨entry, replace⟩, selected, rest⟩ := returnedBind returned
  change Result.ok (before.tables.val[target.val]?, before.tables.slice.set_opt target) = _ at selected
  cases Result.ok_injective selected
  cases found : before.tables.val[target.val]? with
  | none =>
    simp only [found] at rest
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    exact frame_set_opt (target := target) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [found])
  | some table =>
    simp only [found] at rest
    obtain ⟨⟨_, _, _, queued, _, _⟩, scheduled, rest⟩ := returnedBind rest
    unfold producer.start_kernel at scheduled
    obtain ⟨⟨reply, owner, outstanding, nextQueue, probe, ticket⟩, launched, ready⟩ := returnedBind scheduled
    cases Result.ok_injective ready
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    exact frame_set_opt (target := target) rfl (start_owned_prefix launched) (Slice.set_opt_val_eq ..)
      (by simp [found])

theorem start_reduction_frame {before after : NativeEngine} {target : Usize}
    {row : rwlog_native_answers.Answer} {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.start_reduction nativeStorage before target row = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.start_reduction at returned
  obtain ⟨empty, _, returned⟩ := returnedBind returned
  cases empty with
  | true =>
    simp [alloc.sync.Arc.new] at returned
    exact start_publication_frame returned
  | false =>
    simp only [Bool.false_eq_true, ite_false] at returned

    simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
    obtain ⟨⟨entry, replace⟩, selected, rest⟩ := returnedBind returned
    change Result.ok (before.tables.val[target.val]?, before.tables.slice.set_opt target) = _ at selected
    cases Result.ok_injective selected
    cases found : before.tables.val[target.val]? with
    | none =>
      simp only [found] at rest
      obtain ⟨_, _, packed⟩ := returnedBind rest
      cases Result.ok_injective packed
      exact frame_set_opt (target := target) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [found])
    | some table =>
      simp only [found] at rest
      obtain ⟨_, _, rest⟩ := returnedBind rest
      obtain ⟨⟨_, _, _, queued, _, _⟩, scheduled, rest⟩ := returnedBind rest
      unfold producer.start_reduction at scheduled
      obtain ⟨⟨reply, owner, outstanding, nextQueue, probe, ticket⟩, launched, ready⟩ := returnedBind scheduled
      cases Result.ok_injective ready
      obtain ⟨_, _, packed⟩ := returnedBind rest
      cases Result.ok_injective packed
      exact frame_set_opt (target := target) rfl (start_owned_prefix launched) (Slice.set_opt_val_eq ..)
        (by simp [found])

private theorem index_mut_read {A : Type} {items : Vec A} {slot : Usize} {entry : A}
    {write : A → Vec A}
    (returned : Vec.index_mut (core.slice.index.SliceIndexUsizeSlice A) items slot = .ok (entry, write)) :
    items.val[slot.val]? = some entry ∧ write = items.set slot := by
  rw [Vec.index_mut_slice_index] at returned
  unfold Vec.index_mut_usize at returned
  obtain ⟨found, indexed, packed⟩ := returnedBind returned
  have read : items.val[slot.val]? = some found := by
    unfold Vec.index_usize at indexed
    cases peek : items.val[slot.val]? <;> simp_all
  cases Result.ok_injective packed
  exact ⟨read, rfl⟩

private abbrev deliveryWriter :=
  producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork rwlog_native_answers.AnswerJob
    (publication.RowPublication (alloc.sync.Arc rwlog_native_answers.Answer))
    (reduction.ReductionJob row_constraints.RowReduction) rwlog_term.view.JoinHead

private theorem seal_queue_prefix {closed nextClosed : Bool} {debt readers node : Usize}
    {before after : List StartupTicket} {ticket next : U64}
    {status : core.result.Result Unit delivery.DeliveryError}
    (returned : delivery.seal_active deliveryWriter fifo closed debt readers node before ticket =
      .ok (status, nextClosed, after, next)) : before <+: after := by
  unfold delivery.seal_active at returned
  split at returned
  · simp at returned; rw [← returned.2.2.1]
  · split at returned
    · simp at returned; rw [← returned.2.2.1]
    · split at returned
      · obtain ⟨notice, _, rest⟩ := returnedBind returned
        obtain ⟨⟨issued, queued⟩, ran, packed⟩ := returnedBind rest
        have kept := schedule_prefix ran
        cases issued <;>
          simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at packed <;>
          rw [← packed.2.2.1] <;> exact kept
      · simp at returned; rw [← returned.2.2.1]

theorem seal_table_frame {before after : NativeEngine} {target : Usize}
    {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.seal_table nativeStorage before target = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.seal_table at returned
  obtain ⟨⟨table, replace⟩, borrowed, rest⟩ := returnedBind returned
  obtain ⟨stored, write⟩ := index_mut_read borrowed
  obtain ⟨⟨outcome, closed, queued, ticket⟩, sealing, rest⟩ := returnedBind rest
  have kept := seal_queue_prefix sealing
  cases outcome with
  | Err err =>
    cases err <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        engine.EngineError.Insts.CoreConvertFromDeliveryError.from] at rest <;>
      obtain ⟨_, rfl⟩ := rest <;>
      exact frame_set (updated := { table with producer := { table.producer with closed := closed } })
        rfl kept stored (by rw [write, Vec.set_val_eq]) List.prefix_rfl
  | Ok value =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    obtain ⟨_, rfl⟩ := rest
    exact frame_set (updated := { table with producer := { table.producer with closed := closed } })
      rfl kept stored (by rw [write, Vec.set_val_eq]) List.prefix_rfl

private theorem resume_queue_prefix {target instruction : Usize} {inputs : engine.Inputs}
    {owner booked : producer.Producer} {old after : List StartupTicket}
    {probe nextProbe : Option completion.ComponentProbe} {ticket next : U64}
    {result : core.result.Result Unit producer.ProducerError} {nextInput : engine.Inputs}
    (returned : producer.resume_activation fifo target instruction inputs .Independent owner old probe ticket =
      .ok (result, nextInput, booked, after, nextProbe, next)) : old <+: after := by
  unfold producer.resume_activation at returned
  obtain ⟨⟨reply, queued, _, _, _⟩, ran, packed⟩ := returnedBind returned
  have kept := admit_prefix ran
  cases reply <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at packed <;>
    rw [← packed.2.2.2.1] <;> exact kept

theorem resume_activation_frame {before after : NativeEngine} {target instruction : Usize}
    {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.resume_activation nativeStorage before target instruction = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.resume_activation at returned
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨entry, replace⟩, selected, rest⟩ := returnedBind returned
  change Result.ok (before.tables.val[target.val]?, before.tables.slice.set_opt target) = _ at selected
  cases Result.ok_injective selected
  cases found : before.tables.val[target.val]? with
  | none =>
    simp only [found] at rest
    cases Result.ok_injective rest
    exact frame_set_opt (target := target) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [found])
  | some table =>
    simp only [found] at rest
    obtain ⟨⟨_, _, _, _, _, _⟩, scheduled, rest⟩ := returnedBind rest
    have kept := resume_queue_prefix scheduled
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    exact frame_set_opt (target := target) rfl kept (Slice.set_opt_val_eq ..)
      (by simp [found])

private theorem request_queue_prefix {Waiting : Type} (roots : component_request.WaitingRoots Waiting)
    {target : Usize} {quiet requested scheduled : Bool} {waiting afterWaiting : Waiting}
    {before after : List StartupTicket} {ticket next : U64} {status : core.result.Result Unit producer.ProducerError}
    {requestedAfter scheduledAfter : Bool}
    (returned : component_request.request roots fifo target quiet requested scheduled waiting before ticket =
      .ok (status, requestedAfter, scheduledAfter, afterWaiting, after, next)) : before <+: after := by
  unfold component_request.request at returned
  split at returned
  · simp at returned; rw [← returned.2.2.2.2.1]
  · split at returned
    · obtain ⟨⟨reserved, queue⟩, _, rest⟩ := returnedBind returned
      cases reserved with
      | false => simp at rest; rw [← rest.2.2.2.2.1]
      | true =>
        split at rest
        · obtain ⟨_, _, finish⟩ := returnedBind rest
          cases Result.ok_injective finish
          exact List.prefix_rfl
        · obtain ⟨⟨issued, pending⟩, scheduled, finish⟩ := returnedBind rest
          have kept := schedule_prefix scheduled
          cases issued with
          | none => simp at finish; rw [← finish.2.2.2.2.1]; exact kept
          | some next =>
            obtain ⟨_, _, packaged⟩ := returnedBind finish
            cases Result.ok_injective packaged
            exact kept
    · simp at returned; rw [← returned.2.2.2.2.1]

theorem request_component_frame {before after : NativeEngine} {target : Usize}
    {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.request_component nativeStorage before target = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.request_component at returned
  obtain ⟨source, _, rest⟩ := returnedBind returned
  obtain ⟨inputs, _, rest⟩ := returnedBind rest
  obtain ⟨left, _, rest⟩ := returnedBind rest
  obtain ⟨right, _, rest⟩ := returnedBind rest
  cases requested : source.closure_requested
  case' true =>
    simp only [requested, ite_true] at rest
  case' false =>
    simp only [requested, Bool.false_eq_true, ite_false] at rest
    obtain ⟨quiet, _, rest⟩ := returnedBind rest
    cases quiet
    case' Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at rest
      obtain ⟨_, rfl⟩ := rest
      exact StateFrame.refl _
    case' Ok view =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at rest
  all_goals
    obtain ⟨⟨entry, replace⟩, borrowed, rest⟩ := returnedBind rest
    have ⟨stored, writes⟩ := index_mut_read borrowed
    obtain ⟨⟨_, requested, _, _, queued, _⟩, request, rest⟩ := returnedBind rest
    have kept := request_queue_prefix _ request
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    exact frame_set (updated := { entry with closure_requested := requested })
      rfl kept stored (by rw [writes, Vec.set_val_eq]) List.prefix_rfl

private abbrev activation :=
  producer.Work.Insts.Rwlog_agendaRegistryActivateWork rwlog_native_answers.AnswerJob
    (publication.RowPublication (alloc.sync.Arc rwlog_native_answers.Answer))
    (reduction.ReductionJob row_constraints.RowReduction) rwlog_term.view.JoinHead

private abbrev directory := nativeStorage.rwlog_agendaregistryDemandMapSelf_DirectoryDemandInst
private abbrev entry := engine.Table.Insts.Rwlog_agendaRegistryTableEntryDemand
private abbrev readerPort := engine.Table.Insts.Rwlog_agendaRegistryTableReaders
private abbrev copyDemand := rwlog_graph.activation.Demand.Insts.CoreMarkerCopy

private theorem subscribe_projection {demand : NativeDemand} {consumer : delivery.Consumer}
    {tables afterTables : Vec engine.Table} {ids nextIds : List (NativeDemand × Usize)}
    {debt afterDebt : Outstanding} {pending afterPending : List StartupTicket}
    {ticket next : U64} {status : core.result.Result registry.Registration delivery.DeliveryError}
    (returned : registry.subscribe copyDemand entry readerPort directory activation deliveryWriter fifo
      demand consumer tables ids debt pending ticket = .ok (status, afterTables, nextIds, afterDebt, afterPending, next)) :
    (tables.val.map engine.Table.rows <+: afterTables.val.map engine.Table.rows) ∧ pending <+: afterPending := by
  unfold registry.subscribe at returned
  obtain ⟨⟨selected, openedTables, openedIds, owed, agenda, issued⟩, opened, rest⟩ := returnedBind returned
  have allocation := RwLogVerified.NativeDirectory.demand_active_spec demand tables ids debt.activations pending ticket
  rw [opened, WP.spec_ok] at allocation
  have tableFrame := allocation.keeps_tables.map engine.Table.rows
  have prepQueue := allocation.keeps_agenda
  cases selected with
  | none =>
    cases Result.ok_injective rest
    exact ⟨tableFrame, prepQueue⟩
  | some source =>
    change (if source ≥ openedTables.len then
      Result.ok (.Err .Invalid, openedTables, openedIds, { debt with activations := owed }, agenda, issued) else _) =
        .ok (status, afterTables, nextIds, afterDebt, afterPending, next) at rest
    split at rest
    · cases Result.ok_injective rest
      exact ⟨tableFrame, prepQueue⟩
    · obtain ⟨⟨table, replace⟩, borrowed, rest⟩ := returnedBind rest
      have ⟨stored, written⟩ := index_mut_read borrowed
      simp only [engine.Table.Insts.Rwlog_agendaRegistryTableReaders.retained,
        engine.Table.Insts.Rwlog_agendaRegistryTableReaders.readers_mut, Std.bind_ok] at rest
      obtain ⟨⟨result, afterReaders, deliveries, queued, cursor⟩, registered, finished⟩ := returnedBind rest
      have kept : agenda <+: queued := by
        rcases RwLogVerified.NativeDirectory.register_suffix _ _ _ _ _ _ _ registered with same | ⟨reader, added⟩
        · change queued = agenda at same
          rw [same]
        · change queued = agenda ++ [_] at added
          rw [added]
          exact List.prefix_append _ _
      have sameRows :
          ((openedTables.set source { table with readers := afterReaders }).val.map engine.Table.rows) =
            openedTables.val.map engine.Table.rows := by
        have bound := (List.getElem?_eq_some_iff.mp stored).1
        have selectedAt : (openedTables.val.map engine.Table.rows)[source.val]'(by simpa using bound) =
            table.rows := by
          have expected := (List.getElem?_eq_some_iff.mp stored).2
          simp [expected]
        rw [Vec.set_val_eq, List.map_set]
        change (openedTables.val.map engine.Table.rows).set source.val table.rows = _
        rw [← selectedAt, List.set_getElem_self]
      cases result <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at finished <;>
        refine ⟨?_, ?_⟩
      all_goals first
        | rw [← finished.2.1, written, sameRows]; exact tableFrame
        | rw [← finished.2.2.2.2.1]; exact prepQueue.trans kept

private theorem frame_rows_projection {before after : NativeEngine}
    (root : after.root = before.root) (queue : before.pending <+: after.pending)
    (rows : before.tables.val.map engine.Table.rows <+: after.tables.val.map engine.Table.rows) :
    StateFrame before after := by
  refine ⟨root, queue, ?_⟩
  intro slot table stored
  have indexed : (before.tables.val.map engine.Table.rows)[slot]? = some table.rows := by simp [stored]
  obtain ⟨suffix, kept⟩ := rows
  have inRows := (List.getElem?_eq_some_iff.mp indexed).1
  have selected : (after.tables.val.map engine.Table.rows)[slot]? = some table.rows := by
    rwa [← kept, List.getElem?_append_left inRows]
  rw [List.getElem?_map] at selected
  cases found : after.tables.val[slot]? with
  | none => simp [found] at selected
  | some afterTable =>
    simp [found] at selected
    exact ⟨afterTable, rfl, by rw [selected]⟩

theorem subscribe_frame {before after : NativeEngine} {instruction : Usize}
    {key : rwlog_native_graph.demand.GroundKey} {consumer : delivery.Consumer}
    {result : core.result.Result registry.Registration engine.EngineError}
    (returned : engine.Engine.subscribe nativeStorage before instruction key consumer = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.subscribe at returned
  obtain ⟨status, _, rest⟩ := returnedBind returned
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact StateFrame.refl _
  | Ok valid =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at rest
    obtain ⟨⟨_, _, _, _, _, _⟩, registered, rest⟩ := returnedBind rest
    have ⟨rows, queue⟩ := subscribe_projection registered
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    exact frame_rows_projection rfl queue rows

private theorem notify_queue_prefix {closed : Bool} {target : Usize}
    {pending after : List StartupTicket} {probe nextProbe : Option completion.ComponentProbe}
    {ticket next : U64} {status : core.result.Result Unit producer.ProducerError}
    (returned : producer.notify_closed_source fifo closed target pending probe ticket =
      .ok (status, after, nextProbe, next)) : pending <+: after := by
  unfold producer.notify_closed_source at returned
  split at returned
  · obtain ⟨⟨_, _, _, _, _⟩, called, packed⟩ := returnedBind returned
    cases Result.ok_injective packed
    exact admit_prefix called
  · cases Result.ok_injective returned
    exact List.prefix_rfl

private theorem subscribe_probe_projection {demand : NativeDemand} {target : Usize}
    {tables afterTables : Vec engine.Table} {ids nextIds : List (NativeDemand × Usize)}
    {debt afterDebt : Outstanding} {pending afterPending : List StartupTicket}
    {probe afterProbe : Option completion.ComponentProbe}
    {ticket next : U64} {status : core.result.Result registry.Registration delivery.DeliveryError}
    (returned : producer.subscribe_probe copyDemand entry readerPort directory fifo
      demand target tables ids debt pending probe ticket =
        .ok (status, afterTables, nextIds, afterDebt, afterPending, afterProbe, next)) :
    (tables.val.map engine.Table.rows <+: afterTables.val.map engine.Table.rows) ∧ pending <+: afterPending := by
  unfold producer.subscribe_probe at returned
  obtain ⟨⟨registered, resultTables, resultIds, resultDebt, agenda, allocated⟩, called, rest⟩ :=
    returnedBind returned
  have ⟨tableFrame, queueFrame⟩ := subscribe_projection called
  cases registered with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    rw [← rest.2.1, ← rest.2.2.2.2.1]
    exact ⟨tableFrame, queueFrame⟩
  | Ok receipt =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    obtain ⟨table, _, rest⟩ := returnedBind rest
    obtain ⟨closed, _, rest⟩ := returnedBind rest
    obtain ⟨⟨notice, queued, probe, issued⟩, notified, packed⟩ := returnedBind rest
    have kept := notify_queue_prefix notified
    cases notice with
    | Ok okValue => cases Result.ok_injective packed; exact ⟨tableFrame, queueFrame.trans kept⟩
    | Err err => cases err <;> cases Result.ok_injective packed <;> exact ⟨tableFrame, queueFrame.trans kept⟩

theorem subscribe_probe_frame {before after : NativeEngine} {instruction target : Usize}
    {key : rwlog_native_graph.demand.GroundKey}
    {result : core.result.Result registry.Registration engine.EngineError}
    (returned : engine.Engine.subscribe_probe nativeStorage before instruction key target = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.subscribe_probe at returned
  obtain ⟨status, _, rest⟩ := returnedBind returned
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact StateFrame.refl _
  | Ok valid =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at rest
    obtain ⟨⟨_, _, _, _, _, _, _⟩, registered, rest⟩ := returnedBind rest
    have ⟨rows, queue⟩ := subscribe_probe_projection registered
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    exact frame_rows_projection rfl queue rows

theorem watch_frame {before after : NativeEngine} {root instruction : Usize}
    {result : core.result.Result Usize engine.EngineError}
    (returned : engine.Engine.watch nativeStorage before root instruction = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.watch at returned
  obtain ⟨table, _, rest⟩ := returnedBind returned
  obtain ⟨⟨status, changed⟩, subscribed, packed⟩ := returnedBind rest
  have kept := subscribe_probe_frame subscribed
  cases status <;>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at packed <;>
    obtain ⟨_, rfl⟩ := packed <;> exact kept

private theorem phase_finishes_frame {before after : NativeEngine} {phase : completion.RootPhase}
    {status : core.result.Result Bool engine.EngineError}
    (returned : (do
      let (result, state) ← engine.Engine.set_completion_phase nativeStorage before phase
      let flow ← core.result.Result.Insts.CoreOpsTry.branch result
      match flow with
      | .Continue _ =>
        let owns ← completion.RootPhase.owns_publication phase
        ok (core.result.Result.Ok owns, state)
      | .Break residual =>
        let error ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Bool (core.convert.FromSame engine.EngineError) residual
        ok (error, state)) = .ok (status, after)) : StateFrame before after := by
  obtain ⟨⟨reply, state⟩, written, rest⟩ := returnedBind returned
  have simple : StateFrame before state := by
    unfold engine.Engine.set_completion_phase at written
    cases checked : before.completion <;>
      simp [checked, core.option.Option.as_mut] at written <;>
      obtain ⟨_, rfl⟩ := written <;>
      exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
  cases reply with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact simple
  | Ok value =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    exact simple

theorem observe_completion_frame {before after : NativeEngine} {target : Usize}
    {result : core.result.Result Bool engine.EngineError}
    (returned : engine.Engine.observe_completion nativeStorage before target = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.observe_completion at returned
  cases controllerAt : before.completion with
  | none =>
    rw [controllerAt] at returned
    cases Result.ok_injective returned
    exact StateFrame.refl _
  | some controller =>
    cases phaseAt : controller.phase with
    | Build =>
      simp only [controllerAt, phaseAt] at returned
      exact phase_finishes_frame returned
    | Copy source next limit =>
      simp only [controllerAt, phaseAt] at returned
      exact phase_finishes_frame returned
    | Test source retained =>
      simp only [controllerAt, phaseAt] at returned
      obtain ⟨read, _, rest⟩ := returnedBind returned
      cases read with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
        obtain ⟨_, rfl⟩ := rest
        exact StateFrame.refl _
      | Ok summary =>
        obtain ⟨closed, rows⟩ := summary
        simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
        cases closed with
        | false =>
          try dsimp at rest
          exact phase_finishes_frame rest
        | true =>
          try dsimp at rest
          split at rest
          · obtain ⟨⟨status, watched⟩, called, finish⟩ := returnedBind rest
            have frame := watch_frame called
            cases status with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at finish
              obtain ⟨_, rfl⟩ := finish
              exact frame
            | Ok read =>
              simp at finish
              exact frame.trans (phase_finishes_frame finish)
          · obtain ⟨⟨status, queued⟩, called, finish⟩ := returnedBind rest
            have frame := push_frame called
            cases status with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at finish
              obtain ⟨_, rfl⟩ := finish
              exact frame
            | Ok ready =>
              simp at finish
              exact frame.trans (phase_finishes_frame finish)
    | Read source =>
      simp only [controllerAt, phaseAt] at returned
      obtain ⟨read, _, rest⟩ := returnedBind returned
      cases read with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
        obtain ⟨_, rfl⟩ := rest
        exact StateFrame.refl _
      | Ok summary =>
        obtain ⟨closed, rows⟩ := summary
        simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
        cases closed with
        | false =>
          try dsimp at rest
          exact phase_finishes_frame rest
        | true =>
          try dsimp at rest
          obtain ⟨⟨status, queued⟩, called, finish⟩ := returnedBind rest
          have frame := push_frame called
          cases status with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at finish
            obtain ⟨_, rfl⟩ := finish
            exact frame
          | Ok ready =>
            simp at finish
            exact frame.trans (phase_finishes_frame finish)
    | Drain =>
      simp only [controllerAt, phaseAt] at returned
      obtain ⟨table, _, rest⟩ := returnedBind returned
      split at rest
      · obtain ⟨⟨status, changed⟩, called, finish⟩ := returnedBind rest
        have frame := seal_table_frame called
        cases status with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at finish
          obtain ⟨_, rfl⟩ := finish
          exact frame
        | Ok ready =>
          simp [core.result.Result.Insts.CoreOpsTry.branch] at finish
          exact frame.trans (phase_finishes_frame finish)
      · exact phase_finishes_frame rest

/-- The native table check preserves old rows and only appends tickets, whether
    it observes root completion, seals, resolves a probe, or requests a walk. -/
theorem try_close_frame {before after : NativeEngine} {target : Usize}
    {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.try_close nativeStorage before target = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.try_close at returned
  obtain ⟨sealed, _, rest⟩ := returnedBind returned
  cases sealed with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact StateFrame.refl _
  | Ok closed =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    cases closed with
    | true => simp at rest; obtain ⟨_, rfl⟩ := rest; exact StateFrame.refl _
    | false =>
      try dsimp at rest
      obtain ⟨root, _, rest⟩ := returnedBind rest
      cases root
      case' false =>
        try dsimp at rest
        let current := before
        have prior : StateFrame before current := StateFrame.refl _
      case' true =>
        try dsimp at rest
        obtain ⟨⟨status, current⟩, observed, rest⟩ := returnedBind rest
        have prior := observe_completion_frame observed
        cases status
        case' Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at rest
          obtain ⟨_, rfl⟩ := rest
          exact prior
        case' Ok handled =>
          simp at rest
          cases handled
          case' true => simp at rest; obtain ⟨_, rfl⟩ := rest; exact prior
          case' false => try dsimp at rest
      all_goals
        obtain ⟨table, _, rest⟩ := returnedBind rest
        by_cases idle : table.producer.outstanding.val = 0
        · simp only [idle, ite_true] at rest
          obtain ⟨localRead, _, rest⟩ := returnedBind rest
          cases localRead with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at rest
            obtain ⟨_, rfl⟩ := rest
            exact prior
          | Ok localProbe =>
            simp at rest
            cases localProbe with
            | some probe =>
              obtain ⟨resolution, _, rest⟩ := returnedBind rest
              cases resolution with
              | none =>
                simp at rest
                obtain ⟨_, rfl⟩ := rest
                exact prior
              | some instruction =>
                obtain ⟨⟨status, changed⟩, resumed, pack⟩ := returnedBind rest
                have frame := resume_activation_frame resumed
                cases status <;>
                  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from] at pack <;>
                  obtain ⟨_, rfl⟩ := pack <;> exact prior.trans frame
            | none =>
              obtain ⟨inputs, _, rest⟩ := returnedBind rest
              cases inputs with
              | Err error =>
                simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at rest
                obtain ⟨_, rfl⟩ := rest
                exact prior
              | Ok summary =>
                obtain ⟨joined, left, right⟩ := summary
                simp at rest
                obtain ⟨readiness, _, rest⟩ := returnedBind rest
                cases readiness
                case' true =>
                  try dsimp at rest
                  obtain ⟨⟨status, changed⟩, called, pack⟩ := returnedBind rest
                  have finish := seal_table_frame called
                case' false =>
                  try dsimp at rest
                  obtain ⟨⟨status, changed⟩, called, pack⟩ := returnedBind rest
                  have finish := request_component_frame called
                all_goals
                  cases status <;>
                    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame.from] at pack <;>
                    obtain ⟨_, rfl⟩ := pack <;> exact prior.trans finish
        · simp [idle] at rest
          obtain ⟨_, rfl⟩ := rest
          exact prior

/-- Retirement edits only the selected producer. The exact closure callback
    also preserves the frame carried by the native dispatch. -/
theorem service_dispatch_frame {before dispatched after : NativeEngine} {work : StartupWork}
    {handled result : core.result.Result engine.StepEffect engine.EngineError}
    (dispatch : engine.Engine.dispatch nativeStorage before work = .ok (handled, dispatched))
    (preserved : StateFrame before dispatched)
    (service : engine.Engine.service nativeStorage before work = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.service at service
  obtain ⟨owner, _, rest⟩ := returnedBind service
  rw [dispatch, Std.bind_ok] at rest
  cases handled with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact preserved
  | Ok effect =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    cases owner with
    | none =>
      cases Result.ok_injective rest
      exact preserved
    | some target =>
      simp only [Vec.deref_mut, lift, Std.bind_ok] at rest
      obtain ⟨⟨found, replace⟩, selected, rest⟩ := returnedBind rest
      change Result.ok (dispatched.tables.val[target.val]?, dispatched.tables.slice.set_opt target) = _ at selected
      cases Result.ok_injective selected
      cases stored : dispatched.tables.val[target.val]? with
      | none =>
        simp only [stored] at rest
        cases Result.ok_injective rest
        exact preserved.trans
          (frame_set_opt (target := target) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [stored]))
      | some table =>
        simp only [stored] at rest
        obtain ⟨⟨retired, count⟩, _, rest⟩ := returnedBind rest
        obtain ⟨reply, _, rest⟩ := returnedBind rest
        let changed : engine.Table := { table with producer := { table.producer with outstanding := count } }
        let current : NativeEngine := { dispatched with
          tables := { slice := dispatched.tables.slice.set_opt target (some changed) } }
        have frame : StateFrame dispatched current :=
          frame_set_opt (target := target) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [stored, changed])
        cases reply with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at rest
          obtain ⟨_, rfl⟩ := rest
          exact preserved.trans frame
        | Ok accepted =>
          simp at rest
          obtain ⟨⟨status, finished⟩, closing, packed⟩ := returnedBind rest
          have callback := try_close_frame (before := current) closing
          cases status <;>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at packed <;>
            obtain ⟨_, rfl⟩ := packed <;> exact preserved.trans (frame.trans callback)

/-- The owner debt update and the actual close callback both preserve pending
    tickets and retained buffers. -/
theorem retire_close_frame {before after : NativeEngine} {target : Usize} {table : engine.Table}
    {remaining : Usize} {result : core.result.Result Unit engine.EngineError}
    (selected : before.tables.val[target.val]? = some table)
    (closed : engine.Engine.try_close nativeStorage
      { before with
        tables := before.tables.set target { table with
          producer := { table.producer with outstanding := remaining } } } target =
      .ok (result, after)) : StateFrame before after := by
  refine StateFrame.trans ?_ (try_close_frame closed)
  exact frame_set rfl List.prefix_rfl selected (Vec.set_val_eq ..) List.prefix_rfl

/-- The physical root list is a prefix when its engine mutation preserves
    rows in the existing root slot. -/
theorem StateFrame.root_rows {before after : NativeEngine} (frame : StateFrame before after) :
    (⟨before⟩ : Query).rootRows <+: (⟨after⟩ : Query).rootRows := by
  unfold Query.rootRows
  rw [frame.root]
  cases root : before.root with
  | none => exact List.prefix_rfl
  | some target =>
    cases found : before.tables.val[target.val]? with
    | none => simp [found]
    | some table =>
      obtain ⟨later, laterAt, kept⟩ := frame.rows target.val table found
      simpa [found, laterAt] using kept

private theorem publish_queue_prefix {Row : Type} {closed : Bool}
    {leaves nextLeaves : Vec (Option Usize)} {path readers target : Usize} {rows nextRows : Vec Row}
    {row : Row} {outstanding nextOutstanding : Outstanding} {queued nextQueue : List StartupTicket}
    {ticket next : U64} {event : core.result.Result delivery.Publication delivery.DeliveryError}
    (returned : publication.publish_leaf deliveryWriter fifo closed leaves path rows readers row outstanding target
      queued ticket = .ok (event, nextLeaves, nextRows, nextOutstanding, nextQueue, next)) : queued <+: nextQueue := by
  unfold publication.publish_leaf at returned
  split at returned
  · cases Result.ok_injective returned; exact List.prefix_rfl
  · obtain ⟨blocked, _, rest⟩ := returnedBind returned
    cases blocked with
    | true => cases Result.ok_injective rest; exact List.prefix_rfl
    | false =>
      obtain ⟨⟨committed, stored, buffer⟩, _, finish⟩ := returnedBind rest
      cases committed with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at finish
        rw [← finish.2.2.2.2.1]
      | Ok outcome =>
        obtain ⟨counts, event⟩ := outcome
        simp [core.result.Result.Insts.CoreOpsTry.branch] at finish
        cases event with
        | Duplicate =>
          cases Result.ok_injective finish
          exact List.prefix_rfl
        | Appended row count =>
          dsimp only at finish
          split at finish
          · obtain ⟨wake, _, rest⟩ := returnedBind finish
            obtain ⟨⟨allocated, pending⟩, scheduled, remaining⟩ := returnedBind rest
            have kept := schedule_prefix scheduled
            cases allocated <;>
              simp [core.option.Option.ok_or,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at remaining <;>
              rw [← remaining.2.2.2.2.1] <;> exact kept
          · simp at finish; rw [← finish.2.2.2.2.1]

theorem advance_publication_key_frame {before after : NativeEngine} {target path : Usize}
    {phase : publication.PublishPhase} {row : rwlog_native_answers.Answer}
    {result : core.result.Result (Option (Usize × publication.PublishPhase)) engine.EngineError}
    (returned : engine.Engine.advance_publication_key nativeStorage before target path phase row =
      .ok (result, after)) : StateFrame before after := by
  unfold engine.Engine.advance_publication_key at returned
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨entry, replace⟩, selected, rest⟩ := returnedBind returned
  change Result.ok (before.tables.val[target.val]?, before.tables.slice.set_opt target) = _ at selected
  cases Result.ok_injective selected
  cases found : before.tables.val[target.val]? with
  | none =>
    simp only [found] at rest
    cases Result.ok_injective rest
    exact frame_set_opt (target := target) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [found])
  | some table =>
    simp only [found] at rest
    obtain ⟨_, _, rest⟩ := returnedBind rest
    obtain ⟨⟨_, _⟩, _, rest⟩ := returnedBind rest
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    exact frame_set_opt (target := target) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [found])

theorem commit_publication_frame {before after : NativeEngine} {target path : Usize}
    {row : rwlog_native_answers.Answer}
    {result : core.result.Result delivery.Publication engine.EngineError}
    (returned : engine.Engine.commit_publication_leaf nativeStorage before target path row =
      .ok (result, after)) : StateFrame before after := by
  unfold engine.Engine.commit_publication_leaf at returned
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨entry, replace⟩, selected, rest⟩ := returnedBind returned
  change Result.ok (before.tables.val[target.val]?, before.tables.slice.set_opt target) = _ at selected
  cases Result.ok_injective selected
  cases found : before.tables.val[target.val]? with
  | none =>
    simp only [found] at rest
    cases Result.ok_injective rest
    exact frame_set_opt (target := target) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [found])
  | some table =>
    simp only [found] at rest
    obtain ⟨⟨event, idx, rows, _, queued, _⟩, committed, rest⟩ := returnedBind rest
    unfold publication.RowIndex.publish at committed
    obtain ⟨⟨raw, leaves, rows', _, _, _⟩, written, restIndex⟩ := returnedBind committed
    have agenda := publish_queue_prefix written
    have rowsAt := RwLogVerified.NativePublication.publish_leaf_rows _ _ _ _ _ _ _ _ _ _ _ _ written
    cases Result.ok_injective restIndex
    obtain ⟨_, _, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    have retained : table.rows.val <+: rows.val := by
      cases event with
      | Err error => change rows.val = table.rows.val at rowsAt; rw [rowsAt]
      | Ok event =>
        cases event with
        | Duplicate => change rows.val = table.rows.val at rowsAt; rw [rowsAt]
        | Appended index readers =>
          change rows.val = table.rows.val ++ [row] ∧ _ at rowsAt
          rw [rowsAt.1]
          exact List.prefix_append _ _
    exact frame_set_opt (target := target) rfl agenda (Slice.set_opt_val_eq ..) (by simpa [found] using retained)

theorem publish_frame {before after : NativeEngine} {target : Usize}
    {task : publication.RowPublication rwlog_native_answers.Answer}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.publish nativeStorage before target task = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.publish at returned
  obtain ⟨⟨status, advanced⟩, called, rest⟩ := returnedBind returned
  have frame := advance_publication_key_frame called
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact frame
  | Ok cursor =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    cases cursor with
    | none =>
      obtain ⟨⟨event, stored⟩, called, finished⟩ := returnedBind rest
      have commit := commit_publication_frame called
      cases event with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at finished
        obtain ⟨_, rfl⟩ := finished
        exact frame.trans commit
      | Ok outcome =>
        cases outcome <;> simp at finished <;> obtain ⟨_, rfl⟩ := finished <;> exact frame.trans commit
    | some cursor =>
      obtain ⟨path, phase⟩ := cursor
      obtain ⟨⟨status, queued⟩, pushed, finished⟩ := returnedBind rest
      have posted := push_frame pushed
      cases status <;>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at finished <;>
        obtain ⟨_, rfl⟩ := finished <;> exact frame.trans posted

private theorem set_phase_frame {before after : NativeEngine} {phase : completion.RootPhase}
    {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.set_completion_phase nativeStorage before phase = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.set_completion_phase at returned
  cases phaseAt : before.completion <;>
    simp [phaseAt, core.option.Option.as_mut] at returned <;>
    obtain ⟨_, rfl⟩ := returned <;> exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl

private theorem extend_layer_frame {before after : NativeEngine}
    {result : core.result.Result (Option (Usize × Usize)) engine.EngineError}
    (returned : engine.Engine.extend_layer nativeStorage before = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.extend_layer at returned
  cases active : before.completion with
  | none =>
    simp [active, core.option.Option.as_mut] at returned
    obtain ⟨_, rfl⟩ := returned
    exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
  | some controller =>
    simp [active, core.option.Option.as_mut] at returned
    obtain ⟨⟨progress, plan, layers⟩, _, rest⟩ := returnedBind returned
    cases progress with
    | none =>
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
      obtain ⟨_, rfl⟩ := rest
      exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
    | some progress =>
      cases progress <;>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at rest <;>
        obtain ⟨_, rfl⟩ := rest <;> exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl

theorem build_completion_frame {before after : NativeEngine}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.build_completion nativeStorage before = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.build_completion at returned
  cases active : before.completion with
  | none =>
    simp [active, core.option.Option.as_ref, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at returned
    obtain ⟨_, rfl⟩ := returned
    exact StateFrame.refl _
  | some controller =>
    cases rootAt : before.root with
    | none =>
      simp [active, rootAt, core.option.Option.as_ref, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at returned
      obtain ⟨_, rfl⟩ := returned
      exact StateFrame.refl _
    | some root =>
      simp [active, rootAt, core.option.Option.as_ref, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch] at returned
      obtain ⟨building, _, rest⟩ := returnedBind returned
      cases building with
      | false => simp at rest; obtain ⟨_, rfl⟩ := rest; exact StateFrame.refl _
      | true =>
        simp at rest
        obtain ⟨⟨status, extended⟩, native, finish⟩ := returnedBind rest
        have frame := extend_layer_frame native
        cases status with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at finish
          obtain ⟨_, rfl⟩ := finish
          exact frame
        | Ok addresses =>
          simp at finish
          cases addresses
          case' none =>
            obtain ⟨⟨reply, queued⟩, called, phased⟩ := returnedBind finish
            have posted := frame.trans (push_frame called)
          case' some pair =>
            obtain ⟨upper, retained⟩ := pair
            obtain ⟨⟨reply, queued⟩, called, phased⟩ := returnedBind finish
            have posted := frame.trans (watch_frame called)
          all_goals
            cases reply with
            | Err error =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at phased
              obtain ⟨_, rfl⟩ := phased
              exact posted
            | Ok value =>
              simp at phased
              obtain ⟨⟨reply, state⟩, written, packed⟩ := returnedBind phased
              have retained := posted.trans (set_phase_frame written)
              cases reply <;>
                simp [
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at packed <;>
                obtain ⟨_, rfl⟩ := packed <;> exact retained

private theorem restrict_row_frame {before after : NativeEngine} {target : Usize}
    {row : rwlog_native_answers.Answer} {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.restrict_row nativeStorage before target row = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.restrict_row at returned
  obtain ⟨table, _, rest⟩ := returnedBind returned
  obtain ⟨guard, _, rest⟩ := returnedBind rest
  obtain ⟨reply, _, rest⟩ := returnedBind rest
  cases reply with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact StateFrame.refl _
  | Ok restriction =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, alloc.sync.Arc.new] at rest
    obtain ⟨_, _, scheduled⟩ := returnedBind rest
    exact schedule_kernel_frame scheduled

theorem kernel_frame {before after : NativeEngine} {target : Usize} {id : U64}
    {task : rwlog_native_answers.AnswerJob} {key : Bool} {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.kernel nativeStorage before target id task key = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.kernel at returned
  obtain ⟨⟨_, replace⟩, _, rest⟩ := returnedBind returned
  obtain ⟨⟨_, arena⟩, _, rest⟩ := returnedBind rest
  obtain ⟨verdict, _, rest⟩ := returnedBind rest
  cases verdict with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
  | Ok progress =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    cases progress with
    | Pending job =>
      obtain ⟨⟨status, queued⟩, scheduled, packed⟩ := returnedBind rest
      have posted := push_frame scheduled
      have kept : StateFrame before queued := by
        refine StateFrame.trans ?_ posted
        exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
      have retained := kept
      cases status <;>
        simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at packed <;>
        obtain ⟨_, rfl⟩ := packed <;> exact retained
    | Ready output =>
      obtain ⟨⟨retired, count⟩, _, rest⟩ := returnedBind rest
      obtain ⟨reply, _, rest⟩ := returnedBind rest
      cases reply with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
        obtain ⟨_, rfl⟩ := rest
        exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
      | Ok unitValue =>
        simp at rest
        cases output with
        | none =>
          cases Result.ok_injective rest
          exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
        | some row =>
          cases key
          case' false =>
            try dsimp only at rest
            obtain ⟨⟨status, queued⟩, scheduled, packed⟩ := returnedBind rest
            have step := start_reduction_frame scheduled
          case' true =>
            try dsimp only at rest
            obtain ⟨_, _, rest⟩ := returnedBind rest
            obtain ⟨checked, _, rest⟩ := returnedBind rest
            cases checked
            case' false =>

              obtain ⟨⟨status, queued⟩, scheduled, packed⟩ := returnedBind rest
              have step := restrict_row_frame scheduled
            case' true =>

              obtain ⟨⟨status, queued⟩, scheduled, packed⟩ := returnedBind rest
              have step := start_reduction_frame scheduled
          all_goals
            have kept : StateFrame before queued := by
              refine StateFrame.trans ?_ step
              exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
            have retained := kept
            cases status <;>
              simp [
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at packed <;>
              obtain ⟨_, rfl⟩ := packed <;> exact retained

theorem reduce_frame {before after : NativeEngine} {target : Usize}
    {task : reduction.ReductionJob row_constraints.RowReduction}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.reduce nativeStorage before target task = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.reduce at returned
  obtain ⟨_, _, rest⟩ := returnedBind returned
  obtain ⟨⟨_, ground⟩, _, rest⟩ := returnedBind rest
  obtain ⟨reply, _, rest⟩ := returnedBind rest
  cases reply with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
  | Ok progress =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    cases progress with
    | Pending next =>
      obtain ⟨⟨status, queued⟩, admitted, packed⟩ := returnedBind rest
      have posted := push_frame admitted
      have kept : StateFrame before queued := by
        refine StateFrame.trans ?_ posted
        exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
      have retained := kept
      cases status <;>
        simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at packed <;>
        obtain ⟨_, rfl⟩ := packed <;> exact retained
    | Ready output =>
      obtain ⟨⟨_, count⟩, _, rest⟩ := returnedBind rest
      obtain ⟨retired, _, rest⟩ := returnedBind rest
      cases retired with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
        obtain ⟨_, rfl⟩ := rest
        exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
      | Ok unitValue =>
        simp at rest
        cases output with
        | none =>
          cases Result.ok_injective rest
          exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
        | some row =>
          simp [alloc.sync.Arc.new] at rest
          obtain ⟨⟨status, queued⟩, started, packed⟩ := returnedBind rest
          have published := start_publication_frame started
          have kept : StateFrame before queued := by
            refine StateFrame.trans ?_ published
            exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
          have retained := kept
          cases status <;>
            simp [
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at packed <;>
            obtain ⟨_, rfl⟩ := packed <;> exact retained

private theorem publish_from_frame {before after : NativeEngine} {root source index : Usize}
    {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.publish_from nativeStorage before root source index = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.publish_from at returned
  obtain ⟨row, _, rest⟩ := returnedBind returned
  cases row with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact StateFrame.refl _
  | some retained =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      alloc.sync.Arc.Insts.CoreCloneClone.clone] at rest
    exact start_publication_frame rest

theorem copy_completion_frame {before after : NativeEngine} {root : Usize}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.copy_completion nativeStorage before root = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.copy_completion at returned
  obtain ⟨different, _, returned⟩ := returnedBind returned
  cases different
  case' true =>
    cases Result.ok_injective returned
    exact .refl _
  case' false =>
    simp at returned
    cases known : before.completion
    case' none =>
      simp [known, core.option.Option.as_ref, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at returned
      obtain ⟨_, rfl⟩ := returned
      exact .refl _
    case' some controller =>
      simp [known, core.option.Option.as_ref, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at returned
      cases phase : controller.phase
      case' Copy source next limit =>
        simp only [phase] at returned
        obtain ⟨rootAt, _, returned⟩ := returnedBind returned
        cases rootAt
        case' none =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at returned
          obtain ⟨_, rfl⟩ := returned
          exact .refl _
        case' some rootTable =>
          simp at returned
          obtain ⟨sourceAt, _, returned⟩ := returnedBind returned
          cases sourceAt
          case' none =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at returned
            obtain ⟨_, rfl⟩ := returned
            exact .refl _
          case' some sourceTable =>
            simp at returned
            obtain ⟨accepts, _, returned⟩ := returnedBind returned
            cases accepts
            case' false =>
              cases Result.ok_injective returned
              exact .refl _
            case' true =>
              simp at returned
              obtain ⟨cursor, _, rest⟩ := returnedBind returned
              cases cursor with
              | none =>
                obtain ⟨⟨status, phased⟩, written, packed⟩ := returnedBind rest
                have retained := set_phase_frame written
                cases status <;>
                  simp [
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from] at packed <;>
                  obtain ⟨_, rfl⟩ := packed <;> exact retained
              | some cursor =>
                obtain ⟨⟨status, published⟩, submitted, rest⟩ := returnedBind rest
                have copied := publish_from_frame submitted
                cases status with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from] at rest
                  obtain ⟨_, rfl⟩ := rest
                  exact copied
                | Ok ready =>
                  simp at rest
                  cases more : cursor.more with
                  | false =>
                    try simp only [more, Bool.false_eq_true, ite_false] at rest
                    obtain ⟨⟨status, phased⟩, written, packed⟩ := returnedBind rest
                    have retained := copied.trans (set_phase_frame written)
                    cases status <;>
                      simp [
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame.from] at packed <;>
                      obtain ⟨_, rfl⟩ := packed <;> exact retained
                  | true =>
                    try simp only [more, ite_true] at rest
                    obtain ⟨⟨status, scheduled⟩, called, rest⟩ := returnedBind rest
                    have enqueued := copied.trans (push_frame called)
                    cases status with
                    | Err error =>
                      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame.from] at rest
                      obtain ⟨_, rfl⟩ := rest
                      exact enqueued
                    | Ok ready =>
                      simp at rest
                      obtain ⟨⟨status, phased⟩, written, packed⟩ := returnedBind rest
                      have retained := enqueued.trans (set_phase_frame written)
                      cases status <;>
                        simp [
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame.from] at packed <;>
                        obtain ⟨_, rfl⟩ := packed <;> exact retained

      all_goals simp [phase] at returned; obtain ⟨_, rfl⟩ := returned; exact .refl _

private abbrev nativeDeliveryWork :=
  producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork
    rwlog_native_answers.AnswerJob (publication.RowPublication (alloc.sync.Arc rwlog_native_answers.Answer))
    (reduction.ReductionJob row_constraints.RowReduction) rwlog_term.view.JoinHead

private theorem wake_queue_prefix {Route : Type} {readers nextReaders : Vec (delivery.Reader Route)}
    {rows source next limit : Usize} {queue after : List StartupTicket} {ticket allocated : U64}
    {result : core.result.Result delivery.Woken delivery.DeliveryError}
    (returned : delivery.service_wake nativeDeliveryWork fifo readers rows source next limit queue ticket =
      .ok (result, nextReaders, after, allocated)) : queue <+: after := by
  unfold delivery.service_wake at returned
  obtain ⟨⟨status, updated⟩, _, rest⟩ := returnedBind returned
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    rw [← rest.2.2.1]
  | Ok woken =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    cases armed : woken.armed
    case' false =>
      simp [armed] at rest
      cases successorAt : woken.successor
      case' none => simp [successorAt] at rest; rw [← rest.2.2.1]
      case' some successor =>
        simp only [successorAt] at rest
        obtain ⟨wake, _, rest⟩ := returnedBind rest
        obtain ⟨⟨nextTicket, queued⟩, posted, rest⟩ := returnedBind rest
        have kept := schedule_prefix posted
        cases nextTicket <;>
          simp [core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at rest <;> rw [← rest.2.2.1] <;> exact kept
    case' true =>
      simp [armed] at rest
      obtain ⟨wake, _, rest⟩ := returnedBind rest
      obtain ⟨⟨nextTicket, queued⟩, posted, rest⟩ := returnedBind rest
      have kept := schedule_prefix posted
      cases nextTicket with
      | none =>
        simp [core.option.Option.ok_or,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
        rw [← rest.2.2.1]
        exact kept
      | some nextTicket =>
        simp [core.option.Option.ok_or] at rest
        cases successorAt : woken.successor
        case' none => simp [successorAt] at rest; rw [← rest.2.2.1]; exact kept
        case' some successor =>
          simp only [successorAt] at rest
          obtain ⟨wake, _, rest⟩ := returnedBind rest
          obtain ⟨⟨finalTicket, finalQueue⟩, posted, rest⟩ := returnedBind rest
          have extended := kept.trans (schedule_prefix posted)
          cases finalTicket <;>
            simp [
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at rest <;> rw [← rest.2.2.1] <;> exact extended

theorem wake_frame {before after : NativeEngine} {source next limit : Usize}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.wake nativeStorage before source next limit = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.wake at returned
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨table, put⟩, borrowed, rest⟩ := returnedBind returned
  change Result.ok (before.tables.val[source.val]?, before.tables.slice.set_opt source) = _ at borrowed
  cases Result.ok_injective borrowed
  cases found : before.tables.val[source.val]? with
  | none =>
    simp only [found] at rest
    cases Result.ok_injective rest
    exact frame_set_opt (target := source) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [found])
  | some table =>
    simp only [found] at rest
    obtain ⟨⟨status, readers, queued, ticket⟩, called, rest⟩ := returnedBind rest
    have kept := wake_queue_prefix called
    cases status with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
      obtain ⟨mapped, _, rest⟩ := returnedBind rest
      cases Result.ok_injective rest
      exact frame_set_opt (target := source) rfl kept (Slice.set_opt_val_eq ..) (by simp [found])
    | Ok woken =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
      obtain ⟨_, rfl⟩ := rest
      exact frame_set_opt (target := source) rfl kept (Slice.set_opt_val_eq ..) (by simp [found])

theorem close_readers_frame {before after : NativeEngine} {source next limit : Usize}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.close_readers nativeStorage before source next limit = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.close_readers at returned
  obtain ⟨selected, _, rest⟩ := returnedBind returned
  cases selected with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
    obtain ⟨_, rfl⟩ := rest
    exact .refl _
  | some table =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at rest
    obtain ⟨notice, _, rest⟩ := returnedBind rest
    cases notice with
    | none =>
      simp [
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
      obtain ⟨_, rfl⟩ := rest
      exact .refl _
    | some address =>
      obtain ⟨target, successor⟩ := address
      simp at rest
      obtain ⟨⟨status, checked⟩, called, rest⟩ := returnedBind rest
      have frame := try_close_frame called
      cases status with
      | Err error =>
        simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
        obtain ⟨_, rfl⟩ := rest
        exact frame
      | Ok notified =>
        simp at rest
        cases successor with
        | none => cases Result.ok_injective rest; exact frame
        | some next =>
          obtain ⟨⟨status, queued⟩, called, rest⟩ := returnedBind rest
          have retained := frame.trans (push_frame called)
          cases status <;>
            simp [
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at rest <;>
            obtain ⟨_, rfl⟩ := rest <;> exact retained

private abbrev nativeArrival :=
  engine.Engine.Insts.Rwlog_agendaCandidatesArrivalSinkJoinHeadEngineError nativeStorage

private abbrev nativePair :=
  engine.Engine.Insts.Rwlog_agendaCandidatesPairSinkJoinHeadArcAnswerEngineError nativeStorage

private theorem submit_match_frame {before after : NativeEngine} {target : Usize}
    {left right : alloc.sync.Arc rwlog_native_answers.Answer}
    {result : core.result.Result Unit engine.EngineError}
    (returned : nativePair.submit_match before target left right = .ok (result, after)) :
    StateFrame before after := by
  change engine.Engine.Insts.Rwlog_agendaCandidatesPairSinkJoinHeadArcAnswerEngineError.submit_match
    nativeStorage before target left right = _ at returned
  unfold engine.Engine.Insts.Rwlog_agendaCandidatesPairSinkJoinHeadArcAnswerEngineError.submit_match at returned
  obtain ⟨job, _, started⟩ := returnedBind returned
  exact schedule_kernel_frame started

private theorem service_pair_frame {before after : NativeEngine} {work : candidates.JoinWork rwlog_term.view.JoinHead}
    {result : core.result.Result candidates.Joined engine.EngineError}
    (returned : candidates.service_pair rwlog_term.view.JoinHead.Insts.CoreMarkerCopy
      engine.EngineError.Insts.CoreMarkerCopy nativeArrival nativePair before work .InvalidTask =
      .ok (result, after)) : StateFrame before after := by
  unfold candidates.service_pair at returned
  obtain ⟨⟨key, same, other⟩, _, rest⟩ := returnedBind returned
  obtain ⟨next, _, rest⟩ := returnedBind rest
  cases next with
  | Invalid => cases Result.ok_injective rest; exact .refl _
  | Finished => cases Result.ok_injective rest; exact .refl _
  | Row index cursor =>
    dsimp only at rest
    split at rest
    · cases Result.ok_injective rest; exact .refl _
    · obtain ⟨⟨leftSource, leftIndex, rightSource, rightIndex⟩, _, rest⟩ := returnedBind rest
      obtain ⟨left, _, rest⟩ := returnedBind rest
      cases left with
      | none =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
        obtain ⟨_, rfl⟩ := rest
        exact .refl _
      | some left =>
        simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at rest
        obtain ⟨right, _, rest⟩ := returnedBind rest
        cases right with
        | none =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at rest
          obtain ⟨_, rfl⟩ := rest
          exact .refl _
        | some right =>
          simp at rest
          obtain ⟨debt, _, rest⟩ := returnedBind rest
          cases debt with
          | none =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at rest
            obtain ⟨_, rfl⟩ := rest
            exact .refl _
          | some debt =>
            simp at rest
            obtain ⟨empty, _, rest⟩ := returnedBind rest
            split at rest
            case' isFalse => cases Result.ok_injective rest; exact .refl _
            case' isTrue =>
              obtain ⟨pairs, _, rest⟩ := returnedBind rest
              obtain ⟨remaining, _, rest⟩ := returnedBind rest
              cases remaining with
              | none =>
                simp [
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from] at rest
                obtain ⟨_, rfl⟩ := rest
                exact .refl _
              | some remaining =>
                simp at rest
                obtain ⟨recorded, updated, rest⟩ := returnedBind rest
                change ok { before with outstanding := { before.outstanding with pairs := remaining } } =
                  .ok recorded at updated
                cases Result.ok_injective updated
                obtain ⟨⟨reply, matched⟩, submitted, rest⟩ := returnedBind rest
                have kept : StateFrame before matched := by
                  refine StateFrame.trans ?_ (submit_match_frame submitted)
                  exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
                cases reply with
                | Err error =>
                  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                    core.convert.FromSame.from] at rest
                  obtain ⟨_, rfl⟩ := rest
                  exact kept
                | Ok accepted =>
                  simp at rest
                  split at rest
                  case' isFalse =>
                    obtain ⟨⟨status, queued⟩, posted, finish⟩ := returnedBind rest
                    have queuedFrame : StateFrame matched queued := push_frame posted
                    have changed := kept.trans queuedFrame
                    cases status <;>
                      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                        core.convert.FromSame.from] at finish <;>
                      obtain ⟨_, rfl⟩ := finish <;> exact changed
                  case' isTrue => cases Result.ok_injective rest; exact kept

theorem join_frame {before after : NativeEngine} {work : candidates.JoinWork rwlog_term.view.JoinHead}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.join nativeStorage before work = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.join at returned
  obtain ⟨selected, _, rest⟩ := returnedBind returned
  cases selected with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact .refl _
  | some table =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at rest
    cases installed : table.inputs
    case' Join inputs =>
      simp only [installed] at rest
      obtain ⟨left, _, rest⟩ := returnedBind rest
      obtain ⟨right, _, rest⟩ := returnedBind rest
      obtain ⟨⟨expected, other⟩, _, rest⟩ := returnedBind rest
      by_cases matched : work.arrival.source.val = expected.val
      case' neg =>
        simp [matched] at rest
        obtain ⟨_, rfl⟩ := rest
        exact .refl _
      case' pos =>
        by_cases opposed : work.arrival.opposite.val = other.val
        case' neg =>
          simp [matched, opposed] at rest
          obtain ⟨_, rfl⟩ := rest
          exact .refl _
        case' pos =>
          simp [matched, opposed] at rest
          obtain ⟨⟨status, state⟩, called, finished⟩ := returnedBind rest
          have kept := service_pair_frame called
          cases status <;>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at finished <;>
            obtain ⟨_, rfl⟩ := finished <;> exact kept
    all_goals simp only [installed] at rest; cases Result.ok_injective rest; exact .refl _

private abbrev nativeComponent :=
  engine.Engine.Insts.Rwlog_agendaCompletionComponentGraph nativeStorage

private theorem stamp_frame {before after : NativeEngine} {node : Usize} {stamp : U64}
    {result : core.result.Result Bool completion.ComponentError}
    (returned : nativeComponent.stamp before node stamp = .ok (result, after)) : StateFrame before after := by
  change engine.Engine.Insts.Rwlog_agendaCompletionComponentGraph.stamp nativeStorage before node stamp = _
    at returned
  unfold engine.Engine.Insts.Rwlog_agendaCompletionComponentGraph.stamp at returned
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨found, replace⟩, borrowed, rest⟩ := returnedBind returned
  change ok (before.tables.val[node.val]?, before.tables.slice.set_opt node) = _ at borrowed
  cases Result.ok_injective borrowed
  cases selected : before.tables.val[node.val]? with
  | none =>
    simp only [selected] at rest
    cases Result.ok_injective rest
    exact frame_set_opt (target := node) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [selected])
  | some table =>
    by_cases same : table.producer.mark = stamp <;>
      simp [selected, same] at rest <;>
      obtain ⟨_, rfl⟩ := rest <;>
      exact frame_set_opt (target := node) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [selected])

private theorem begin_component_frame {before after : NativeEngine} {root : Usize} {stamp : U64}
    {result : core.result.Result completion.ComponentProbe completion.ComponentError}
    (returned : completion.begin_component nativeComponent before root stamp = .ok (result, after)) :
    StateFrame before after := by
  unfold completion.begin_component at returned
  obtain ⟨⟨reserved, next⟩, _, rest⟩ := returnedBind returned
  cases reserved with
  | false =>
    simp at rest
    obtain ⟨_, rfl⟩ := rest
    exact .refl _
  | true =>
    simp at rest
    obtain ⟨⟨status, marked⟩, stamped, rest⟩ := returnedBind rest
    have kept := stamp_frame stamped
    cases status with
    | Err error =>
      simp at rest
      obtain ⟨_, rfl⟩ := rest
      exact kept
    | Ok changed =>
      simp at rest
      cases changed with
      | false =>
        simp at rest
        obtain ⟨_, rfl⟩ := rest
        exact kept
      | true =>
        simp at rest
        obtain ⟨extended, _, finish⟩ := returnedBind rest
        cases Result.ok_injective finish
        exact kept

private theorem discover_frame {before after : NativeEngine} {probe next : completion.ComponentProbe}
    {dependency : Option Usize} {result : core.result.Result Unit completion.ComponentError}
    (returned : completion.discover nativeComponent before probe dependency = .ok (result, after, next)) :
    StateFrame before after := by
  unfold completion.discover at returned
  cases dependency with
  | none =>
    cases Result.ok_injective returned
    exact .refl _
  | some source =>
    obtain ⟨⟨status, marked⟩, stamped, rest⟩ := returnedBind returned
    have kept := stamp_frame stamped
    cases status with
    | Err error =>
      cases Result.ok_injective rest
      exact kept
    | Ok changed =>
      cases changed with
      | false =>
        cases Result.ok_injective rest
        exact kept
      | true =>
        dsimp only at rest
        split at rest
        · cases Result.ok_injective rest; exact kept
        · obtain ⟨⟨reserved, entries⟩, _, rest⟩ := returnedBind rest
          cases reserved with
          | false =>
            cases Result.ok_injective rest
            exact kept
          | true =>
            obtain ⟨added, _, finish⟩ := returnedBind rest
            cases Result.ok_injective finish
            exact kept

private theorem service_component_frame {before after : NativeEngine}
    {probe next : completion.ComponentProbe} {result : core.result.Result completion.ProbeResult completion.ComponentError}
    (returned : completion.service_component nativeComponent before probe = .ok (result, after, next)) :
    StateFrame before after := by
  unfold completion.service_component at returned
  split at returned
  · cases Result.ok_injective returned; exact .refl _
  · obtain ⟨⟨visit, remaining⟩, _, rest⟩ := returnedBind returned
    cases visit with
    | none =>
      cases Result.ok_injective rest
      exact .refl _
    | some node =>
      obtain ⟨status, _, rest⟩ := returnedBind rest
      cases status with
      | Err error => cases Result.ok_injective rest; exact .refl _
      | Ok dependencies =>
        cases dependencies with
        | none => cases Result.ok_injective rest; exact .refl _
        | some pair =>
          obtain ⟨left, right⟩ := pair
          obtain ⟨⟨status, discovered, nextProbe⟩, called, rest⟩ := returnedBind rest
          have kept := discover_frame called
          cases status with
          | Err error => cases Result.ok_injective rest; exact kept
          | Ok accepted =>
            obtain ⟨⟨status, checked, advanced⟩, called, rest⟩ := returnedBind rest
            have complete := kept.trans (discover_frame called)
            cases status with
            | Err error => cases Result.ok_injective rest; exact complete
            | Ok accepted =>
              obtain ⟨empty, _, rest⟩ := returnedBind rest
              cases empty <;> cases Result.ok_injective rest <;> exact complete

private theorem finish_component_frame {before after : NativeEngine}
    {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.finish_component nativeStorage before = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.finish_component at returned
  dsimp only at returned
  split at returned
  case' isFalse =>
    obtain ⟨empty, _, rest⟩ := returnedBind returned
    cases empty
    case' true =>
      cases Result.ok_injective rest
      exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
    case' false => clear returned
  all_goals
    first
    | obtain ⟨⟨status, queued⟩, called, finish⟩ := returnedBind rest
      have kept := push_frame called
    | obtain ⟨⟨status, queued⟩, called, finish⟩ := returnedBind returned
      have kept := push_frame called
    cases status <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at finish <;>
      obtain ⟨_, rfl⟩ := finish <;> exact kept

private theorem clear_requested_frame {before : NativeEngine} {root : Usize}
    {table : engine.Table} {replace : engine.Table → Vec engine.Table}
    (borrowed : Vec.index_mut_usize before.tables root = .ok (table, replace)) :
    StateFrame before { before with tables := replace { table with closure_requested := false } } := by
  obtain ⟨selected, rfl⟩ := index_mut_read ((Vec.index_mut_slice_index before.tables root).trans borrowed)
  exact frame_set rfl List.prefix_rfl selected (Vec.set_val_eq ..) List.prefix_rfl

theorem service_closure_frame {before after : NativeEngine}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.service_closure nativeStorage before = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.service_closure at returned
  cases active : before.closure_probe
  case' none =>
    simp [active, core.option.Option.take] at returned
    obtain ⟨⟨waiting, remaining⟩, _, rest⟩ := returnedBind returned
    cases waiting
    case' none =>
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at rest
      obtain ⟨_, rfl⟩ := rest
      exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
    case' some root =>
      simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at rest
      obtain ⟨sealed, _, rest⟩ := returnedBind rest
      cases sealed
      case' Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
        obtain ⟨_, rfl⟩ := rest
        exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
      case' Ok settled sealedRead =>
        simp at rest
        by_cases immediate : settled = true
        case' pos => simp [immediate] at rest
        case' neg =>
          simp [immediate] at rest
          obtain ⟨table, _, rest⟩ := returnedBind rest
          split at rest
          case' isTrue =>
            obtain ⟨⟨status, started⟩, called, rest⟩ := returnedBind rest
            have beginning : StateFrame before started := by
              refine StateFrame.trans ?_ (begin_component_frame called)
              exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
            cases status
            case' Err error =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
              obtain ⟨_, _, rest⟩ := returnedBind rest
              cases Result.ok_injective rest
              exact beginning
            case' Ok probe => simp at rest
        case' pos | neg.isFalse =>
          obtain ⟨⟨table, replace⟩, borrowed, rest⟩ := returnedBind rest
          obtain ⟨⟨status, finished⟩, called, finish⟩ := returnedBind rest
          have cleared := clear_requested_frame borrowed
          have frame : StateFrame before finished := by
            refine cleared.trans (StateFrame.trans ?_ (finish_component_frame called))
            exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
          cases status <;>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at finish <;>
            obtain ⟨_, rfl⟩ := finish <;> exact frame
  case' some probe =>
    simp [active, core.option.Option.take] at returned
    have rest := returned
    have beginning : StateFrame before { before with closure_probe := none } :=
      frame_same_tables rfl List.prefix_rfl List.prefix_rfl
  all_goals
    obtain ⟨⟨status, probed, next⟩, walked, rest⟩ := returnedBind rest
    have frame := beginning.trans (service_component_frame walked)
    cases status with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at rest
      obtain ⟨_, _, finish⟩ := returnedBind rest
      cases Result.ok_injective finish
      exact frame
    | Ok action =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
      cases action
      case' Pending =>
        obtain ⟨⟨status, finished⟩, called, finish⟩ := returnedBind rest
        have kept : StateFrame before finished := by
          refine frame.trans (StateFrame.trans ?_ (finish_component_frame called))
          exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
      case' Busy root =>
        obtain ⟨⟨table, replace⟩, borrowed, rest⟩ := returnedBind rest
        obtain ⟨⟨status, finished⟩, called, finish⟩ := returnedBind rest
        have kept := frame.trans ((clear_requested_frame borrowed).trans (finish_component_frame called))
      case' Retry root =>
        obtain ⟨⟨table, replace⟩, borrowed, rest⟩ := returnedBind rest
        obtain ⟨⟨status, stepped⟩, called, rest⟩ := returnedBind rest
        have kept := frame.trans ((clear_requested_frame borrowed).trans (try_close_frame called))
      case' Sealed root =>
        obtain ⟨⟨table, replace⟩, borrowed, rest⟩ := returnedBind rest
        obtain ⟨⟨status, stepped⟩, called, rest⟩ := returnedBind rest
        have kept := frame.trans ((clear_requested_frame borrowed).trans (seal_table_frame called))
      case' Retry | Sealed =>
        cases status
        case' Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at rest
          obtain ⟨_, rfl⟩ := rest
          exact kept
        case' Ok accepted =>
          simp at rest
          obtain ⟨⟨status, finished⟩, called, finish⟩ := returnedBind rest
          have kept := kept.trans (finish_component_frame called)
      all_goals
        cases status <;>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at finish <;>
          obtain ⟨_, rfl⟩ := finish <;> exact kept

private theorem index_join_row_frame {before after : NativeEngine} {arrival : candidates.JoinArrival}
    {key : rwlog_term.view.JoinHead} {result : core.result.Result Unit engine.EngineError}
    (returned : nativeArrival.index_row before arrival key = .ok (result, after)) :
    StateFrame before after := by
  change engine.Engine.Insts.Rwlog_agendaCandidatesArrivalSinkJoinHeadEngineError.index_row
    nativeStorage before arrival key = _ at returned
  unfold engine.Engine.Insts.Rwlog_agendaCandidatesArrivalSinkJoinHeadEngineError.index_row at returned
  obtain ⟨⟨table, replace⟩, borrowed, rest⟩ := returnedBind returned
  obtain ⟨selected, rfl⟩ := index_mut_read borrowed
  obtain ⟨⟨own, place⟩, _, rest⟩ := returnedBind rest
  obtain ⟨⟨reply, index⟩, _, rest⟩ := returnedBind rest
  obtain ⟨status, _, rest⟩ := returnedBind rest
  obtain ⟨left, right⟩ := place index
  cases Result.ok_injective rest
  exact frame_set rfl List.prefix_rfl selected (Vec.set_val_eq ..) List.prefix_rfl

private theorem record_admission_frame {before after : NativeEngine} {target : Usize}
    {update : JoinStep} {outstanding : Usize}
    (returned : nativeArrival.record_admission before target update outstanding = .ok after) :
    StateFrame before after := by
  change engine.Engine.Insts.Rwlog_agendaCandidatesArrivalSinkJoinHeadEngineError.record_admission
    nativeStorage before target update outstanding = _ at returned
  unfold engine.Engine.Insts.Rwlog_agendaCandidatesArrivalSinkJoinHeadEngineError.record_admission at returned
  obtain ⟨⟨table, replace⟩, borrowed, rest⟩ := returnedBind returned
  obtain ⟨selected, rfl⟩ := index_mut_read borrowed
  obtain ⟨⟨later, replace⟩, borrowed, rest⟩ := returnedBind rest
  obtain ⟨laterAt, rfl⟩ := index_mut_read borrowed
  cases Result.ok_injective rest
  let middle : NativeEngine := { before with tables := before.tables.set target { table with left_seen := update.left_seen } }
  have leftFrame : StateFrame before middle :=
    frame_set rfl List.prefix_rfl selected (Vec.set_val_eq ..) List.prefix_rfl
  exact leftFrame.trans (frame_set rfl List.prefix_rfl laterAt (Vec.set_val_eq ..) List.prefix_rfl)

private theorem admit_delivery_frame {before after : NativeEngine} {arrival : candidates.JoinArrival}
    {key : Option rwlog_term.view.JoinHead} {result : core.result.Result delivery.Arrival engine.EngineError}
    (returned : candidates.admit_delivery rwlog_term.view.JoinHead.Insts.CoreMarkerCopy
      rwlog_term.view.JoinHead.Insts.CoreCmpPartialEqJoinHead nativeArrival before arrival key
      .Open .InvalidTask .Capacity = .ok (result, after)) : StateFrame before after := by
  unfold candidates.admit_delivery at returned
  obtain ⟨rigid, _, rest⟩ := returnedBind returned
  obtain ⟨⟨left, right⟩, _, rest⟩ := returnedBind rest
  obtain ⟨wanted, _, rest⟩ := returnedBind rest
  obtain ⟨admitted, _, rest⟩ := returnedBind rest
  cases admitted with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact .refl _
  | some admission =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at rest
    obtain ⟨⟨indexed, reply⟩, storage, rest⟩ := returnedBind rest
    have kept : StateFrame before indexed := by
      cases key with
      | none => cases Result.ok_injective storage; exact .refl _
      | some key =>
        obtain ⟨⟨status, updated⟩, called, out⟩ := returnedBind storage
        cases Result.ok_injective out
        exact index_join_row_frame called
    cases reply with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at rest
      obtain ⟨_, rfl⟩ := rest
      exact kept
    | Ok ready =>
      simp at rest
      obtain ⟨count, _, rest⟩ := returnedBind rest
      obtain ⟨updated, _, rest⟩ := returnedBind rest
      cases updated with
      | none =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from] at rest
        obtain ⟨_, rfl⟩ := rest
        exact kept
      | some count =>
        simp at rest
        obtain ⟨recorded, called, rest⟩ := returnedBind rest
        have frame := kept.trans (record_admission_frame called)
        by_cases more : admission.frozen.count.val = 0
        · simp [more] at rest
          obtain ⟨_, rfl⟩ := rest
          exact frame
        · simp [more] at rest
          obtain ⟨⟨reply, queued⟩, posted, rest⟩ := returnedBind rest
          have extra : StateFrame recorded queued := push_frame posted
          cases reply <;>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at rest <;>
            obtain ⟨_, rfl⟩ := rest <;> exact frame.trans extra

theorem arrive_frame {before after : NativeEngine} {target : Usize} {rowId : candidates.RowId}
    {left : Bool} {answer : rwlog_native_answers.Answer} {result : core.result.Result delivery.Arrival engine.EngineError}
    (returned : engine.Engine.arrive nativeStorage before target rowId left answer = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.arrive at returned
  obtain ⟨selected, _, rest⟩ := returnedBind returned
  cases selected with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact .refl _
  | some table =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch] at rest
    cases installed : table.inputs
    case' Join inputs =>
      simp only [installed] at rest
      obtain ⟨leftInput, _, rest⟩ := returnedBind rest
      obtain ⟨rightInput, _, rest⟩ := returnedBind rest
      obtain ⟨⟨expected, other⟩, _, rest⟩ := returnedBind rest
      by_cases matched : rowId.node.val = expected.source.val
      · simp [matched] at rest
        obtain ⟨slot, _, rest⟩ := returnedBind rest
        obtain ⟨key, _, rest⟩ := returnedBind rest
        exact admit_delivery_frame rest
      · simp [matched] at rest
        obtain ⟨_, rfl⟩ := rest
        exact .refl _
    all_goals simp only [installed] at rest; cases Result.ok_injective rest; exact .refl _

private abbrev nativeRelay :=
  engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError nativeStorage

private abbrev nativeRead :=
  engine.Engine.Insts.Rwlog_agendaDeliveryRegisteredReadArcAnswerEngineError nativeStorage

private abbrev NativePayload :=
  delivery.Delivered delivery.Consumer (alloc.sync.Arc rwlog_native_answers.Answer)

private theorem take_payload_frame {before after : NativeEngine} {source reader : Usize}
    {result : core.result.Result NativePayload engine.EngineError}
    (returned : nativeRead.take_payload before source reader = .ok (result, after)) :
    StateFrame before after := by
  change engine.Engine.Insts.Rwlog_agendaDeliveryRegisteredReadArcAnswerEngineError.take_payload
    nativeStorage before source reader = _ at returned
  unfold engine.Engine.Insts.Rwlog_agendaDeliveryRegisteredReadArcAnswerEngineError.take_payload at returned
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨found, replace⟩, borrowed, rest⟩ := returnedBind returned
  change ok (before.tables.val[source.val]?, before.tables.slice.set_opt source) = _ at borrowed
  cases Result.ok_injective borrowed
  cases selected : before.tables.val[source.val]? with
  | none =>
    simp only [selected] at rest
    cases Result.ok_injective rest
    exact frame_set_opt (target := source) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [selected])
  | some table =>
    simp only [selected] at rest
    obtain ⟨⟨status, readers⟩, _, finish⟩ := returnedBind rest
    cases status with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at finish
      obtain ⟨_, _, finish⟩ := returnedBind finish
      cases Result.ok_injective finish
      exact frame_set_opt (target := source) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [selected])
    | Ok payload =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at finish
      obtain ⟨_, rfl⟩ := finish
      exact frame_set_opt (target := source) rfl List.prefix_rfl (Slice.set_opt_val_eq ..) (by simp [selected])

private theorem start_restricted_kernel_frame {before after : NativeEngine} {target : Usize}
    {job : rwlog_native_answers.AnswerJob} {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.start_restricted_kernel nativeStorage before target job = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.start_restricted_kernel at returned
  obtain ⟨table, _, rest⟩ := returnedBind returned
  obtain ⟨enforce, _, rest⟩ := returnedBind rest
  exact schedule_kernel_frame rest

private theorem submit_frame {before after : NativeEngine} {target source index : Usize}
    {route : delivery.Consumer} {row : alloc.sync.Arc rwlog_native_answers.Answer}
    {result : core.result.Result (Option delivery.Arrival) engine.EngineError}
    (returned : delivery.submit nativeRelay before target source index route row = .ok (result, after)) :
    StateFrame before after := by
  unfold delivery.submit at returned
  obtain ⟨closed, _, rest⟩ := returnedBind returned
  cases closed with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact .refl _
  | Ok closed =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    cases closed
    case' true =>
      cases Result.ok_injective rest
      exact .refl _
    case' false =>
      cases route
      case' Probe =>
        cases Result.ok_injective rest
        exact .refl _
      case' Forward target =>
        obtain ⟨⟨status, advanced⟩, called, packed⟩ := returnedBind rest
        have kept := start_publication_frame called
      case' Transport target left right =>
        obtain ⟨⟨status, advanced⟩, called, packed⟩ := returnedBind rest
        change engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.transport
          nativeStorage before target left right row = _ at called
        unfold engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.transport at called
        obtain ⟨job, _, scheduled⟩ := returnedBind called
        have kept := start_restricted_kernel_frame scheduled
      case' Hide target slots =>
        obtain ⟨⟨status, advanced⟩, called, packed⟩ := returnedBind rest
        change engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.hide
          nativeStorage before target slots row = _ at called
        unfold engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.hide at called
        obtain ⟨job, _, scheduled⟩ := returnedBind called
        have kept := schedule_kernel_frame scheduled
      case' JoinLeft target | JoinRight target =>
        obtain ⟨⟨status, advanced⟩, called, packed⟩ := returnedBind rest
        change engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.join
          nativeStorage before target source index _ row = _ at called
        unfold engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.join at called
        obtain ⟨answer, _, arrived⟩ := returnedBind called
        have kept := arrive_frame arrived
      all_goals
        cases status <;>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at packed <;>
          obtain ⟨_, rfl⟩ := packed <;> exact kept

private theorem relay_frame {before after : NativeEngine} {source reader : Usize} {payload : NativePayload}
    {result : core.result.Result (Option delivery.Arrival) engine.EngineError}
    (returned : delivery.relay nativeRelay before source reader payload = .ok (result, after)) :
    StateFrame before after := by
  unfold delivery.relay at returned
  obtain ⟨target, _, rest⟩ := returnedBind returned
  obtain ⟨⟨status, advanced⟩, submitted, rest⟩ := returnedBind rest
  have kept := submit_frame submitted
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact kept
  | Ok arrived =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    split at rest
    case' isTrue =>
      obtain ⟨⟨status, queued⟩, called, finish⟩ := returnedBind rest
      have frame := kept.trans (push_frame called)
    case' isFalse =>
      obtain ⟨⟨status, checked⟩, called, finish⟩ := returnedBind rest
      have frame := kept.trans (try_close_frame called)
    all_goals
      cases status <;>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at finish <;>
        obtain ⟨_, rfl⟩ := finish <;> exact frame

private theorem consume_active_frame {before after : NativeEngine} {source reader : Usize}
    {result : core.result.Result (CursorStep × Option delivery.Arrival) engine.EngineError}
    (returned : delivery.consume_active nativeRead nativeRelay before source reader = .ok (result, after)) :
    StateFrame before after := by
  unfold delivery.consume_active at returned
  obtain ⟨⟨status, sampled⟩, took, rest⟩ := returnedBind returned
  have read := take_payload_frame took
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact read
  | Ok payload =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      engine.Engine.Insts.Rwlog_agendaDeliveryRegisteredReadArcAnswerEngineError.record_deliveries] at rest
    obtain ⟨⟨status, forwarded⟩, handed, finish⟩ := returnedBind rest
    have kept : StateFrame before forwarded := by
      refine read.trans (StateFrame.trans ?_ (relay_frame handed))
      exact frame_same_tables rfl List.prefix_rfl List.prefix_rfl
    cases status <;>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at finish <;>
      obtain ⟨_, rfl⟩ := finish <;> exact kept

theorem consume_frame {before after : NativeEngine} {source reader : Usize}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.consume nativeStorage before source reader = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.consume at returned
  obtain ⟨⟨status, advanced⟩, called, report⟩ := returnedBind returned
  have kept := consume_active_frame called
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at report
    obtain ⟨_, rfl⟩ := report
    exact kept
  | Ok reportData =>
    obtain ⟨position, arrival⟩ := reportData
    cases arrival <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      rwlog_engine.core.option.Option.as_ref, core.option.Option.map, core.option.Option.map_or,
      engine.Engine.consume.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArrivalUsize.call_once,
      engine.Engine.consume.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrivalUsize.call_once] at report <;>
      obtain ⟨_, rfl⟩ := report <;> exact kept

private theorem unit_frame {before after : NativeEngine} {target : Usize}
    {key : rwlog_native_graph.demand.GroundKey} {result : core.result.Result Unit engine.EngineError}
    (returned : engine.Engine.unit nativeStorage before target key = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.unit at returned
  obtain ⟨candidate, _, rest⟩ := returnedBind returned
  obtain ⟨mapped, _, rest⟩ := returnedBind rest
  cases mapped with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact .refl _
  | Ok row =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    exact start_reduction_frame rest

private theorem subscribe_route_frame {before after : NativeEngine} {target : Usize}
    {edge : rwlog_native_graph.activation.Subscription}
    {result : core.result.Result registry.Registration engine.EngineError}
    (returned : engine.Engine.subscribe_route nativeStorage before target edge = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.subscribe_route at returned
  obtain ⟨consumer, _, subscribed⟩ := returnedBind returned
  exact subscribe_frame subscribed

private theorem join_input_frame {before after : NativeEngine} {target : Usize}
    {demand : rwlog_native_graph.activation.Demand} {left : Bool}
    {result : core.result.Result registry.Registration engine.EngineError}
    (returned : engine.Engine.join_input nativeStorage before target demand left = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.join_input at returned
  obtain ⟨consumer, _, subscribed⟩ := returnedBind returned
  exact subscribe_frame subscribed

private theorem register_probe_frame {before after : NativeEngine} {target : Usize}
    {key : rwlog_native_graph.demand.GroundKey} {probe : rwlog_native_graph.open_calls.CompletionProbe}
    {result : core.result.Result registry.Registration engine.EngineError}
    (returned : engine.Engine.register_probe nativeStorage before target key probe = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.register_probe at returned
  obtain ⟨⟨status, attached⟩, subscribed, rest⟩ := returnedBind returned
  have kept := subscribe_probe_frame subscribed
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact kept
  | Ok registration =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    obtain ⟨input, _, rest⟩ := returnedBind rest
    obtain ⟨⟨table, replace⟩, borrowed, rest⟩ := returnedBind rest
    obtain ⟨found, rfl⟩ := index_mut_read ((Vec.index_mut_slice_index attached.tables target).trans borrowed)
    cases Result.ok_injective rest
    exact kept.trans (frame_set rfl List.prefix_rfl found (Vec.set_val_eq ..) List.prefix_rfl)

theorem activate_frame {before after : NativeEngine} {target : Usize} {resolved : Option Usize}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.activate nativeStorage before target resolved = .ok (result, after)) :
    StateFrame before after := by
  unfold engine.Engine.activate at returned
  obtain ⟨status, _, rest⟩ := returnedBind returned
  cases status
  case' Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
    obtain ⟨_, rfl⟩ := rest
    exact .refl _
  case' Ok prepared receipt =>
    obtain ⟨demand, activation⟩ := prepared
    simp [core.result.Result.Insts.CoreOpsTry.branch] at rest
    cases activation
    case' Probe probe =>
      obtain ⟨⟨status, watched⟩, called, finish⟩ := returnedBind rest
      have kept := register_probe_frame called
      cases status <;>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at finish <;>
        obtain ⟨_, rfl⟩ := finish <;> exact kept
    case' Install event =>
      cases event
      case' Empty =>
        have kept := StateFrame.refl before
      case' Unit =>
        obtain ⟨⟨status, started⟩, called, rest⟩ := returnedBind rest
        have kept := unit_frame called
      case' Equation left right =>
        obtain ⟨⟨status, started⟩, called, rest⟩ := returnedBind rest
        unfold engine.Engine.equation at called
        obtain ⟨job, _, scheduled⟩ := returnedBind called
        have kept := start_restricted_kernel_frame scheduled
      case' Domain term =>
        obtain ⟨⟨status, started⟩, called, rest⟩ := returnedBind rest
        unfold engine.Engine.domain at called
        obtain ⟨job, _, scheduled⟩ := returnedBind called
        have kept := start_restricted_kernel_frame scheduled
      all_goals
        try
          have _ : StateFrame before started := kept
          cases status
          case' Err error =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at rest
            obtain ⟨_, rfl⟩ := rest
            exact kept
          case' Ok accepted => simp at rest
      all_goals
        try
          obtain ⟨⟨retired, count⟩, called, rest⟩ := returnedBind rest
          change producer.retire _ = _ at called
          obtain ⟨status, _, rest⟩ := returnedBind rest
          cases status <;>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at rest <;>
            obtain ⟨_, rfl⟩ := rest <;>
            exact kept.trans (frame_same_tables rfl List.prefix_rfl List.prefix_rfl)
      case' Subscribe first second =>
        obtain ⟨⟨status, received⟩, called, rest⟩ := returnedBind rest
        have kept := subscribe_route_frame called
        cases status
        case' Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at rest
          obtain ⟨_, rfl⟩ := rest
          exact kept
        case' Ok installed receipt =>
          simp at rest
          cases second
          case' some edge =>
            obtain ⟨⟨status, subscribed⟩, called, rest⟩ := returnedBind rest
            have kept := kept.trans (subscribe_route_frame called)
            cases status
            case' Err error =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from] at rest
              obtain ⟨_, rfl⟩ := rest
              exact kept
            case' Ok second receipt => simp at rest
      case' Join left right =>
        obtain ⟨⟨status, received⟩, called, rest⟩ := returnedBind rest
        have kept := join_input_frame called
        cases status
        case' Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at rest
          obtain ⟨_, rfl⟩ := rest
          exact kept
        case' Ok left receipt =>
          simp at rest
          obtain ⟨⟨status, subscribed⟩, called, rest⟩ := returnedBind rest
          have kept := kept.trans (join_input_frame called)
          cases status
          case' Err error =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at rest
            obtain ⟨_, rfl⟩ := rest
            exact kept
          case' Ok right receipt => simp at rest
      all_goals
        obtain ⟨firstInput, _, rest⟩ := returnedBind rest
        first
        | obtain ⟨⟨table, replace⟩, borrowed, rest⟩ := returnedBind rest
          obtain ⟨selected, rfl⟩ := index_mut_read ((Vec.index_mut_slice_index _ _).trans borrowed)
        | obtain ⟨secondInput, _, rest⟩ := returnedBind rest
          obtain ⟨⟨table, replace⟩, borrowed, rest⟩ := returnedBind rest
          obtain ⟨selected, rfl⟩ := index_mut_read ((Vec.index_mut_slice_index _ _).trans borrowed)
        obtain ⟨⟨retired, count⟩, _, rest⟩ := returnedBind rest
        obtain ⟨status, _, rest⟩ := returnedBind rest
        cases status <;>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at rest <;>
          obtain ⟨_, rfl⟩ := rest <;>
          exact kept.trans (frame_set rfl List.prefix_rfl selected (Vec.set_val_eq ..) List.prefix_rfl)

/-- Every returned native work dispatch preserves table-row prefixes and the
    existing FIFO tail. -/
theorem dispatch_frame {before after : NativeEngine} {work : StartupWork}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.dispatch nativeStorage before work = .ok (result, after)) :
    StateFrame before after := by
  cases work with
  | Activate target => exact activate_frame returned
  | ResumeActivation target instruction => exact activate_frame returned
  | Kernel target id job key => exact kernel_frame returned
  | Publish target state => exact publish_frame returned
  | Reduce target task => exact reduce_frame returned
  | Join task => exact join_frame returned
  | Wake source next limit => exact wake_frame returned
  | Consume source reader => exact consume_frame returned
  | CloseReaders source next limit => exact close_readers_frame returned
  | Closure => exact service_closure_frame returned
  | CheckClose target =>
    unfold engine.Engine.dispatch at returned
    obtain ⟨⟨status, checked⟩, called, finish⟩ := returnedBind returned
    have frame := try_close_frame called
    cases status <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at finish <;>
      obtain ⟨_, rfl⟩ := finish <;> exact frame
  | BuildCompletion => exact build_completion_frame returned
  | CopyCompletion target => exact copy_completion_frame returned

theorem service_frame {before after : NativeEngine} {work : StartupWork}
    {result : core.result.Result engine.StepEffect engine.EngineError}
    (returned : engine.Engine.service nativeStorage before work = .ok (result, after)) :
    StateFrame before after := by
  have goal := returned
  unfold engine.Engine.service at returned
  obtain ⟨owner, _, rest⟩ := returnedBind returned
  obtain ⟨⟨status, dispatched⟩, called, _⟩ := returnedBind rest
  exact service_dispatch_frame called (dispatch_frame called) goal

/-- A charged native pump consumes just its presented head and retains the
    remaining FIFO in order. Root rows are retained even on failed dispatches. -/
theorem PumpStep.frames {before after : NativeEngine} {effect : engine.StepEffect}
    (step : PumpStep before effect after) :
    (⟨before⟩ : Query).rootRows <+: (⟨after⟩ : Query).rootRows ∧
    ∀ head tail, before.pending = head :: tail → tail <+: after.pending := by
  cases step with
  | rejected active refused =>
    refine ⟨List.prefix_rfl, ?_⟩
    intro head tail pending
    obtain ⟨_, rfl⟩ := List.cons.inj (pending.symm.trans active.queue)
    exact List.prefix_rfl
  | @serviced selected rest next result dispatched active accepted called =>
    have kept := service_frame called
    refine ⟨?_, ?_⟩
    · cases result <;> exact kept.root_rows
    · intro head tail pending
      obtain ⟨_, rfl⟩ := List.cons.inj (pending.symm.trans active.queue)
      cases result <;> exact kept.queue

end rwlog_engine
