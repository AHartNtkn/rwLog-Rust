import RwlogEngine.Start
import RwLogVerified.RuntimeDeliveryInvariant
import RwLogVerified.Runtime.Term.Views

open Aeneas Aeneas.Std Result alloc.vec

namespace RwLogVerified.NativeDelivery

open rwlog_engine rwlog_engine.rwlog_agenda

noncomputable section

abbrev Answer := rwlog_native_answers.Answer
abbrev Reader := delivery.Reader delivery.Consumer
abbrev Payload := delivery.Delivered delivery.Consumer (alloc.sync.Arc Answer)

private abbrev registered := engine.Engine.Insts.Rwlog_agendaDeliveryRegisteredReadArcAnswerEngineError nativeStorage
private abbrev sink := engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError nativeStorage
private abbrev cloneAnswer := rwlog_engine.alloc.sync.Arc.Insts.CoreCloneClone Answer
  rwlog_engine.alloc.alloc.Global.Insts.CoreAllocAllocatorClone

private theorem vec_index {A : Type} (items : Vec A) (index : Usize) (row : A)
    (read : items.val[index.val]? = some row) :
    Vec.index (core.slice.index.SliceIndexUsizeSlice A) items index = .ok row := by
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp read
  change items.index_usize index = _
  simp [Vec.index_usize, bound, atIndex]

private theorem vec_index_mut {A : Type} (items : Vec A) (index : Usize) (row : A)
    (read : items.val[index.val]? = some row) :
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice A) items index = .ok (row, items.set index) := by
  have sliceIndex : Slice.index_mut_usize items.slice index = .ok (row, items.slice.set index) := by
    unfold Slice.index_mut_usize
    change Std.bind (Vec.index (core.slice.index.SliceIndexUsizeSlice A) items index) _ = _
    rw [vec_index items index row read, Std.bind_ok]
  unfold Vec.index_mut
  change Std.bind (Slice.index_mut_usize items.slice index) _ = _
  rw [sliceIndex, Std.bind_ok]
  rfl

private theorem slice_index {A : Type} (items : Slice A) (index : Usize) (row : A)
    (read : items.val[index.val]? = some row) : Slice.index_usize items index = .ok row := by
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp read
  simp [Slice.index_usize, bound, atIndex]

/-- A live native reader points to an actual retained row and owns a delivery. -/
structure Live (state : NativeEngine) (source reader : Usize) where
  table : engine.Table
  prior : Reader
  answer : Answer
  tableAt : state.tables.val[source.val]? = some table
  readerAt : table.readers.val[reader.val]? = some prior
  rowAt : table.rows.val[prior.next.val]? = some answer
  queued : prior.queued = true
  owed : 0 < state.outstanding.deliveries.val

/-- The native cursor returns the old row offset and records the exact successor. -/
structure Pick (prior rows debt : Usize) (record : delivery.Consumed) : Prop where
  row : record.position.row = prior
  next : record.position.next.val = prior.val + 1
  more : record.position.more = true ↔ record.position.next.val < rows.val
  owes : record.debt.val + 1 = debt.val

private theorem next_cursor (cursor length : Usize) (beforeEnd : cursor.val < length.val) :
    rwlog_engine.rwlog_agenda.consume_cursor cursor length ⦃ out =>
      ∃ position, out = some position ∧ position.row = cursor ∧ position.next.val = cursor.val + 1 ∧
        (position.more = true ↔ position.next.val < length.val) ⦄ := by
  unfold rwlog_engine.rwlog_agenda.consume_cursor
  have inRange : ¬cursor ≥ length := by scalar_tac
  rw [ite_eq_right inRange]
  step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨after, advanced⟩
  exact ⟨_, rfl, rfl, by scalar_tac, by simp⟩

private theorem delivery_debt (debt : Usize) (positive : 0 < debt.val) :
    ∃ remaining, debt.checked_sub 1#usize = some remaining ∧ remaining.val + 1 = debt.val := by
  have exactSub := Usize.checked_sub_bv_spec debt 1#usize
  cases checked : debt.checked_sub 1#usize with
  | none => rw [checked] at exactSub; scalar_tac
  | some remaining =>
    rw [checked] at exactSub
    exact ⟨remaining, rfl, by scalar_tac⟩

private theorem consume_reader_live (readers : Vec Reader) (rows index debt : Usize) (prior : Reader)
    (stored : readers.val[index.val]? = some prior) (queued : prior.queued = true)
    (unread : prior.next.val < rows.val) (owed : 0 < debt.val) :
    delivery.consume_reader readers rows index debt ⦃ out =>
      ∃ consumed, out.1 = .Ok consumed ∧ Pick prior.next rows debt consumed ∧
        out.2 = readers.set index { prior with next := consumed.position.next, queued := consumed.position.more } ⦄ := by
  unfold delivery.consume_reader
  have present := (List.getElem?_eq_some_iff.mp stored).1
  have inside : ¬index ≥ readers.len := by scalar_tac
  rw [ite_eq_right inside, vec_index_mut readers index prior stored, Std.bind_ok]
  change WP.spec (if prior.queued then _ else _) _
  rw [ite_eq_left queued]
  refine WP.spec_bind (next_cursor prior.next rows unread) fun outcome ⟨position, same, row, advanced, more⟩ => ?_
  subst outcome
  obtain ⟨remaining, decreases, exactDebt⟩ := delivery_debt debt owed
  simp [lift, decreases]
  exact ⟨row, advanced, more, exactDebt⟩

private theorem consume_payload_live (table : engine.Table) (reader debt : Usize) (prior : Reader) (answer : Answer)
    (stored : table.readers.val[reader.val]? = some prior) (queued : prior.queued = true)
    (unread : table.rows.val[prior.next.val]? = some answer) (owed : 0 < debt.val) :
    delivery.consume_payload delivery.Consumer.Insts.CoreMarkerCopy cloneAnswer table.readers table.rows.deref reader debt ⦃
      out => ∃ payload : Payload, out.1 = .Ok payload ∧ payload.route = prior.route ∧ payload.row = answer ∧
        Pick prior.next table.rows.deref.len debt payload.consumed ∧
        out.2 = table.readers.set reader { prior with next := payload.consumed.position.next, queued := payload.consumed.position.more } ⦄ := by
  unfold delivery.consume_payload
  have inRange := (List.getElem?_eq_some_iff.mp unread).1
  have inside : prior.next.val < table.rows.deref.len.val := by simpa [Vec.deref, Slice.len] using inRange
  refine WP.spec_bind (consume_reader_live table.readers table.rows.deref.len reader debt prior stored queued inside owed)
    fun ⟨status, readers⟩ ⟨consumed, same, picked, written⟩ => ?_
  change status = .Ok consumed at same
  subst status
  change readers = _ at written
  subst readers
  let updated := { prior with next := consumed.position.next, queued := consumed.position.more }
  have indexed : (table.readers.set reader updated).val[reader.val]? = some updated := by
    rw [Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp stored).1]
  have sliceStored : table.rows.deref.val[consumed.position.row.val]? = some answer := by
    simpa [picked.row, Vec.deref] using unread
  have readBack : (table.readers.set reader updated).index_usize reader = .ok updated :=
    vec_index _ _ _ indexed
  simp [core.result.Result.Insts.CoreOpsTry.branch, slice_index _ _ _ sliceStored,
    rwlog_engine.alloc.sync.Arc.Insts.CoreCloneClone.clone]
  change WP.spec (Std.bind ((table.readers.set reader updated).index_usize reader) _) _
  rw [readBack, Std.bind_ok, WP.spec_ok]
  exact ⟨_, rfl, rfl, rfl, picked, rfl⟩

private theorem set_opt_some {A : Type} (items : List A) (index : Nat) (value : A) :
    items.set_opt index (some value) = items.set index value := by
  induction items generalizing index with
  | nil => rfl
  | cons first rest ih =>
    cases index with
    | zero => rfl
    | succ index => simpa [List.set_opt, List.set] using congrArg (first :: ·) (ih index)

private theorem set_table (tables : Vec engine.Table) (source : Usize) (table : engine.Table) :
    (⟨tables.slice.set_opt source (some table)⟩ : Vec engine.Table) = tables.set source table := by
  apply Vec.ext
  change (tables.slice.set_opt source (some table)).val = (tables.set source table).val
  rw [Slice.set_opt_val_eq, Vec.set_val_eq, set_opt_some]
  rfl

/-- The payload's native writeback changes exactly the installed reader cell. -/
def Live.afterRead {state : NativeEngine} {source reader : Usize} (live : Live state source reader)
    (payload : Payload) : NativeEngine :=
  {state with tables := state.tables.set source {live.table with
    readers := live.table.readers.set reader {live.prior with
      next := payload.consumed.position.next, queued := payload.consumed.position.more}}}

/-- Delivery debt is debited before any relay action observes the Engine. -/
def Live.beforeRelay {state : NativeEngine} {source reader : Usize} (live : Live state source reader)
    (payload : Payload) : NativeEngine :=
  {live.afterRead payload with outstanding := {state.outstanding with deliveries := payload.consumed.debt}}

structure ReadAt {state : NativeEngine} {source reader : Usize} (live : Live state source reader)
    (payload : Payload) : Prop where
  row : payload.row = live.answer
  route : payload.route = live.prior.route
  pick : Pick live.prior.next live.table.rows.deref.len state.outstanding.deliveries payload.consumed

/-- The registered Rust operation reads the row at the old cursor and the
    installed route. The only table write advances that reader by one. -/
theorem take_payload_exact {state : NativeEngine} {source reader : Usize} (live : Live state source reader) :
    registered.take_payload state source reader ⦃ out =>
      ∃ payload, out = (.Ok payload, live.afterRead payload) ∧ ReadAt live payload ⦄ := by
  change WP.spec (engine.Engine.Insts.Rwlog_agendaDeliveryRegisteredReadArcAnswerEngineError.take_payload
    nativeStorage state source reader) _
  unfold engine.Engine.Insts.Rwlog_agendaDeliveryRegisteredReadArcAnswerEngineError.take_payload
  have table : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice engine.Table)
      state.tables.slice source = .ok (some live.table, state.tables.slice.set_opt source) := by
    change Result.ok (state.tables.val[source.val]?, state.tables.slice.set_opt source) = _
    rw [live.tableAt]
  simp only [Vec.deref_mut, lift, Std.bind_ok]
  change WP.spec (Std.bind (core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice engine.Table)
    state.tables.slice source) _) _
  rw [table, Std.bind_ok]
  change WP.spec (Std.bind (delivery.consume_payload delivery.Consumer.Insts.CoreMarkerCopy cloneAnswer
    live.table.readers live.table.rows.deref reader state.outstanding.deliveries) _) _
  refine WP.spec_bind (consume_payload_live live.table reader state.outstanding.deliveries live.prior live.answer
    live.readerAt live.queued live.rowAt live.owed) fun ⟨status, after⟩ ⟨payload, found, route, row, pick, updated⟩ => ?_
  change status = _ at found
  subst status
  change after = _ at updated
  subst after
  simp [core.result.Result.Insts.CoreOpsTry.branch]
  refine ⟨?_, ⟨row, route, pick⟩⟩
  unfold Live.afterRead
  rw [set_table]

/-- The native writeback records the advanced reader at the same address and
    keeps its installed route, its source demand and all rows. -/
theorem after_read_selected {state : NativeEngine} {source reader : Usize} (live : Live state source reader)
    (payload : Payload) :
    ∃ afterTable, (live.afterRead payload).tables.val[source.val]? = some afterTable ∧
      afterTable.demand = live.table.demand ∧ afterTable.rows = live.table.rows ∧
      afterTable.readers.val[reader.val]? = some {live.prior with
        next := payload.consumed.position.next, queued := payload.consumed.position.more} := by
  refine ⟨{live.table with readers := live.table.readers.set reader {live.prior with
    next := payload.consumed.position.next, queued := payload.consumed.position.more}}, ?_, rfl, rfl, ?_⟩
  · simp [Live.afterRead, Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp live.tableAt).1]
  · simp [Vec.set_val_eq, List.getElem?_set_self (List.getElem?_eq_some_iff.mp live.readerAt).1]

private theorem consume_active_read {state after : NativeEngine} {source reader : Usize}
    (live : Live state source reader) {position : CursorStep} {arrival : Option delivery.Arrival}
    (returned : delivery.consume_active registered sink state source reader = .ok (.Ok (position, arrival), after)) :
    ∃ payload, ReadAt live payload ∧ payload.consumed.position = position ∧
      delivery.relay sink (live.beforeRelay payload) source reader payload = .ok (.Ok arrival, after) := by
  unfold delivery.consume_active at returned
  obtain ⟨⟨status, intermediate⟩, took, remaining⟩ := returnedBind returned
  have read := take_payload_exact live
  rw [took, WP.spec_ok] at read
  obtain ⟨payload, selected, exactRead⟩ := read
  cases selected
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    engine.Engine.Insts.Rwlog_agendaDeliveryRegisteredReadArcAnswerEngineError.record_deliveries] at remaining
  change Std.bind (delivery.relay sink (live.beforeRelay payload) source reader payload) _ = _ at remaining
  obtain ⟨⟨relayed, advanced⟩, called, output⟩ := returnedBind remaining
  cases relayed with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at output
  | Ok result =>
    simp at output
    obtain ⟨rfl, rfl, rfl⟩ := output
    exact ⟨payload, exactRead, rfl, called⟩

/-- A successful native consume exposes the payload handed to the real relay,
    its physical input address and the cursor reported by the Engine. -/
structure ConsumedAt {state : NativeEngine} {source reader : Usize} (live : Live state source reader)
    (effect : engine.StepEffect) (after : NativeEngine) where
  payload : Payload
  read : ReadAt live payload
  arrival : Option delivery.Arrival
  relayed : delivery.relay sink (live.beforeRelay payload) source reader payload = .ok (.Ok arrival, after)
  report : effect = .Consumed ⟨source, payload.consumed.position.row⟩ reader payload.consumed.position.next
    (arrival.map delivery.Arrival.opposite_limit) ((arrival.map delivery.Arrival.scheduled_pairs).getD 0#usize)

theorem engine_consume_at {state after : NativeEngine} {source reader : Usize} (live : Live state source reader)
    {effect : engine.StepEffect}
    (returned : engine.Engine.consume nativeStorage state source reader = .ok (.Ok effect, after)) :
    Nonempty (ConsumedAt live effect after) := by
  unfold engine.Engine.consume at returned
  obtain ⟨⟨status, advanced⟩, called, report⟩ := returnedBind returned
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at report
  | Ok row =>
    obtain ⟨position, arrival⟩ := row
    obtain ⟨payload, read, rfl, relayed⟩ := consume_active_read live called
    cases arrival <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      rwlog_engine.core.option.Option.as_ref, core.option.Option.map,
      rwlog_engine.core.option.Option.map_or,
      engine.Engine.consume.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ArrivalUsize.call_once,
      engine.Engine.consume.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrivalUsize.call_once] at report <;>
      obtain ⟨rfl, rfl⟩ := report <;> exact ⟨⟨payload, read, _, relayed, rfl⟩⟩

/-- The relay's exact submission state is also the state from which it
    resumes an unread reader or rechecks the reached destination. -/
theorem ConsumedAt.dispatched {state after : NativeEngine} {source reader : Usize} {live : Live state source reader}
    {effect : engine.StepEffect} (consumed : ConsumedAt live effect after) :
    ∃ target submitted,
      delivery.Consumer.target live.prior.route = .ok target ∧
      delivery.submit sink (live.beforeRelay consumed.payload) target source live.prior.next live.prior.route live.answer =
        .ok (.Ok consumed.arrival, submitted) ∧
      (if consumed.payload.consumed.position.more then
        sink.resume_reader submitted source reader = .ok (.Ok (), after)
      else sink.check_target submitted target = .ok (.Ok (), after)) := by
  have relayed := consumed.relayed
  unfold delivery.relay at relayed
  obtain ⟨target, targeted, rest⟩ := returnedBind relayed
  obtain ⟨⟨status, intermediate⟩, submitted, finished⟩ := returnedBind rest
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at finished
  | Ok arrival =>
    have complete : arrival = consumed.arrival ∧
        (if consumed.payload.consumed.position.more then
          sink.resume_reader intermediate source reader = .ok (.Ok (), after)
        else sink.check_target intermediate target = .ok (.Ok (), after)) := by
      by_cases more : consumed.payload.consumed.position.more = true
      · simp [core.result.Result.Insts.CoreOpsTry.branch, more] at finished ⊢
        obtain ⟨⟨status, resumed⟩, run, tail⟩ := returnedBind finished
        cases status with
        | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at tail
        | Ok accepted =>
          simp at tail
          cases accepted
          exact ⟨tail.1, tail.2 ▸ run⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch, more] at finished ⊢
        obtain ⟨⟨status, checked⟩, run, tail⟩ := returnedBind finished
        cases status with
        | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at tail
        | Ok accepted =>
          simp at tail
          cases accepted
          exact ⟨tail.1, tail.2 ▸ run⟩
    exact ⟨target, intermediate, consumed.read.route ▸ targeted,
      by simpa only [consumed.read.pick.row, consumed.read.route, consumed.read.row, complete.1] using submitted,
      complete.2⟩

/-- The relay has called the real route dispatcher on exactly the retained
    row. A dispatched join receives the original source and row addresses. -/
theorem ConsumedAt.submitted {state after : NativeEngine} {source reader : Usize} {live : Live state source reader}
    {effect : engine.StepEffect} (consumed : ConsumedAt live effect after) :
    ∃ target submitted,
      delivery.Consumer.target live.prior.route = .ok target ∧
      delivery.submit sink (live.beforeRelay consumed.payload) target source live.prior.next live.prior.route live.answer =
        .ok (.Ok consumed.arrival, submitted) := by
  obtain ⟨target, submitted, found, called, _⟩ := consumed.dispatched
  exact ⟨target, submitted, found, called⟩

/-- A destination table that is still open and has no root-publication
    takeover can receive deliveries through the real native relay. -/
theorem destination_open (state : NativeEngine) (id : Usize) {table : engine.Table}
    (stored : state.tables.val[id.val]? = some table) (openBit : table.producer.closed = false)
    (ordinary : engine.Engine.completion_took_over nativeStorage state id = .ok false) :
    sink.closed state id = .ok (.Ok false) := by
  change engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.closed nativeStorage state id = _
  unfold engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.closed
  have selected : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice engine.Table)
      state.tables.deref id = .ok (some table) := by
    rw [RwLogVerified.Runtime.Term.slice_get_list, RwLogVerified.Runtime.Term.deref_list, stored]
  change Std.bind (core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice engine.Table) state.tables.deref id) _ = _
  rw [selected, Std.bind_ok]
  simp [openBit, ordinary, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch]

/-- Forwarding starts the native publication job with the exact retained row. -/
theorem ConsumedAt.forward {state after : NativeEngine} {source reader target : Usize}
    {live : Live state source reader} {effect : engine.StepEffect} (consumed : ConsumedAt live effect after)
    (route : live.prior.route = .Forward target)
    (openTarget : sink.closed (live.beforeRelay consumed.payload) target = .ok (.Ok false)) :
    ∃ submitted, engine.Engine.start_publication nativeStorage (live.beforeRelay consumed.payload)
      target live.answer = .ok (.Ok (), submitted) := by
  obtain ⟨destination, submitted, atTarget, ran⟩ := consumed.submitted
  simp [route, delivery.Consumer.target] at atTarget
  subst destination
  rw [route] at ran
  unfold delivery.submit at ran
  rw [openTarget] at ran
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
  change Std.bind (engine.Engine.start_publication nativeStorage (live.beforeRelay consumed.payload)
    target live.answer) _ = _ at ran
  obtain ⟨⟨status, submittedEngine⟩, called, packaged⟩ := returnedBind ran
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at packaged
  | Ok unitResult => cases unitResult; exact ⟨submittedEngine, called⟩

/-- Transport starts an actual kernel whose operand and two port columns are
    those selected by the installed route. -/
theorem ConsumedAt.transport {state after : NativeEngine} {source reader target left right : Usize}
    {live : Live state source reader} {effect : engine.StepEffect} (consumed : ConsumedAt live effect after)
    (route : live.prior.route = .Transport target left right)
    (openTarget : sink.closed (live.beforeRelay consumed.payload) target = .ok (.Ok false)) :
    ∃ job submitted, rwlog_native_answers.AnswerJob.start_transport live.answer left right = .ok job ∧
      engine.Engine.start_restricted_kernel nativeStorage (live.beforeRelay consumed.payload) target job =
        .ok (.Ok (), submitted) := by
  obtain ⟨destination, submitted, atTarget, ran⟩ := consumed.submitted
  simp [route, delivery.Consumer.target] at atTarget
  subst destination
  rw [route] at ran
  unfold delivery.submit at ran
  rw [openTarget] at ran
  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran
  change Std.bind (engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.transport nativeStorage
    (live.beforeRelay consumed.payload) target left right live.answer) _ = _ at ran
  obtain ⟨⟨status, submittedEngine⟩, called, packaged⟩ := returnedBind ran
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at packaged
  | Ok unitResult =>
    cases unitResult
    unfold engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.transport at called
    obtain ⟨job, start, admitted⟩ := returnedBind called
    exact ⟨job, submittedEngine, start, admitted⟩

/-- A delivery from either side of a conjunction is admitted with the source
    table, original row offset, side, and actual retained row. -/
theorem ConsumedAt.join {state after : NativeEngine} {source reader target : Usize}
    {live : Live state source reader} {effect : engine.StepEffect} (consumed : ConsumedAt live effect after)
    (left : Bool) (route : live.prior.route = if left then .JoinLeft target else .JoinRight target)
    (openTarget : sink.closed (live.beforeRelay consumed.payload) target = .ok (.Ok false)) :
    ∃ arrival submitted, consumed.arrival = some arrival ∧
      engine.Engine.arrive nativeStorage (live.beforeRelay consumed.payload) target ⟨source, live.prior.next⟩
        left live.answer = .ok (.Ok arrival, submitted) := by
  obtain ⟨destination, submitted, atTarget, ran⟩ := consumed.submitted
  have atRoute : delivery.Consumer.target live.prior.route = .ok target := by
    cases left <;> simp [route, delivery.Consumer.target]
  rw [atRoute] at atTarget
  cases Result.ok_injective atTarget
  rw [route] at ran
  unfold delivery.submit at ran
  rw [openTarget] at ran
  cases left <;>
    simp only [Bool.false_eq_true, ite_false, ite_true,
      core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at ran <;>
    change Std.bind (engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.join nativeStorage
      (live.beforeRelay consumed.payload) target source live.prior.next _ live.answer) _ = _ at ran <;>
    obtain ⟨⟨status, submittedEngine⟩, called, packaged⟩ := returnedBind ran <;>
    cases status with
    | Err error => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at packaged
    | Ok arrival =>
      simp at packaged
      obtain ⟨same, rfl⟩ := packaged
      simp [engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.join,
        alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref] at called
      exact ⟨arrival, submittedEngine, same.symm, called⟩

private theorem resume_enqueues (submitted after : NativeEngine) (source reader : Usize)
    (returned : sink.resume_reader submitted source reader = .ok (.Ok (), after)) :
    ∃ next, submitted.next_ticket.checked_add 1#u64 = some next ∧
      after = { submitted with
        pending := submitted.pending ++ [⟨submitted.next_ticket, .Consume source reader⟩]
        next_ticket := next } := by
  change engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.resume_reader nativeStorage
    submitted source reader = _ at returned
  unfold engine.Engine.Insts.Rwlog_agendaDeliveryRelaySinkArcAnswerEngineError.resume_reader
    engine.Engine.push producer.Work.owner producer.admit queue.schedule at returned
  simp only [lift, Std.bind_ok] at returned
  cases step : submitted.next_ticket.checked_add 1#u64 with
  | none =>
    simp [step, core.result.Result.map_err, engine.producer_error,
      P.Insts.CoreOpsFunctionFnOnceTupleProducerErrorEngineError.call_once] at returned
  | some next =>
    simp [step, rwlog_engine.alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo.append,
      rwlog_engine.alloc.collections.vec_deque.VecDeque.push_back] at returned
    exact ⟨next, rfl, returned.symm⟩

/-- If unread rows remain, the real native relay issues exactly one Consume
    ticket for this same reader behind the work already submitted. -/
theorem ConsumedAt.resumes {state after : NativeEngine} {source reader : Usize} {live : Live state source reader}
    {effect : engine.StepEffect} (consumed : ConsumedAt live effect after)
    (more : consumed.payload.consumed.position.more = true) :
    ∃ target submitted next,
      delivery.Consumer.target live.prior.route = .ok target ∧
      delivery.submit sink (live.beforeRelay consumed.payload) target source live.prior.next live.prior.route live.answer =
        .ok (.Ok consumed.arrival, submitted) ∧
      submitted.next_ticket.checked_add 1#u64 = some next ∧
      after = { submitted with
        pending := submitted.pending ++ [⟨submitted.next_ticket, .Consume source reader⟩]
        next_ticket := next } := by
  obtain ⟨target, submitted, destination, admitted, resume⟩ := consumed.dispatched
  simp only [more, ite_true] at resume
  obtain ⟨next, adds, final⟩ := resume_enqueues submitted after source reader resume
  exact ⟨target, submitted, next, destination, admitted, adds, final⟩

/-- A drained reader triggers the real completion check on the destination. -/
theorem ConsumedAt.checks_target {state after : NativeEngine} {source reader : Usize} {live : Live state source reader}
    {effect : engine.StepEffect} (consumed : ConsumedAt live effect after)
    (drained : consumed.payload.consumed.position.more = false) :
    ∃ target submitted,
      delivery.Consumer.target live.prior.route = .ok target ∧
      delivery.submit sink (live.beforeRelay consumed.payload) target source live.prior.next live.prior.route live.answer =
        .ok (.Ok consumed.arrival, submitted) ∧
      engine.Engine.try_close nativeStorage submitted target = .ok (.Ok (), after) := by
  obtain ⟨target, submitted, destination, admitted, checked⟩ := consumed.dispatched
  simp only [drained, Bool.false_eq_true, ite_false] at checked
  exact ⟨target, submitted, destination, admitted, checked⟩

end
end RwLogVerified.NativeDelivery
