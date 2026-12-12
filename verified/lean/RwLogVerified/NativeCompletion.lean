import RwlogEngine.Start
import RwlogEngine.Entry
import RwLogVerified.RuntimeCompletion

open Aeneas Aeneas.Std Result

noncomputable section

namespace rwlog_engine

open _root_.rwlog_engine.rwlog_agenda.completion (Input InputProgress ReaderFrontier)


private theorem vec_get {T : Type} (items : alloc.vec.Vec T) (slot : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T)
      (alloc.vec.Vec.deref items) slot = .ok items.val[slot.val]? := by
  change Result.ok (alloc.vec.Vec.deref items).val[slot.val]? = _
  simp [alloc.vec.Vec.deref]

private theorem vec_index {T : Type} {items : alloc.vec.Vec T} {slot : Usize} {value : T}
    (stored : items.val[slot.val]? = some value) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) items slot = .ok value := by
  simp [alloc.vec.Vec.index_usize, stored]

private theorem index_read {T : Type} {items : alloc.vec.Vec T} {slot : Usize} {value : T}
    (called : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) items slot = .ok value) :
    items.val[slot.val]? = some value := by
  rw [alloc.vec.Vec.index_slice_index] at called
  unfold alloc.vec.Vec.index_usize at called
  cases peek : items.val[slot.val]? <;> simp_all

private theorem index_mut_read {T : Type} {items : alloc.vec.Vec T} {slot : Usize} {value : T}
    {write : T → alloc.vec.Vec T}
    (called : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) items slot =
      .ok (value, write)) : items.val[slot.val]? = some value ∧ write = items.set slot := by
  rw [alloc.vec.Vec.index_mut_slice_index] at called
  unfold alloc.vec.Vec.index_mut_usize at called
  obtain ⟨read, got, finished⟩ := returnedBind called
  have stored := index_read ((alloc.vec.Vec.index_slice_index items slot).trans got)
  cases Result.ok_injective finished
  exact ⟨stored, rfl⟩

private theorem set_slot {T : Type} {items : alloc.vec.Vec T} {slot : Usize} {value : T}
    (stored : items.val[slot.val]? = some value) (updated : T) :
    (items.set slot updated).val[slot.val]? = some updated := by
  have bound := (List.getElem?_eq_some_iff.mp stored).1
  simp [alloc.vec.Vec.set_val_eq, bound]

private abbrev frontierReader := engine.Engine.Insts.Rwlog_agendaCompletionReaderFrontiersEngineError nativeStorage

/-- The native frontier comes from the precise registered source and reader slots. -/
theorem reader_frontier_returned {state : NativeEngine} {input : Input} {frontier : ReaderFrontier}
    (called : frontierReader.reader_frontier state input = .ok (.Ok frontier)) :
    ∃ source reader,
      state.tables.val[input.source.val]? = some source ∧
      source.readers.val[input.reader.val]? = some reader ∧
      frontier.closed = source.producer.closed ∧ frontier.row_work = source.producer.outstanding ∧
      frontier.cursor = reader.next ∧ frontier.rows.val = source.rows.val.length := by
  change engine.Engine.Insts.Rwlog_agendaCompletionReaderFrontiersEngineError.reader_frontier
    nativeStorage state input = .ok (.Ok frontier) at called
  unfold engine.Engine.Insts.Rwlog_agendaCompletionReaderFrontiersEngineError.reader_frontier at called
  dsimp only at called
  rw [vec_get] at called
  cases tableAt : state.tables.val[input.source.val]? with
  | none =>
    simp [tableAt, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at called
  | some source =>
    simp only [tableAt, Std.bind_ok, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch] at called
    rw [vec_get] at called
    cases readerAt : source.readers.val[input.reader.val]? with
    | none =>
      simp [readerAt, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at called
    | some reader =>
      simp only [readerAt, Std.bind_ok] at called
      cases Result.ok_injective called
      exact ⟨source, reader, rfl, readerAt, rfl, rfl, rfl, alloc.vec.Vec.len_val _⟩

/-- Read the canonical mathematical progress classification of the native result. -/
def progress : InputProgress → _root_.rwlog_agenda.completion.InputProgress
  | .Open => .Open
  | .Unread => .Unread
  | .Drained => .Drained
  | .Empty => .Empty

private theorem progress_returned {closed : Bool} {cursor rows : Usize} {verdict : InputProgress}
    (called : rwlog_agenda.completion.input_progress closed cursor rows = .ok verdict) :
    RwLogVerified.RuntimeCompletion.ProgressAt closed cursor.val rows.val (progress verdict) := by
  unfold rwlog_agenda.completion.input_progress at called
  cases closed with
  | false =>
    cases Result.ok_injective called
    rfl
  | true =>
    simp only [ite_true] at called
    split at called
    · rename_i none
      cases Result.ok_injective called
      exact ⟨rfl, by simp [none]⟩
    · rename_i nonzero
      have positive : 0 < rows.val := by scalar_tac
      split at called
      · rename_i full
        cases Result.ok_injective called
        exact ⟨rfl, positive, congrArg UScalar.val full⟩
      · rename_i pending
        cases Result.ok_injective called
        exact ⟨rfl, positive, fun same => pending (UScalar.eq_of_val_eq same)⟩

/-- Physical source, subscriber, retained rows, and cursor read by the readiness gate. -/
def InputRead (state : NativeEngine) (input : Option Input) (verdict : InputProgress) : Prop :=
  match input with
  | none => verdict = .Drained
  | some edge => ∃ source reader,
    state.tables.val[edge.source.val]? = some source ∧
    source.readers.val[edge.reader.val]? = some reader ∧
    RwLogVerified.RuntimeCompletion.ProgressAt source.producer.closed reader.next.val
      source.rows.val.length (progress verdict)

private theorem registered_input_returned {state : NativeEngine} {input : Option Input}
    {verdict : InputProgress}
    (called : rwlog_agenda.completion.registered_input frontierReader state input = .ok (.Ok verdict)) :
    InputRead state input verdict := by
  unfold rwlog_agenda.completion.registered_input at called
  cases input with
  | none =>
    cases Result.ok_injective called
    rfl
  | some edge =>
    obtain ⟨checked, read, rest⟩ := returnedBind called
    cases checked with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at rest
    | Ok frontier =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at rest
      obtain ⟨status, observed, packed⟩ := returnedBind rest
      cases Result.ok_injective packed
      obtain ⟨source, reader, sourceAt, readerAt, closed, _, cursor, length⟩ :=
        reader_frontier_returned read
      have exact := progress_returned observed
      exact ⟨source, reader, sourceAt, readerAt, by simpa only [closed, cursor, length] using exact⟩

private theorem registered_progress_returned {state : NativeEngine} {join combined : Bool}
    {left right : Option Input} {leftProgress rightProgress : InputProgress}
    (called : rwlog_agenda.completion.registered_progress frontierReader state join left right =
      .ok (.Ok (combined, leftProgress, rightProgress))) :
    combined = join ∧ InputRead state left leftProgress ∧ InputRead state right rightProgress := by
  unfold rwlog_agenda.completion.registered_progress at called
  obtain ⟨first, readLeft, rest⟩ := returnedBind called
  cases first with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
  | Ok observedLeft =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at rest
    obtain ⟨second, readRight, packed⟩ := returnedBind rest
    cases second with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at packed
    | Ok observedRight =>
      simp only [Std.bind_ok] at packed
      cases Result.ok_injective packed
      exact ⟨rfl, registered_input_returned readLeft, registered_input_returned readRight⟩

/-- The two verdicts identify the table's actual selected input references. -/
structure InputsAt (state : NativeEngine) (table : engine.Table) (joined : Bool)
    (left right : InputProgress) : Prop where
  joinFlag : joined = (match table.inputs with | .Join _ => true | _ => false)
  reads : ∃ (inputs : Array (Option Input) 2#usize) (leftRef rightRef : Option Input),
      engine.Inputs.readers table.inputs = .ok inputs ∧
      inputs.val[0]? = some leftRef ∧ inputs.val[1]? = some rightRef ∧
      InputRead state leftRef left ∧ InputRead state rightRef right

private theorem array_read {T : Type} {n : Usize} {items : Array T n} {slot : Usize} {value : T}
    (called : Array.index_usize items slot = .ok value) :
    items.val[slot.val]? = some value := by
  unfold Array.index_usize at called
  cases peek : items.val[slot.val]? <;> simp_all

theorem inputs_returned {state : NativeEngine} {slot : Usize} {table : engine.Table}
    {joined : Bool} {left right : InputProgress}
    (stored : state.tables.val[slot.val]? = some table)
    (called : engine.Engine.inputs nativeStorage state slot = .ok (.Ok (joined, left, right))) :
    InputsAt state table joined left right := by
  unfold engine.Engine.inputs at called
  rw [vec_index stored, Std.bind_ok] at called
  obtain ⟨inputs, actual, rest⟩ := returnedBind called
  obtain ⟨leftRef, readLeft, rest⟩ := returnedBind rest
  obtain ⟨rightRef, readRight, rest⟩ := returnedBind rest
  obtain ⟨join, readJoin, final⟩ := returnedBind rest
  have joins : join = (match table.inputs with | .Join _ => true | _ => false) := by
    cases which : table.inputs <;> simpa [which, eq_comm] using readJoin
  obtain ⟨same, leftAt, rightAt⟩ := registered_progress_returned final
  exact ⟨same.trans joins, ⟨inputs, leftRef, rightRef, actual, array_read readLeft, array_read readRight,
    leftAt, rightAt⟩⟩

/-- Exactness of a settled source and the actual delivered prefix are the
    semantic premises needed for this input to justify a local seal. -/
theorem InputRead.exact {A : Type} {state : NativeEngine} {input : Option Input}
    {verdict : InputProgress} {expected delivered : Set A} (read : InputRead state input verdict)
    (denote : List rwlog_native_answers.Answer → Set A) (empty : denote [] = ∅)
    (absent : input = none → delivered = expected)
    (settled : ∀ edge source reader, input = some edge →
      state.tables.val[edge.source.val]? = some source →
      source.readers.val[edge.reader.val]? = some reader →
      delivered = denote (source.rows.val.take reader.next.val) ∧
        (source.producer.closed = true → denote source.rows.val = expected)) :
    RwLogVerified.RuntimeCompletion.InputAt expected delivered (progress verdict) := by
  cases input with
  | none =>
    change verdict = .Drained at read
    subst verdict
    exact ⟨fun _ => absent rfl, by simp [progress]⟩
  | some edge =>
    obtain ⟨source, reader, sourceAt, readerAt, frontier⟩ := read
    obtain ⟨seen, exactRows⟩ := settled edge source reader rfl sourceAt readerAt
    rw [seen]
    exact RwLogVerified.RuntimeCompletion.input_at_of_cursor denote expected source.rows.val
      source.producer.closed reader.next.val (progress verdict) frontier exactRows empty

private theorem ready_returned {pending : Usize} {join : Bool} {left right : InputProgress}
    (checked : rwlog_agenda.completion.can_close pending join left right = .ok true) :
    RwLogVerified.RuntimeCompletion.Ready pending.val join (progress left) (progress right) := by
  unfold rwlog_agenda.completion.can_close at checked
  by_cases idle : pending = 0#usize
  · subst pending
    cases join <;> cases left <;> cases right <;>
      simp_all [progress, RwLogVerified.RuntimeCompletion.Ready, RwLogVerified.RuntimeCompletion.Drained,
        rwlog_agenda.completion.drained]
  · rw [ite_eq_right idle] at checked
    simp at checked

private abbrev deliveryWriter :=
  rwlog_agenda.producer.Work.Insts.Rwlog_agendaDeliveryDeliveryWork
    rwlog_native_answers.AnswerJob (rwlog_agenda.publication.RowPublication (alloc.sync.Arc rwlog_native_answers.Answer))
    (rwlog_agenda.reduction.ReductionJob row_constraints.RowReduction) rwlog_term.view.JoinHead

private abbrev fifo :=
  nativeStorage.EngineQueueSelf_AgendaTicketedWorkAnswerJobRowPublicationArcAnswerReductionJobRowReductionJoinHeadInst.rwlog_agendaqueueFifoInst

/-- Successful physical sealing changes the seal bit and the close-notice
agenda. The installed demand, inputs, retained rows and reader slots stay put. -/
structure SealAt (before after : NativeEngine) (slot : Usize) (table : engine.Table) : Prop where
  occupied : before.tables.val[slot.val]? = some table
  idle : table.producer.outstanding = 0#usize
  write : ∃ pending cursor,
    rwlog_agenda.delivery.seal_active deliveryWriter fifo table.producer.closed
      table.producer.outstanding (alloc.vec.Vec.len table.readers) slot
      before.pending before.next_ticket = .ok (.Ok (), true, pending, cursor) ∧
    after = { before with
      tables := before.tables.set slot { table with producer := { table.producer with closed := true } }
      pending := pending, next_ticket := cursor }

private theorem seal_active_returned {prior : Bool} {debt readerCount slot : Usize}
    {queued pending : List StartupTicket} {first cursor : U64} {closed : Bool}
    (called : rwlog_agenda.delivery.seal_active deliveryWriter fifo prior debt readerCount slot
      queued first = .ok (.Ok (), closed, pending, cursor)) : debt = 0#usize ∧ closed = true := by
  unfold rwlog_agenda.delivery.seal_active at called
  by_cases idle : debt = 0#usize
  · have owe : (debt != 0#usize) = false := by simp [idle]
    simp only [owe, Bool.false_eq_true, ite_false] at called
    refine ⟨idle, ?_⟩
    cases prior with
    | true =>
      simp only [ite_true] at called
      cases Result.ok_injective called
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at called
      split at called
      · obtain ⟨_, _, rest⟩ := returnedBind called
        obtain ⟨⟨next, _⟩, _, rest⟩ := returnedBind rest
        cases next <;>
          simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at rest
        exact rest.1
      · cases Result.ok_injective called
        rfl
  · have owe : (debt != 0#usize) = true := by
      have nonzero : debt.val ≠ 0 := fun atZero => idle (UScalar.eq_of_val_eq atZero)
      simpa using nonzero
    simp [owe] at called

theorem seal_table_returned {before after : NativeEngine} {slot : Usize}
    (called : engine.Engine.seal_table nativeStorage before slot = .ok (.Ok (), after)) :
    ∃ table, SealAt before after slot table := by
  unfold engine.Engine.seal_table at called
  obtain ⟨⟨table, update⟩, borrowed, rest⟩ := returnedBind called
  obtain ⟨stored, writes⟩ := index_mut_read borrowed
  obtain ⟨⟨result, closed, pending, cursor⟩, sealed, packed⟩ := returnedBind rest
  cases result with
  | Err error =>
    cases error <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        engine.EngineError.Insts.CoreConvertFromDeliveryError.from] at packed
  | Ok accepted =>
    obtain ⟨idle, finalClosed⟩ := seal_active_returned sealed
    subst closed
    simp [core.result.Result.Insts.CoreOpsTry.branch] at packed
    exact ⟨table, stored, idle, pending, cursor, sealed, by simpa [writes, eq_comm] using packed⟩

/-- A missing slot has no seal bit. -/
def tableClosed (state : NativeEngine) (slot : Usize) : Option Bool :=
  state.tables.val[slot.val]?.map fun table => table.producer.closed

theorem SealAt.closed {before after : NativeEngine} {slot : Usize} {table : engine.Table}
    (sealed : SealAt before after slot table) : tableClosed after slot = some true := by
  obtain ⟨pending, cursor, _, rfl⟩ := sealed.write
  simp only [tableClosed, set_slot sealed.occupied, Option.map_some]

private theorem request_keeps_closed {before after : NativeEngine} {slot : Usize} {table : engine.Table}
    (stored : before.tables.val[slot.val]? = some table)
    (called : engine.Engine.request_component nativeStorage before slot = .ok (.Ok (), after)) :
    tableClosed after slot = some table.producer.closed := by
  unfold engine.Engine.request_component at called
  rw [vec_index stored, Std.bind_ok] at called
  obtain ⟨_, _, rest⟩ := returnedBind called
  obtain ⟨_, _, rest⟩ := returnedBind rest
  obtain ⟨_, _, rest⟩ := returnedBind rest
  by_cases booked : table.closure_requested = true
  case' pos =>
    simp only [ite_eq_left booked] at rest
  case' neg =>
    simp only [ite_eq_right booked] at rest
    obtain ⟨quiet, _, rest⟩ := returnedBind rest
    cases quiet <;>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at rest
  all_goals
    obtain ⟨⟨entry, write⟩, borrow, replay⟩ := returnedBind rest
    obtain ⟨storedEntry, writes⟩ := index_mut_read (items := before.tables) (slot := slot)
      (value := entry) (write := write) (by simpa only [alloc.vec.Vec.index_mut_slice_index] using borrow)
    have same := Option.some.inj (storedEntry.symm.trans stored)
    subst entry
    obtain ⟨⟨_, requested, _, _, _, _⟩, _, finished⟩ := returnedBind replay
    obtain ⟨reply, _, updated⟩ := returnedBind finished
    cases Result.ok_injective updated
    rw [writes]
    simp only [tableClosed, set_slot stored, Option.map_some]

private theorem read_seal {state : NativeEngine} {slot : Usize} {table : engine.Table}
    (stored : state.tables.val[slot.val]? = some table) :
    engine.Engine.sealed nativeStorage state slot = .ok (.Ok table.producer.closed) := by
  simp [engine.Engine.sealed, vec_get, stored, core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch]

private theorem no_local_probe {state : NativeEngine} {slot : Usize} {table : engine.Table}
    (stored : state.tables.val[slot.val]? = some table)
    (ordinary : ∀ input instruction, table.inputs ≠ .Probe input instruction) :
    engine.Engine.local_probe nativeStorage state slot = .ok (.Ok none) := by
  unfold engine.Engine.local_probe
  rw [vec_index stored, Std.bind_ok]
  cases kind : table.inputs with
  | Probe input instruction => exact (ordinary input instruction kind).elim
  | Independent | Forward _ | Join _ => rfl

private theorem root_equality (state : NativeEngine) (slot : Usize) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
      state.root (some slot) = .ok (decide (state.root = some slot)) := by
  cases state.root <;> simp [core.option.Option.Insts.CoreCmpPartialEqOption.eq]

/-- A new ordinary seal came from the actual installed input checks and
the actual physical seal. A join may settle through either closed empty side. -/
theorem try_close_ordinary {before after : NativeEngine} {slot : Usize} {table : engine.Table}
    (stored : before.tables.val[slot.val]? = some table) (openBit : table.producer.closed = false)
    (ordinary : ∀ input instruction, table.inputs ≠ .Probe input instruction)
    (noTakeover : before.root = some slot → before.completion = none)
    (called : engine.Engine.try_close nativeStorage before slot = .ok (.Ok (), after))
    (sealed : tableClosed after slot = some true) :
    ∃ joined left right,
      InputsAt before table joined left right ∧
      RwLogVerified.RuntimeCompletion.Ready table.producer.outstanding.val joined
        (progress left) (progress right) ∧ SealAt before after slot table := by
  have openRead : engine.Engine.sealed nativeStorage before slot = .ok (.Ok false) := by
    rw [read_seal stored, openBit]
  have probeRead := no_local_probe stored ordinary
  have leftOpen : tableClosed before slot = some false := by simp [tableClosed, stored, openBit]
  unfold engine.Engine.try_close at called
  by_cases root : before.root = some slot
  case' pos =>
    have observe : engine.Engine.observe_completion nativeStorage before slot = .ok (.Ok false, before) := by
      simp [engine.Engine.observe_completion, noTakeover root]
    have selected : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
        before.root (some slot) = .ok true := by rw [root_equality]; simp [root]
    simp [openRead, selected, observe, core.result.Result.Insts.CoreOpsTry.branch,
      alloc.vec.Vec.index_usize, stored, probeRead] at called
  case' neg =>
    have selected : core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqUsize
        before.root (some slot) = .ok false := by rw [root_equality]; simp [root]
    simp [openRead, selected, core.result.Result.Insts.CoreOpsTry.branch,
      alloc.vec.Vec.index_usize, stored, probeRead] at called
  all_goals
    by_cases idle : table.producer.outstanding.val = 0
    · simp only [idle, ite_true] at called
      obtain ⟨result, readInputs, rest⟩ := returnedBind called
      cases result with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at rest
      | Ok inputs =>
        obtain ⟨joined, left, right⟩ := inputs
        simp only [Std.bind_ok] at rest
        obtain ⟨ready, check, final⟩ := returnedBind rest
        cases ready with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at final
          obtain ⟨⟨requested, changed⟩, requestedAt, packed⟩ := returnedBind final
          cases requested with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at packed
          | Ok done =>
            simp at packed
            subst after
            have still := request_keeps_closed stored requestedAt
            rw [still, openBit] at sealed
            cases sealed
        | true =>
          simp only [ite_true] at final
          obtain ⟨⟨result, sealedState⟩, wrote, packed⟩ := returnedBind final
          cases result with
          | Err error =>
            simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from] at packed
          | Ok done =>
            simp at packed
            subst after
            obtain ⟨sealedTable, effect⟩ := seal_table_returned wrote
            have same := Option.some.inj (effect.occupied.symm.trans stored)
            subst sealedTable
            exact ⟨joined, left, right, inputs_returned stored readInputs, ready_returned check, effect⟩
    · simp [idle] at called
      subst after
      rw [leftOpen] at sealed
      cases sealed

end rwlog_engine
