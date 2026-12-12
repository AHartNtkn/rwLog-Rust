import RwlogEngine.Start
import RwLogVerified.NativeObservation
import RwLogVerified.RuntimePublication

open Aeneas Aeneas.Std Result alloc.vec

noncomputable section

namespace RwLogVerified.NativePublication

open rwlog_engine rwlog_engine.rwlog_agenda

def phaseFields : publication.PublishPhase → _root_.rwlog_agenda.publication.PublishPhase
  | .Width => .Width
  | .Column index => .Column index
  | .Constraint index => .Constraint index
  | .Finish => .Finish

def cellFields : publication.KeyCell → _root_.rwlog_agenda.publication.KeyCell
  | .Width width => .Width width
  | .Column slot term => .Column slot term
  | .Constraint term => .Constraint term

def stepFields : publication.KeyStep → _root_.rwlog_agenda.publication.KeyStep
  | .Cell cell next => .Cell (cellFields cell) (phaseFields next)
  | .Skip next => .Skip (phaseFields next)
  | .Finish => .Finish

private theorem next_cell_corresponds (width : Usize) (columns : Slice (Usize × Usize))
    (constraints : Slice Usize) (phase : publication.PublishPhase) :
    Std.bind (publication.next_cell width columns constraints phase) (fun step => .ok (stepFields step)) =
      _root_.rwlog_agenda.publication.next_cell width columns constraints (phaseFields phase) := by
  cases phase with
  | Width | Finish =>
    simp [publication.next_cell, _root_.rwlog_agenda.publication.next_cell, phaseFields, stepFields, cellFields]
  | Column index =>
    by_cases inside : index < Slice.len columns
    · simp only [publication.next_cell, _root_.rwlog_agenda.publication.next_cell, phaseFields, inside,
        ite_true, Std.bind_assoc]
      congr 1
      funext pair
      cases pair
      simp [stepFields, phaseFields, cellFields]
    · simp [publication.next_cell, _root_.rwlog_agenda.publication.next_cell, phaseFields, stepFields, inside]
  | Constraint index =>
    by_cases inside : index < Slice.len constraints <;>
      simp [publication.next_cell, _root_.rwlog_agenda.publication.next_cell, phaseFields, stepFields, cellFields, inside]

/-- Each actual cursor step consumes one cell or separator from the structural
key of the immutable row submitted to the native publication trie. -/
theorem next_cell_exact (width : Usize) (columns : Slice (Usize × Usize))
    (constraints : Slice Usize) (phase : publication.PublishPhase) :
    publication.next_cell width columns constraints phase ⦃ step =>
      RuntimePublicationKey.Receipt ⟨width, columns.val, constraints.val⟩ (phaseFields phase) (stepFields step) ⦄ := by
  have exactStep := RuntimePublicationKey.next_cell_spec width columns constraints (phaseFields phase)
  rw [← next_cell_corresponds width columns constraints phase] at exactStep
  cases ran : publication.next_cell width columns constraints phase using Result.cases with
  | ret value =>
    rw [ran, Std.bind_ok, WP.spec_ok] at exactStep
    exact (WP.spec_ok _).mpr exactStep
  | vis effect resume => rw [ran, Std.bind_vis, WP.spec_vis] at exactStep; contradiction
  | div => rw [ran, Std.bind_div, WP.spec_div] at exactStep; contradiction

/-- Equality of completed structural keys implies equality of row denotation
in the query's physical arena. -/
theorem key_denotation (M : RwLog.Interp) (names : Nat → RwLog.Sym) (query : Query)
    {first second : rwlog_native_answers.Answer}
    (equal : RuntimePublication.nativeRowKey (NativeObservation.rowFields first) =
      RuntimePublication.nativeRowKey (NativeObservation.rowFields second))
    (σ : RwLogAnswers.Assignment) :
    NativeObservation.answerDenotation M names query first σ ↔
      NativeObservation.answerDenotation M names query second σ :=
  RuntimePublication.native_key_denotation M
    (fun width => RuntimeRowArena.decode (NativeObservation.termSlice query.engine.plan.arena) names width.val)
    equal σ

/-- The concrete publication keeps the retained rows or appends the offered row.
A successful append identifies the first new offset. -/
def RowsAt {Row Error : Type} (before : Vec Row) (row : Row)
    (outcome : core.result.Result delivery.Publication Error) (after : Vec Row) : Prop :=
  match outcome with
  | .Ok (.Appended index _) => after.val = before.val ++ [row] ∧ index.val = before.val.length
  | .Ok .Duplicate => after.val = before.val
  | .Err _ => after.val = before.val

private def committed_event (outcome : core.result.Result delivery.Committed delivery.DeliveryError) :
    core.result.Result delivery.Publication delivery.DeliveryError :=
  match outcome with
  | .Err error => .Err error
  | .Ok record => .Ok record.publication

private theorem commit_rows {Row : Type} (rows : Vec Row) (leaf : Option Usize)
    (readers : Usize) (row : Row) (debt : Outstanding) :
    delivery.commit_publication rows leaf readers row debt ⦃ out =>
      RowsAt rows row (committed_event out.1) out.2.1 ∧
        ∀ index limit, committed_event out.1 = .Ok (.Appended index limit) →
          leaf = none ∧ limit = readers ∧ 0 < debt.publications.val ⦄ := by
  unfold delivery.commit_publication
  simp only [lift, Std.bind_ok]
  cases removed : debt.publications.checked_sub 1#usize with
  | none =>
    exact (WP.spec_ok _).mpr ⟨rfl, by intros; contradiction⟩
  | some remaining =>
    have paid := Usize.checked_sub_bv_spec debt.publications 1#usize
    rw [removed] at paid
    have owed : 0 < debt.publications.val := by scalar_tac
    cases leaf with
    | some index =>
      refine (WP.spec_ok _).mpr ⟨rfl, ?_⟩
      intro index' limit event
      simp [committed_event] at event
    | none =>
      cases added : debt.deliveries.checked_add readers with
      | none => exact (WP.spec_ok _).mpr ⟨rfl, by intros; contradiction⟩
      | some deliveries =>
        by_cases full : Vec.len rows = core.num.Usize.MAX
        · simp only [ite_eq_left full]
          exact (WP.spec_ok _).mpr ⟨rfl, by intros; contradiction⟩
        · simp only [ite_eq_right full]
          have room : rows.val.length < Usize.max := by
            have bounded := rows.property
            have ne : (Vec.len rows).val ≠ Usize.max := by
              intro equal
              apply full
              exact UScalar.val_eq_imp _ _ equal
            change rows.val.length ≤ Usize.max at bounded
            change rows.val.length ≠ Usize.max at ne
            omega
          step with Vec.push_spec rows row room as ⟨updated, appended⟩
          refine ⟨⟨appended, rfl⟩, ?_⟩
          intro index limit event
          change core.result.Result.Ok (.Appended rows.len readers) =
            (.Ok (.Appended index limit) : core.result.Result delivery.Publication delivery.DeliveryError) at event
          have same := delivery.Publication.Appended.inj (core.result.Result.Ok.inj event)
          exact ⟨same.2.symm, owed⟩

private theorem leaf_rows {Row : Type} (leaves : Vec (Option Usize)) (path : Usize)
    (rows : Vec Row) (readers : Usize) (row : Row) (debt : Outstanding) :
    publication.commit_leaf leaves path rows readers row debt ⦃ out =>
      RowsAt rows row (committed_event out.1) out.2.2 ∧
        ∀ index limit, committed_event out.1 = .Ok (.Appended index limit) →
          leaves.val[path.val]? = some none ∧ limit = readers ∧ 0 < debt.publications.val ⦄ := by
  unfold publication.commit_leaf
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨rfl, by intros; contradiction⟩
  · rename_i inside
    have inBounds : path.val < leaves.val.length := by scalar_tac
    step with Vec.index_mut_usize_spec leaves path inBounds as ⟨before, put, read, _⟩
    step with commit_rows rows before readers row debt as ⟨outcome, afterRows, after, effect, appendConditions⟩
    refine ⟨effect, ?_⟩
    intro index limit added
    obtain ⟨empty, limitEq, owed⟩ := appendConditions index limit added
    exact ⟨List.getElem?_eq_some_iff.mpr ⟨inBounds, read.symm.trans empty⟩, limitEq, owed⟩

private theorem unblocked_ticket (leaves : Vec (Option Usize)) (path readers publications : Usize)
    (ticket : U64)
    (notBlocked : publication.blocks_publication leaves.deref path readers publications ticket = .ok false)
    (empty : leaves.val[path.val]? = some none) (hasReaders : readers > 0#usize)
    (owed : 0 < publications.val) :
    ticket ≠ core.num.U64.MAX := by
  intro atMax
  have positive : publications > 0#usize := by scalar_tac
  have inside : path < leaves.deref.len := by
    have bound := (List.getElem?_eq_some_iff.mp empty).1
    have length : leaves.deref.len.val = leaves.val.length := by
      simp [Vec.deref, Slice.len, Slice.from_val]
    scalar_tac
  have read : Slice.index_usize leaves.deref path = .ok none := by
    have selected : leaves.deref[path]? = some none := by
      rw [Slice.getElem?_Usize_eq]
      simpa [Vec.deref, Slice.from_val] using empty
    unfold Slice.index_usize
    rw [selected]
  unfold publication.blocks_publication at notBlocked
  simp [atMax, hasReaders, positive, inside, read, core.option.Option.is_none] at notBlocked

private theorem scheduled_ticket {Queue Work : Type} (fifo : queue.Fifo Queue (queue.Ticketed Work))
    (pending : Queue) (ticket : U64) (work : Work) (after : Queue)
    (ran : queue.schedule fifo pending ticket work = .ok (none, after)) :
    ticket = core.num.U64.MAX := by
  unfold queue.schedule at ran
  simp only [lift, Std.bind_ok] at ran
  cases checked : ticket.checked_add 1#u64 with
  | some next =>
    rw [checked] at ran
    obtain ⟨updated, _, packed⟩ := returnedBind ran
    cases Result.ok_injective packed
  | none =>
    have overflow := U64.checked_add_bv_spec ticket 1#u64
    rw [checked] at overflow
    have maxValue : core.num.U64.MAX.val = U64.max := by rw [U64.max_eq]; decide
    have bound := U64.max_eq ▸ U64.le_max ticket
    change U64.max < ticket.val + 1 at overflow
    apply UScalar.val_eq_imp ticket core.num.U64.MAX
    rw [maxValue]
    omega

theorem publish_leaf_rows {Row Work Queue : Type}
    (construct : delivery.DeliveryWork Work) (fifo : queue.Fifo Queue (queue.Ticketed Work))
    (closed : Bool) (leaves : Vec (Option Usize)) (path : Usize) (rows : Vec Row)
    (readers : Usize) (row : Row) (debt : Outstanding) (source : Usize)
    (pending : Queue) (ticket : U64)
    {out : core.result.Result delivery.Publication delivery.DeliveryError ×
      Vec (Option Usize) × Vec Row × Outstanding × Queue × U64}
    (returned : publication.publish_leaf construct fifo closed leaves path rows readers row debt
      source pending ticket = .ok out) :
    RowsAt rows row out.1 out.2.2.1 := by
  unfold publication.publish_leaf at returned
  cases closed
  case true =>
    simp only [↓reduceIte] at returned
    cases Result.ok_injective returned
    exact rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at returned
  obtain ⟨blocked, checked, left⟩ := returnedBind returned
  cases blocked
  case true =>
    simp only [↓reduceIte] at left
    cases Result.ok_injective left
    exact rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at left
  obtain ⟨⟨status, leaves', rows'⟩, ran, left⟩ := returnedBind left
  have effect := leaf_rows leaves path rows readers row debt
  rw [ran, WP.spec_ok] at effect
  cases status with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at left
    subst out
    exact effect.1
  | Ok record =>
    change Std.bind
      (core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok record : core.result.Result _ delivery.DeliveryError))
        _ = .ok out at left
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at left
    cases event : record.publication with
    | Duplicate =>
      simp only [event] at left
      cases Result.ok_injective left
      simpa [RowsAt, committed_event, event] using effect.1
    | Appended index limit =>
      have appended : rows'.val = rows.val ++ [row] ∧ index.val = rows.val.length := by
        simpa [RowsAt, committed_event, event] using effect.1
      simp only [event] at left
      by_cases wakeNeeded : limit > 0#usize
      · simp only [wakeNeeded, ite_eq_left] at left
        obtain ⟨wake, _, left⟩ := returnedBind left
        obtain ⟨⟨next, scheduled⟩, queueResult, left⟩ := returnedBind left
        cases next with
        | none =>
          obtain ⟨empty, same, owed⟩ := effect.2 index limit (by simp only [committed_event, event])
          have notMax := unblocked_ticket leaves path readers debt.publications ticket checked empty
            (same ▸ wakeNeeded) owed
          exact False.elim (notMax (scheduled_ticket fifo pending ticket wake scheduled queueResult))
        | some issued =>
          simp [core.option.Option.ok_or] at left
          subst out
          exact appended
      · simp only [wakeNeeded] at left
        cases Result.ok_injective left
        exact appended

private theorem publication_rows
    (index : publication.RowIndex)
    (construct : delivery.DeliveryWork StartupWork)
    (closed : Bool) (path : Usize) (rows : Vec rwlog_native_answers.Answer)
    (readers : Usize) (row : rwlog_native_answers.Answer) (debt : Outstanding) (source : Usize)
    (pending : List StartupTicket) (ticket : U64)
    {out : core.result.Result delivery.Publication delivery.DeliveryError × publication.RowIndex ×
      Vec rwlog_native_answers.Answer × Outstanding × List StartupTicket × U64}
    (returned : publication.RowIndex.publish construct
      nativeStorage.EngineQueueSelf_AgendaTicketedWorkAnswerJobRowPublicationArcAnswerReductionJobRowReductionJoinHeadInst.rwlog_agendaqueueFifoInst
      index closed path rows readers row debt source pending ticket = .ok out) :
    RowsAt rows row out.1 out.2.2.1 := by
  unfold publication.RowIndex.publish at returned
  obtain ⟨⟨status, leaves, after, debt', pending', ticket'⟩, ran, packed⟩ := returnedBind returned
  cases Result.ok_injective packed
  exact publish_leaf_rows _ _ _ _ _ _ _ _ _ _ _ _ ran

private theorem set_opt_some {A : Type} (values : List A) (index : Nat) (value : A) :
    values.set_opt index (some value) = values.set index value := by
  induction values generalizing index with
  | nil => rfl
  | cons first rest ih =>
    cases index with
    | zero => rfl
    | succ index =>
      simpa [List.set_opt, List.set] using congrArg (first :: ·) (ih index)

/-- Publication writes only its target table's row buffer and index within the
table vector. It preserves the compiled plan and root identity. -/
theorem engine_commit_publication_fields
    {state next : NativeEngine} {target path : Usize} {table : engine.Table}
    {row : rwlog_native_answers.Answer} {outcome : core.result.Result delivery.Publication engine.EngineError}
    (present : state.tables.val[target.val]? = some table)
    (returned : engine.Engine.commit_publication_leaf nativeStorage state target path row =
      .ok (outcome, next)) :
    next.plan = state.plan ∧ next.root = state.root ∧ next.completion = state.completion ∧
    ∃ rows index, next.tables.val = state.tables.val.set target.val
        { table with rows := rows, index := index } ∧ RowsAt table.rows row outcome rows := by
  unfold engine.Engine.commit_publication_leaf at returned
  have read : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice engine.Table)
      state.tables.slice target = .ok (some table, state.tables.slice.set_opt target) := by
    change Result.ok (state.tables.val[target.val]?, state.tables.slice.set_opt target) = _
    rw [present]
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨found, replace⟩, selected, afterSelect⟩ := returnedBind returned
  rw [read] at selected
  cases Result.ok_injective selected
  obtain ⟨⟨status, index, rows, debt, pending, ticket⟩, ran, rest⟩ := returnedBind afterSelect
  have effect := publication_rows _ _ _ _ _ _ _ _ _ _ _ ran
  obtain ⟨mapped, didMap, packed⟩ := returnedBind rest
  cases Result.ok_injective packed
  refine ⟨rfl, rfl, rfl, rows, index, ?_, ?_⟩
  · change (state.tables.slice.set_opt target (some { table with rows, index })).val = _
    exact (Slice.set_opt_val_eq _ _ _).trans (set_opt_some _ _ _)
  · cases status with
    | Ok event =>
      simp only [core.result.Result.map_err_ok] at didMap
      cases Result.ok_injective didMap
      cases event <;> simpa only [RowsAt] using effect
    | Err error =>
      simp only [core.result.Result.map_err] at didMap
      obtain ⟨_, _, packed⟩ := returnedBind didMap
      cases Result.ok_injective packed
      simpa only [RowsAt] using effect


theorem engine_commit_publication_rows
    {state next : NativeEngine} {target path : Usize} {table : engine.Table}
    {row : rwlog_native_answers.Answer} {outcome : core.result.Result delivery.Publication engine.EngineError}
    (present : state.tables.val[target.val]? = some table)
    (returned : engine.Engine.commit_publication_leaf nativeStorage state target path row =
      .ok (outcome, next)) :
    next.plan = state.plan ∧ next.root = state.root ∧
    ∃ rows index, next.tables.val = state.tables.val.set target.val
        { table with rows := rows, index := index } ∧ RowsAt table.rows row outcome rows := by
  obtain ⟨plan, root, _, rows⟩ := engine_commit_publication_fields present returned
  exact ⟨plan, root, rows⟩

private theorem RowsAt.prefix {Row Error : Type} {before after : Vec Row} {row : Row}
    {outcome : core.result.Result delivery.Publication Error}
    (effect : RowsAt before row outcome after) : before.val <+: after.val := by
  cases outcome with
  | Ok event =>
    cases event with
    | Duplicate =>
      change after.val = before.val at effect
      rw [effect]
    | Appended index limit =>
      change after.val = before.val ++ [row] ∧ _ at effect
      rw [effect.1]
      exact List.prefix_append _ _
  | Err error =>
    change after.val = before.val at effect
    rw [effect]

/-- A concrete publication keeps the observed root prefix. If another table
publishes, the root's entire physical buffer stays unchanged. -/
theorem root_rows_after_publication
    {query next : Query} {target path : Usize} {table : engine.Table}
    {row : rwlog_native_answers.Answer} {outcome : core.result.Result delivery.Publication engine.EngineError}
    (present : query.engine.tables.val[target.val]? = some table)
    (returned : engine.Engine.commit_publication_leaf nativeStorage query.engine target path row =
      .ok (outcome, next.engine)) :
    query.rootRows <+: next.rootRows ∧
    next.engine.plan = query.engine.plan ∧
    (query.engine.root ≠ some target → next.rootRows = query.rootRows) := by
  obtain ⟨plan, root, _, rows, index, tables, effect⟩ := engine_commit_publication_fields present returned
  refine ⟨?_, plan, ?_⟩
  · cases same : query.engine.root with
    | none => simp [Query.rootRows, root, same]
    | some slot =>
      by_cases selected : slot = target
      · subst slot
        have inBounds := (List.getElem?_eq_some_iff.mp present).1
        simpa [Query.rootRows, root, same, tables, present, List.getElem?_set_self inBounds]
          using effect.prefix
      · have different : target.val ≠ slot.val := by
          intro equal
          exact selected (UScalar.val_eq_imp _ _ equal.symm)
        simp [Query.rootRows, root, same, tables, List.getElem?_set_ne different]
  · intro other
    cases same : query.engine.root with
    | none => simp [Query.rootRows, root, same]
    | some slot =>
      have different : target.val ≠ slot.val := by
        intro equal
        exact other (same.trans (congrArg some (UScalar.val_eq_imp _ _ equal.symm)))
      simp [Query.rootRows, root, same, tables, List.getElem?_set_ne different]

/-- The successful root append contributes exactly the offered row's meaning
in the query's existing interpretation and arena. -/
theorem root_append_denotation {M : RwLog.Interp} {names : Nat → RwLog.Sym}
    {query next : Query} {target path : Usize} {table : engine.Table}
    {row : rwlog_native_answers.Answer} {index readers : Usize}
    (atRoot : query.engine.root = some target)
    (present : query.engine.tables.val[target.val]? = some table)
    (returned : engine.Engine.commit_publication_leaf nativeStorage query.engine target path row =
      .ok (.Ok (.Appended index readers), next.engine)) (σ : RwLogAnswers.Assignment) :
    NativeObservation.rootDenotation M names next σ ↔
      NativeObservation.rootDenotation M names query σ ∨
        NativeObservation.answerDenotation M names query row σ := by
  obtain ⟨plan, root, _, rows, rowIndex, tables, effect⟩ := engine_commit_publication_fields present returned
  have inside := (List.getElem?_eq_some_iff.mp present).1
  have appended : next.rootRows = query.rootRows ++ [row] := by
    simpa [Query.rootRows, root, atRoot, tables, present, List.getElem?_set_self inside]
      using effect.1
  have sameMeaning (answer : rwlog_native_answers.Answer) :
      NativeObservation.answerDenotation M names next answer =
        NativeObservation.answerDenotation M names query answer := by
    simp only [NativeObservation.answerDenotation, plan]
  simp only [NativeObservation.rootDenotation, appended, sameMeaning, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨retained, prior | added, meaning⟩
    · exact .inl ⟨retained, prior, meaning⟩
    · exact .inr (added ▸ meaning)
  · rintro (⟨retained, prior, meaning⟩ | offered)
    · exact ⟨retained, .inl prior, meaning⟩
    · exact ⟨row, .inr rfl, offered⟩

theorem index_root_readout {query next : Query} {target path : Usize}
    {phase : publication.PublishPhase} {row : rwlog_native_answers.Answer} {table : engine.Table}
    {outcome : core.result.Result (Option (Usize × publication.PublishPhase)) engine.EngineError}
    (root : query.engine.root = some target)
    (present : query.engine.tables.val[target.val]? = some table)
    (returned : engine.Engine.advance_publication_key nativeStorage query.engine target path phase row =
      .ok (outcome, next.engine)) :
    ∃ updated, next.engine.plan = query.engine.plan ∧ next.engine.root = some target ∧
      next.engine.completion = query.engine.completion ∧ next.engine.tables.val[target.val]? = some updated ∧ next.rootRows = query.rootRows := by
  rcases next with ⟨next⟩
  unfold engine.Engine.advance_publication_key at returned
  have read : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice engine.Table)
      query.engine.tables.slice target =
        .ok (some table, query.engine.tables.slice.set_opt target) := by
    change Result.ok (query.engine.tables.val[target.val]?, query.engine.tables.slice.set_opt target) = _
    rw [present]
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨found, replace⟩, selected, remaining⟩ := returnedBind returned
  rw [read] at selected
  cases Result.ok_injective selected
  obtain ⟨_, _, remaining⟩ := returnedBind remaining
  obtain ⟨⟨_, index⟩, _, remaining⟩ := returnedBind remaining
  obtain ⟨_, _, packed⟩ := returnedBind remaining
  cases Result.ok_injective packed
  have inside := (List.getElem?_eq_some_iff.mp present).1
  have stored : (query.engine.tables.slice.set_opt target (some { table with index })).val[target.val]? =
      some { table with index } := by
    rw [Slice.set_opt_val_eq, set_opt_some]
    exact List.getElem?_set_self (l := query.engine.tables.slice.val) inside
  have readTable : ({ slice := query.engine.tables.slice.set_opt target (some { table with index }) } :
      Vec engine.Table).val[target.val]? = some { table with index } := stored
  exact ⟨{ table with index }, rfl, root, rfl, stored, by simp [Query.rootRows, root, present, readTable]⟩

/-- The actual successful publication either schedules the same job at the
    returned key cursor or commits its completed leaf. -/
theorem publish_returned {before after : NativeEngine} {target : Usize}
    {task : publication.RowPublication rwlog_native_answers.Answer} {effect : engine.StepEffect}
    (returned : engine.Engine.publish nativeStorage before target task = .ok (.Ok effect, after)) :
    ∃ middle key,
      engine.Engine.advance_publication_key nativeStorage before target task.path task.phase task.row =
        .ok (.Ok key, middle) ∧
      match key with
      | some (path, phase) =>
        effect = .Indexed phase ∧ engine.Engine.push nativeStorage middle
          (.Publish target { task with path, phase }) = .ok (.Ok (), after)
      | none =>
        ∃ event, engine.Engine.commit_publication_leaf nativeStorage middle target task.path task.row =
          .ok (.Ok event, after) ∧
        effect = (match event with
          | .Duplicate => .Duplicate
          | .Appended index _ => .Published ⟨target, index⟩) := by
  unfold engine.Engine.publish at returned
  obtain ⟨⟨key, middle⟩, indexed, rest⟩ := returnedBind returned
  cases key with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at rest
  | Ok key =>
    change Std.bind (core.result.Result.Insts.CoreOpsTry.branch
      (.Ok key : core.result.Result _ engine.EngineError)) _ = _ at rest
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at rest
    cases key with
    | some cursor =>
      obtain ⟨path, phase⟩ := cursor
      obtain ⟨⟨pushed, state⟩, scheduled, packed⟩ := returnedBind rest
      cases pushed with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at packed
      | Ok accepted =>
        cases accepted
        simp at packed
        exact ⟨middle, some (path, phase), indexed, packed.1.symm, packed.2 ▸ scheduled⟩
    | none =>
      obtain ⟨⟨outcome, finished⟩, committed, packed⟩ := returnedBind rest
      cases outcome with
      | Err error =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from] at packed
      | Ok event =>
        cases event with
        | Duplicate =>
          simp at packed
          exact ⟨middle, none, indexed, .Duplicate, packed.2 ▸ committed, packed.1.symm⟩
        | Appended index readers =>
          simp at packed
          exact ⟨middle, none, indexed, .Appended index readers, packed.2 ▸ committed, packed.1.symm⟩

private theorem published_commit {before after : NativeEngine} {target index : Usize}
    {task : publication.RowPublication rwlog_native_answers.Answer}
    (returned : engine.Engine.publish nativeStorage before target task =
      .ok (.Ok (.Published ⟨target, index⟩), after)) :
    ∃ middle readers,
      engine.Engine.advance_publication_key nativeStorage before target task.path task.phase task.row =
        .ok (.Ok none, middle) ∧
      engine.Engine.commit_publication_leaf nativeStorage middle target task.path task.row =
        .ok (.Ok (.Appended index readers), after) := by
  obtain ⟨middle, key, indexed, finished⟩ := publish_returned returned
  cases key with
  | some cursor => cases finished.1
  | none =>
    obtain ⟨event, committed, effect⟩ := finished
    cases event with
    | Duplicate => cases effect
    | Appended actual readers =>
      have same : index = actual := congrArg (·.index) (engine.StepEffect.Published.inj effect)
      subst actual
      exact ⟨middle, readers, indexed, committed⟩

/-- The actual dispatch reports a published root row only after its trie key
has finished and the leaf commits it. The published relation is the exact
union of the prior relation and the offered row. -/
theorem dispatch_root_append_denotation {M : RwLog.Interp} {names : Nat → RwLog.Sym}
    {query next : Query} {target index : Usize} {table : engine.Table}
    {task : publication.RowPublication rwlog_native_answers.Answer}
    (root : query.engine.root = some target)
    (present : query.engine.tables.val[target.val]? = some table)
    (dispatched : engine.Engine.dispatch nativeStorage query.engine (.Publish target task) =
      .ok (.Ok (.Published ⟨target, index⟩), next.engine)) (σ : RwLogAnswers.Assignment) :
    NativeObservation.rootDenotation M names next σ ↔
      NativeObservation.rootDenotation M names query σ ∨
        NativeObservation.answerDenotation M names query task.row σ := by
  have ran : engine.Engine.publish nativeStorage query.engine target task =
      .ok (.Ok (.Published ⟨target, index⟩), next.engine) := dispatched
  obtain ⟨middle, readers, indexed, written⟩ := published_commit ran
  obtain ⟨_, plan, atRoot, _, stored, kept⟩ :=
    index_root_readout (next := ⟨middle⟩) root present indexed
  have checked := root_append_denotation (query := ⟨middle⟩) (next := next)
    (M := M) (names := names) atRoot stored written σ
  rw [checked]
  change middle.plan = query.engine.plan at plan
  simp only [NativeObservation.rootDenotation, NativeObservation.answerDenotation, kept, plan]


/-- A native publication dispatch that appends the root row keeps its compiled
    arena and completion controller and supplies the exact extended buffer. -/
theorem dispatch_root_append_frame {query next : Query} {target index : Usize} {table : engine.Table}
    {task : publication.RowPublication rwlog_native_answers.Answer}
    (root : query.engine.root = some target)
    (present : query.engine.tables.val[target.val]? = some table)
    (dispatched : engine.Engine.dispatch nativeStorage query.engine (.Publish target task) =
      .ok (.Ok (.Published ⟨target, index⟩), next.engine)) :
    next.engine.plan = query.engine.plan ∧ next.engine.root = some target ∧
      next.engine.completion = query.engine.completion ∧ next.rootRows = query.rootRows ++ [task.row] := by
  have ran : engine.Engine.publish nativeStorage query.engine target task =
      .ok (.Ok (.Published ⟨target, index⟩), next.engine) := dispatched
  obtain ⟨middle, readers, indexed, written⟩ := published_commit ran
  obtain ⟨paired, plan, atRoot, controller, stored, kept⟩ :=
    index_root_readout (next := ⟨middle⟩) root present indexed
  obtain ⟨planAfter, rootAfter, controllerAfter, rows, rowIndex, tables, effect⟩ :=
    engine_commit_publication_fields stored written
  change middle.root = some target at atRoot
  have inside := (List.getElem?_eq_some_iff.mp stored).1
  have appended : next.rootRows = (⟨middle⟩ : Query).rootRows ++ [task.row] := by
    simpa [Query.rootRows, rootAfter, atRoot, tables, stored, List.getElem?_set_self inside] using effect.1
  exact ⟨planAfter.trans plan, rootAfter.trans atRoot, controllerAfter.trans controller,
    appended.trans (congrArg (· ++ [task.row]) kept)⟩

private abbrev nativeFifo :=
  nativeStorage.EngineQueueSelf_AgendaTicketedWorkAnswerJobRowPublicationArcAnswerReductionJobRowReductionJoinHeadInst.rwlog_agendaqueueFifoInst

theorem schedule_appended {before after : List StartupTicket} {ticket next : U64} {work : StartupWork}
    (called : queue.schedule nativeFifo before ticket work = .ok (some next, after)) :
    after = before ++ [⟨ticket, work⟩] ∧ ticket.checked_add 1#u64 = some next := by
  unfold queue.schedule at called
  simp only [lift, Std.bind_ok] at called
  cases advance : ticket.checked_add 1#u64 with
  | none => simp [advance] at called
  | some issued =>
    simp [advance, alloc.collections.vec_deque.VecDequeTGlobal.Insts.Rwlog_agendaQueueFifo.append,
      alloc.collections.vec_deque.VecDeque.push_back] at called
    exact ⟨called.2.symm, congrArg some called.1⟩

private theorem owned_admit_appends {target : producer.Producer} {old new : List StartupTicket}
    {probe nextProbe : Option completion.ComponentProbe} {ticket next : U64} {work : StartupWork}
    {owner : Option producer.Producer}
    (called : producer.admit nativeFifo old probe ticket work (some target) =
      .ok (.Ok (), new, nextProbe, next, owner)) :
    ∃ owed, target.outstanding.checked_add 1#usize = some owed ∧
      owner = some { target with outstanding := owed } ∧ target.closed = false ∧
      new = old ++ [⟨ticket, work⟩] ∧ ticket.checked_add 1#u64 = some next := by
  unfold producer.admit at called
  cases closed : target.closed with
  | true => simp [closed] at called
  | false =>
    simp only [closed, Bool.false_eq_true, ite_false, lift, Std.bind_ok] at called
    cases added : target.outstanding.checked_add 1#usize with
    | none => simp [added] at called
    | some owed =>
      rw [added] at called
      obtain ⟨⟨outcome, queue⟩, scheduled, completed⟩ := returnedBind called
      cases outcome with
      | none => simp at completed
      | some issued =>
        obtain ⟨appended, advanced⟩ := schedule_appended scheduled
        cases probe with
        | none =>
          simp at completed
          exact ⟨owed, rfl, completed.2.2.2.symm, rfl, completed.1 ▸ appended,
            completed.2.2.1 ▸ advanced⟩
        | some active =>
          obtain ⟨_, _, packed⟩ := returnedBind completed
          cases Result.ok_injective packed
          exact ⟨owed, rfl, rfl, rfl, appended, advanced⟩

private theorem started_owned_appends {owner : producer.Producer} {old new : List StartupTicket}
    {probe nextProbe : Option completion.ComponentProbe} {ticket next : U64} {work : StartupWork}
    {charged : Option producer.Producer} {count nextCount : Usize}
    (called : producer.start_owned nativeFifo work (some owner) count old probe ticket =
      .ok (.Ok (), charged, nextCount, new, nextProbe, next)) :
    ∃ owed, owner.outstanding.checked_add 1#usize = some owed ∧
      charged = some { owner with outstanding := owed } ∧ owner.closed = false ∧
      count.checked_add 1#usize = some nextCount ∧ new = old ++ [⟨ticket, work⟩] ∧
      ticket.checked_add 1#u64 = some next := by
  unfold producer.start_owned at called
  simp only [lift, Std.bind_ok] at called
  cases countAdded : count.checked_add 1#usize with
  | none => simp [countAdded] at called
  | some expected =>
    rw [countAdded] at called
    obtain ⟨⟨status, pending, active, issued, selected⟩, admitted, finished⟩ := returnedBind called
    cases status with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from] at finished
    | Ok accepted =>
      cases accepted
      obtain ⟨owed, debt, physical, openBit, appendQueue, increment⟩ := owned_admit_appends admitted
      simp [physical, core.result.Result.Insts.CoreOpsTry.branch] at finished
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := finished
      exact ⟨owed, debt, rfl, openBit, rfl, appendQueue, increment⟩

/-- The native start enqueues precisely the first cursor of the same row,
    charging the selected producer and one live publication. -/
theorem start_publication_queued {state next : NativeEngine} {target : Usize} {table : engine.Table}
    {row : rwlog_native_answers.Answer} (present : state.tables.val[target.val]? = some table)
    (returned : engine.Engine.start_publication nativeStorage state target row = .ok (.Ok (), next)) :
    ∃ owed, table.producer.outstanding.checked_add 1#usize = some owed ∧ table.producer.closed = false ∧
      next.tables.val = state.tables.val.set target.val
        { table with producer := { table.producer with outstanding := owed } } ∧
      next.pending = state.pending ++ [⟨state.next_ticket, .Publish target
        ⟨state.next_ticket, row, 0#usize, .Width⟩⟩] ∧
      state.next_ticket.checked_add 1#u64 = some next.next_ticket ∧
      state.outstanding.publications.checked_add 1#usize = some next.outstanding.publications ∧
      next.plan = state.plan ∧ next.completion = state.completion ∧ next.root = state.root := by
  unfold engine.Engine.start_publication at returned
  have read : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice engine.Table)
      state.tables.slice target = .ok (some table, state.tables.slice.set_opt target) := by
    change Result.ok (state.tables.val[target.val]?, state.tables.slice.set_opt target) = _
    rw [present]
  simp only [Vec.deref_mut, lift, Std.bind_ok] at returned
  obtain ⟨⟨found, replace⟩, selected, afterSelect⟩ := returnedBind returned
  rw [read] at selected
  cases Result.ok_injective selected
  obtain ⟨⟨status, owner, counts, agenda, probe, ticket⟩, started, rest⟩ := returnedBind afterSelect
  obtain ⟨mapped, mapping, packed⟩ := returnedBind rest
  cases Result.ok_injective packed
  cases status with
  | Err error =>
    simp only [core.result.Result.map_err_err] at mapping
    obtain ⟨_, _, impossible⟩ := returnedBind mapping
    cases Result.ok_injective impossible
  | Ok result =>
    cases result
    unfold producer.start_publication at started
    obtain ⟨⟨result, charged, pubs, queued, active, nextTicket⟩, admitted, finished⟩ := returnedBind started
    cases Result.ok_injective finished
    obtain ⟨owed, debt, physical, openBit, pubDebt, enqueue, advance⟩ := started_owned_appends admitted
    rw [physical]
    refine ⟨owed, debt, openBit, ?_, enqueue, advance, pubDebt, rfl, rfl, rfl⟩
    change (state.tables.slice.set_opt target (some
      { table with producer := { table.producer with outstanding := owed } })).val = _
    exact (Slice.set_opt_val_eq _ _ _).trans (set_opt_some _ _ _)

/-- Successful owned work appends its real ticket and charges the physically
    selected producer. This includes the continuation of a copied prefix. -/
theorem owned_push_queued {state next : NativeEngine} {target : Usize} {work : StartupWork}
    (owns : producer.Work.owner work = .ok (some target))
    (returned : engine.Engine.push nativeStorage state work = .ok (.Ok (), next)) :
    ∃ table owed, state.tables.val[target.val]? = some table ∧ table.producer.closed = false ∧
      table.producer.outstanding.checked_add 1#usize = some owed ∧
      next.tables.val = state.tables.val.set target.val
        { table with producer := { table.producer with outstanding := owed } } ∧
      next.pending = state.pending ++ [⟨state.next_ticket, work⟩] ∧
      state.next_ticket.checked_add 1#u64 = some next.next_ticket ∧
      next.plan = state.plan ∧ next.completion = state.completion ∧ next.root = state.root := by
  unfold engine.Engine.push at returned
  simp only [owns, Std.bind_ok, Vec.deref_mut, lift] at returned
  obtain ⟨⟨found, replace⟩, selected, afterSelect⟩ := returnedBind returned
  change Result.ok (state.tables.val[target.val]?, state.tables.slice.set_opt target) = _ at selected
  cases Result.ok_injective selected
  cases present : state.tables.val[target.val]? with
  | none => simp [present] at afterSelect
  | some table =>
    simp only [present] at afterSelect
    obtain ⟨⟨status, agenda, probed, issued, updated⟩, admitted, rest⟩ := returnedBind afterSelect
    obtain ⟨mapped, mapping, packed⟩ := returnedBind rest
    cases Result.ok_injective packed
    cases status with
    | Err error =>
      simp only [core.result.Result.map_err_err] at mapping
      obtain ⟨_, _, impossible⟩ := returnedBind mapping
      cases Result.ok_injective impossible
    | Ok result =>
      cases result
      obtain ⟨owed, debt, written, openBit, enqueue, advance⟩ := owned_admit_appends admitted
      subst updated
      refine ⟨table, owed, rfl, openBit, debt, ?_, enqueue, advance, rfl, rfl, rfl⟩
      change (state.tables.slice.set_opt target (some
        { table with producer := { table.producer with outstanding := owed } })).val = _
      exact (Slice.set_opt_val_eq _ _ _).trans (set_opt_some _ _ _)

end RwLogVerified.NativePublication
