import RwlogEngine.Start
import RwLogVerified.NativeObservation

open Aeneas Aeneas.Std Result alloc.vec

noncomputable section

namespace RwLogVerified.NativePublication

open rwlog_engine rwlog_engine.rwlog_agenda

/-- The concrete publication keeps the retained rows or appends the offered row.
A successful append identifies the first new offset. -/
def RowsAt {Row Error : Type} (before : Vec Row) (row : Row)
    (outcome : core.result.Result delivery.Publication Error) (after : Vec Row) : Prop :=
  match outcome with
  | .Ok (.Appended index _) => after.val = before.val ++ [row] ∧ index.val = before.val.length
  | .Ok .Duplicate => after.val = before.val
  | .Err _ => after.val = before.val ∨ after.val = before.val ++ [row]

private def committed_event (outcome : core.result.Result delivery.Committed delivery.DeliveryError) :
    core.result.Result delivery.Publication delivery.DeliveryError :=
  match outcome with
  | .Err error => .Err error
  | .Ok record => .Ok record.publication

private theorem commit_rows {Row : Type} (rows : Vec Row) (leaf : Option Usize)
    (readers : Usize) (row : Row) (debt : Outstanding) :
    delivery.commit_publication rows leaf readers row debt ⦃ out =>
      RowsAt rows row (committed_event out.1) out.2.1 ⦄ := by
  unfold delivery.commit_publication
  simp only [lift, Std.bind_ok]
  cases removed : debt.publications.checked_sub 1#usize with
  | none => exact (WP.spec_ok _).mpr (Or.inl rfl)
  | some remaining =>
    cases leaf with
    | some index => exact (WP.spec_ok _).mpr rfl
    | none =>
      cases added : debt.deliveries.checked_add readers with
      | none => exact (WP.spec_ok _).mpr (Or.inl rfl)
      | some deliveries =>
        by_cases full : Vec.len rows = core.num.Usize.MAX
        · simp only [ite_eq_left full]
          exact (WP.spec_ok _).mpr (Or.inl rfl)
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
          exact ⟨appended, rfl⟩

private theorem leaf_rows {Row : Type} (leaves : Vec (Option Usize)) (path : Usize)
    (rows : Vec Row) (readers : Usize) (row : Row) (debt : Outstanding) :
    publication.commit_leaf leaves path rows readers row debt ⦃ out =>
      RowsAt rows row (committed_event out.1) out.2.2 ⦄ := by
  unfold publication.commit_leaf
  dsimp only
  split
  · exact (WP.spec_ok _).mpr (Or.inl rfl)
  · rename_i inside
    have inBounds : path.val < leaves.val.length := by scalar_tac
    step with Vec.index_mut_usize_spec leaves path inBounds as ⟨before, put, _, _⟩
    step with commit_rows rows before readers row debt as ⟨outcome, afterRows, after, effect⟩
    exact effect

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
    exact Or.inl rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at returned
  obtain ⟨blocked, _, left⟩ := returnedBind returned
  cases blocked
  case true =>
    simp only [↓reduceIte] at left
    cases Result.ok_injective left
    exact Or.inl rfl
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
    exact effect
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
      simpa [RowsAt, committed_event, event] using effect
    | Appended index limit =>
      have appended : rows'.val = rows.val ++ [row] ∧ index.val = rows.val.length := by
        simpa [RowsAt, committed_event, event] using effect
      simp only [event] at left
      by_cases wakeNeeded : limit > 0#usize
      · simp only [wakeNeeded, ite_eq_left] at left
        obtain ⟨wake, _, left⟩ := returnedBind left
        obtain ⟨⟨next, scheduled⟩, _, left⟩ := returnedBind left
        cases next with
        | none =>
          simp [core.option.Option.ok_or,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from] at left
          subst out
          exact Or.inr appended.1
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
theorem engine_commit_publication_rows
    {state next : NativeEngine} {target path : Usize} {table : engine.Table}
    {row : rwlog_native_answers.Answer} {outcome : core.result.Result delivery.Publication engine.EngineError}
    (present : state.tables.val[target.val]? = some table)
    (returned : engine.Engine.commit_publication_leaf nativeStorage state target path row =
      .ok (outcome, next)) :
    next.plan = state.plan ∧ next.root = state.root ∧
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
  refine ⟨rfl, rfl, rows, index, ?_, ?_⟩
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
    change after.val = before.val ∨ after.val = before.val ++ [row] at effect
    rcases effect with same | appended
    · rw [same]
    · rw [appended]
      exact List.prefix_append _ _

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
  obtain ⟨plan, root, rows, index, tables, effect⟩ := engine_commit_publication_rows present returned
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
  obtain ⟨plan, root, rows, rowIndex, tables, effect⟩ := engine_commit_publication_rows present returned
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

end RwLogVerified.NativePublication
