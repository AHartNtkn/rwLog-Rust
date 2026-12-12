import RwlogEngine.Funs
import RwLogVerified.RuntimeReductionMeaning
import RwLogVerified.NativeHeadIndex

open Aeneas Aeneas.Std Result RwLog

namespace RwLogVerified.NativeReduction

open Runtime.Sorts.Filter (ScanAt ProbeAt CompactedAt CheckedRowAt)

noncomputable section

abbrev NativeCursor := rwlog_engine.rwlog_sorts.filter.Cursor
abbrev NativeStep := rwlog_engine.rwlog_sorts.filter.FilterStep
abbrev NativeChecked := rwlog_engine.rwlog_sorts.filter.CheckedRow
abbrev ProbeStep := rwlog.rwlog_sorts.filter.GuardStep
abbrev Error := rwlog.validation.ConstraintError
abbrev Poll := rwlog_engine.row_constraints.GuardCheck
abbrev RowReduction := rwlog_engine.row_constraints.RowReduction

private def cursorOf (cursor : NativeCursor) : rwlog_sorts.filter.Cursor :=
  ⟨cursor.next, cursor.kept⟩

private def stepOf : NativeStep → rwlog_sorts.filter.FilterStep
  | .Pending => .Pending
  | .Done kept => .Done kept
  | .Refuted => .Refuted

private def checkedOf : NativeChecked → rwlog_sorts.filter.CheckedRow
  | .Pending => .Pending
  | .Refuted => .Refuted
  | .Retain => .Retain
  | .Project => .Project
  | .Visible => .Visible

private def mapRust {A B E : Type} (f : A → B) : core.result.Result A E → core.result.Result B E
  | .Ok value => .Ok (f value)
  | .Err error => .Err error

private def probeOf : ProbeStep → rwlog_sorts.filter.GuardStep
  | .Pending => .Pending
  | .Residual => .Residual
  | .Holds truth => .Holds truth

private abbrev actualPoll :=
  rwlog_engine.row_constraints.GuardCheck.Insts.Rwlog_sortsFilterGuardPollConstraintError

/-- Only the guard outcome's generated enum is re-encoded. The Rust job, its
    cache, resource result, and address remain exactly those of the live call. -/
def poller : rwlog_sorts.filter.GuardPoll Poll Error where
  poll state handle := do
    let (result, next) ← actualPoll.poll state handle
    .ok (mapRust probeOf result, next)

private def portableStep
    (out : core.result.Result NativeStep Error × NativeCursor × Slice Usize × Poll) :
    core.result.Result rwlog_sorts.filter.FilterStep Error × rwlog_sorts.filter.Cursor × Slice Usize × Poll :=
  (mapRust stepOf out.1, cursorOf out.2.1, out.2.2)

private def portableChecked
    (out : core.result.Result NativeChecked Error × NativeCursor × alloc.vec.Vec Usize × Poll) :
    core.result.Result rwlog_sorts.filter.CheckedRow Error × rwlog_sorts.filter.Cursor × alloc.vec.Vec Usize × Poll :=
  (mapRust checkedOf out.1, cursorOf out.2.1, out.2.2)

private theorem spec_readout {A B : Type} (computation : Result A) (adapt : A → B) (post : B → Prop) :
    (Std.bind computation (fun value => .ok (adapt value))) ⦃ out => post out ⦄ →
      computation ⦃ value => post (adapt value) ⦄ := by
  cases computation using Result.cases <;> simp [WP.spec_ok, WP.spec_div]

private theorem filter_step_replay (cursor : NativeCursor) (guards : Slice Usize) (poll : Poll) :
    Std.bind (rwlog_engine.rwlog_sorts.filter.step actualPoll cursor guards poll)
      (fun out => .ok (portableStep out)) =
    rwlog_sorts.filter.step poller (cursorOf cursor) guards poll := by
  unfold rwlog_engine.rwlog_sorts.filter.step rwlog_sorts.filter.step
  simp only [cursorOf]
  by_cases finished : cursor.next = guards.len
  · simp [finished, portableStep, cursorOf, mapRust, stepOf]
  · simp [finished]
    congr 1
    funext handle
    simp only [poller, Std.bind_assoc]
    congr 1
    funext received
    rcases received with ⟨outcome, next⟩
    cases outcome with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, portableStep, cursorOf, mapRust]
    | Ok result =>
      cases result with
      | Pending => simp [core.result.Result.Insts.CoreOpsTry.branch, portableStep, cursorOf, mapRust, probeOf, stepOf]
      | Residual => simp [core.result.Result.Insts.CoreOpsTry.branch, portableStep, cursorOf, mapRust, probeOf, stepOf]
      | Holds truth => cases truth <;>
        simp [core.result.Result.Insts.CoreOpsTry.branch, portableStep, cursorOf, mapRust, probeOf, stepOf]

private abbrev actualBuffer := rwlog_engine.rwlog_sorts.filter.VecGuards.Insts.Rwlog_sortsFilterGuardBuffer
private theorem trim_spec (guards : alloc.vec.Vec Usize) (kept : Usize) :
    actualBuffer.truncate guards kept ⦃ trimmed => trimmed.val = guards.val.take kept.val ⦄ :=
  (WP.spec_ok _).mpr (by simp)

/-- The actual Engine's filter branch is the existing exact guard scan,
    including local witnesses, skipped true guards, and refutation. -/
theorem check_exact (source : Sorts) (termAt : Usize → Pat)
    (probe : Runtime.Sorts.Filter.Probe poller source termAt)
    (original : List Usize) (cursor : NativeCursor) (guards : alloc.vec.Vec Usize) (poll : Poll)
    (columns : List RwLogAnswers.Column) (width visible : Usize)
    (scan : ScanAt source termAt original (cursorOf cursor) guards.val)
    (active : ProbeAt probe poll (cursorOf cursor) guards.val) :
    rwlog_engine.rwlog_sorts.filter.check_row actualBuffer actualPoll cursor guards poll width visible ⦃ out =>
      CheckedRowAt probe original (cursorOf cursor) poll columns width visible (portableChecked out) ⦄ := by
  have filtered := Runtime.Sorts.Filter.step_row_spec poller source termAt probe original
    (cursorOf cursor) guards.slice poll scan active columns
  rw [← filter_step_replay cursor] at filtered
  have native := spec_readout _ portableStep _ filtered
  unfold rwlog_engine.rwlog_sorts.filter.check_row
  simp only [alloc.vec.Vec.deref_mut, lift, Std.bind_ok]
  step with native as ⟨result, next, remaining, afterPoll, checked⟩
  cases result with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      CheckedRowAt, portableChecked, mapRust]
  | Ok result =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    cases result with
    | Pending => exact (WP.spec_ok _).mpr checked
    | Refuted => exact (WP.spec_ok _).mpr checked
    | Done kept =>
      step with trim_spec ⟨remaining⟩ kept as ⟨retained, trimmed⟩
      have equivalent : CompactedAt source termAt columns original retained.val := by
        rw [trimmed]
        exact checked
      split
      · rename_i sameWidth
        exact (WP.spec_ok _).mpr ⟨sameWidth, equivalent⟩
      · rename_i hidden
        step with alloc.vec.Vec.is_empty.spec retained as ⟨empty, tested⟩
        cases empty
        · have nonempty : retained.val ≠ [] := by simpa [alloc.vec.Vec.length] using tested.symm
          exact (WP.spec_ok _).mpr ⟨hidden, nonempty, equivalent⟩
        · have noGuards : retained.val = [] := List.length_eq_zero_iff.mp (by
            simpa [alloc.vec.Vec.length] using tested.symm)
          exact (WP.spec_ok _).mpr ⟨hidden, noGuards, equivalent⟩

section Ready

open RwLogAnswers.ScopeAssembly (inputRow localView)
open RwLogAnswers.RowReadback (ColumnsScoped nativeRecorded)
open RuntimeRowArena (Captured decode meaning)
open NativeHeadIndex (portableNodes)

abbrev Answer := rwlog_native_answers.Answer
abbrev Arena := rwlog_native_graph.arena.Arena
abbrev Constraint := rwlog.validation.ConstraintJob
abbrev Index := std.collections.hash.map.HashMap Usize Usize std.hash.random.RandomState alloc.alloc.Global
abbrev Prepared := rwlog.validation.PreparedSorts
  (std.collections.hash.map.HashMap U32 Usize std.hash.random.RandomState alloc.alloc.Global)
abbrev Ground := rwlog.validation.GroundStates Index
abbrev Outcome := core.result.Result (rwlog_engine.rwlog_agenda.reduction.ReductionStep RowReduction Answer) Error × Ground

/-- Physical row fields are shared by the native and standalone answer models. -/
def sourceRow (row : Answer) : rwlog_answers.Answer :=
  ⟨row.width, row.visible_width, row.columns, row.constraints⟩

abbrev nodes (arena : Arena) := portableNodes arena.nodes.deref
abbrev termAt (arena : Arena) (names : Nat → Sym) (row : Answer) :=
  fun handle => decode (nodes arena) names row.width.val (localView handle)
abbrev columnAt (arena : Arena) (names : Nat → Sym) (row : Answer) :=
  (inputRow (sourceRow row) (decode (nodes arena) names row.width.val)).columns

/-- A refuted candidate denotes the empty relation. A ready row retains the
    candidate's exact relation and its valid arena handles at the returned width. -/
def ReadyAt (source : Sorts) (arena : Arena) (names : Nat → Sym) (original : Answer) : Option Answer → Prop
  | none => ∀ external, ¬ meaning source.interp (nodes arena) names (sourceRow original) external
  | some emitted => Captured (nodes arena) names (sourceRow emitted) ∧ ∀ external,
      meaning source.interp (nodes arena) names (sourceRow emitted) external ↔
        meaning source.interp (nodes arena) names (sourceRow original) external

def StepAt (source : Sorts) (arena : Arena) (names : Nat → Sym) (original : Answer) (out : Outcome) : Prop :=
  match out.1 with
  | .Ok (.Ready row) => ReadyAt source arena names original row
  | _ => True

private abbrev validationMap :=
  rwlog_engine.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap
    core.cmp.EqU32 rwlog_engine.U32.Insts.CoreHashHash

private abbrev groundMap :=
  rwlog_engine.std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.RwlogValidationGroundStorage

private abbrev defaultGround := rwlog_engine.validation.GroundStates.Insts.CoreDefaultDefault groundMap

private theorem take_ground (states : Ground) :
    rwlog_engine.core.mem.take defaultGround states = .ok (states, some []) := by
  simp [rwlog_engine.core.mem.take, rwlog_engine.validation.GroundStates.Insts.CoreDefaultDefault.default,
    rwlog.validation.GroundStates.Insts.CoreDefaultDefault.default,
    rwlog_engine.validation.groundDictionary, rwlog_engine.validation.mapDictionary,
    rwlog.std.collections.hash.map.HashMapKUsizeRandomStateGlobal.Insts.RwlogValidationValidationMap.empty,
    std.collections.hash.map.HashMapKVRandomStateGlobal.new]

private theorem projected {source : Sorts} {arena : Arena} {names : Nat → Sym} {original : Answer}
    (captured : Captured (nodes arena) names (sourceRow original))
    (columns : ColumnsScoped (nodes arena) names (nativeRecorded (sourceRow original)))
    (fits : original.visible_width.val ≤ original.width.val) (kept : alloc.vec.Vec Usize)
    (confined : ∀ handle ∈ kept.val, handle ∈ original.constraints.val ∧
      ∀ slot ∈ (termAt arena names original handle).vars, slot < original.visible_width.val)
    (equiv : ∀ external, (⟨columnAt arena names original, kept.val.map (termAt arena names original)⟩ :
      RwLogAnswers.Row).Valid source external ↔
      (inputRow (sourceRow original) (decode (nodes arena) names original.width.val)).Valid source external) :
    ReadyAt source arena names original (some { original with width := original.visible_width, constraints := kept }) := by
  have exactProjection := RuntimeRowArena.project_visible_exact columns fits captured kept source confined equiv
  rw [rwlog_answers.Answer.project_visible, WP.spec_ok] at exactProjection
  exact ⟨exactProjection.1, exactProjection.2.2⟩

private theorem retained {source : Sorts} {arena : Arena} {names : Nat → Sym} {original : Answer}
    (captured : Captured (nodes arena) names (sourceRow original)) (kept : alloc.vec.Vec Usize)
    (compact : CompactedAt source (termAt arena names original) (columnAt arena names original)
      original.constraints.val kept.val) :
    ReadyAt source arena names original (some { original with constraints := kept }) :=
  RuntimeRowArena.compacted_guards_exact captured kept source compact

private theorem empty_index :
    rwlog_engine.std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default
      Usize Usize rwlog_engine.std.hash.random.RandomState.Insts.CoreDefaultDefault = .ok ([] : Index) := by
  simp [rwlog_engine.std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    std.hash.random.RandomState.Insts.CoreDefaultDefault.default]

/-- Any Ready result from the actual Rust Check phase has exactly the
    unreduced source row's meaning. Pending buffers used by projection are
    covered by `check_exact`. The active guard job is interpreted by `probe`. -/
theorem step_check (source : Sorts) (prepared : Prepared) (arena : Arena) (names : Nat → Sym)
    (original : Answer) (guards : alloc.vec.Vec Usize) (cursor : NativeCursor) (job : Option Constraint)
    (ground : Ground) (probe : Runtime.Sorts.Filter.Probe poller source (termAt arena names original))
    (captured : Captured (nodes arena) names (sourceRow original))
    (columns : ColumnsScoped (nodes arena) names (nativeRecorded (sourceRow original)))
    (fits : original.visible_width.val ≤ original.width.val)
    (scan : ScanAt source (termAt arena names original) original.constraints.val (cursorOf cursor) guards.val)
    (active : ProbeAt probe ⟨prepared, arena, job, ground⟩ (cursorOf cursor) guards.val) :
    rwlog_engine.row_constraints.RowReduction.step ⟨{ original with constraints := guards }, .Check cursor, job⟩ prepared arena ground ⦃
      out => StepAt source arena names original out ⦄ := by
  have checked := check_exact source (termAt arena names original) probe original.constraints.val cursor guards
    ⟨prepared, arena, job, ground⟩ (columnAt arena names original) original.width original.visible_width scan active
  unfold rwlog_engine.row_constraints.RowReduction.step
  simp only [take_ground, rwlog_engine.validation.PreparedSorts.membership_table,
    rwlog.validation.PreparedSorts.membership_table, Std.bind_ok]
  unfold rwlog_engine.rwlog_sorts.reduction.step
  change WP.spec (Std.bind (Std.bind (rwlog_engine.rwlog_sorts.filter.check_row actualBuffer actualPoll
    cursor guards ⟨prepared, arena, job, ground⟩ original.width original.visible_width) _) _) _
  rw [Std.bind_assoc]
  refine WP.spec_bind checked fun checkedOut observed => ?_
  rcases checkedOut with ⟨outcome, next, afterGuards, afterPoll⟩
  cases outcome with
  | Err error =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, StepAt]
  | Ok status =>
    cases status <;> simp [core.result.Result.Insts.CoreOpsTry.branch, StepAt]
    case Project =>
      simp [empty_index, rwlog_engine.rwlog_sorts.projection.begin]
    case Refuted => exact observed
    case Retain =>
      have compact : CompactedAt source (termAt arena names original) (columnAt arena names original)
          original.constraints.val afterGuards.val := observed.2
      exact retained captured afterGuards compact
    case Visible =>
      have ⟨_, empty, compact⟩ : original.width ≠ original.visible_width ∧ afterGuards.val = [] ∧
          CompactedAt source (termAt arena names original) (columnAt arena names original)
            original.constraints.val afterGuards.val := observed
      simp [rwlog_native_answers.Answer.project_visible]
      apply projected captured columns fits
      · simp [alloc.vec.Vec.new]
      · intro external
        change afterGuards.val = [] at empty
        have noGuards : (alloc.vec.Vec.new Usize).val = afterGuards.val := by simp [alloc.vec.Vec.new, empty]
        rw [noGuards]
        exact compact.2 external

open rwlog_engine.rwlog_sorts.projection (Projection ProjectStep)

abbrev ProjectOutcome := core.result.Result ProjectStep rwlog.rwlog_sorts.grouping.GroupingError × Projection Index

private abbrev groups :=
  rwlog_engine.std.collections.hash.map.HashMapUsizeUsizeRandomStateGlobal.Insts.Rwlog_sortsGroupingGroupIndex

private abbrev decoder :=
  rwlog_engine.row_constraints.GuardDecoder.Insts.Rwlog_sortsProjectionUnaryGuard

/-- The projector's result is interpreted against the already compacted guards.
    A visible result keeps precisely those native handles selected by its cursor. -/
def ProjectionAt (source : Sorts) (arena : Arena) (names : Nat → Sym) (original : Answer)
    (guards : alloc.vec.Vec Usize) (out : ProjectOutcome) : Prop :=
  let terms := termAt arena names original
  let columns := columnAt arena names original
  match out.1 with
  | .Ok .Empty => ∀ external,
    ¬ (⟨columns, guards.val.map terms⟩ : RwLogAnswers.Row).Valid source external
  | .Ok .Projected =>
    (∀ id ∈ out.2.kept.val, id ∈ guards.val ∧ ∀ slot ∈ (terms id).vars, slot < original.visible_width.val) ∧
    ∀ external, (⟨columns, out.2.kept.val.map terms⟩ : RwLogAnswers.Row).Valid source external ↔
      (⟨columns, guards.val.map terms⟩ : RwLogAnswers.Row).Valid source external
  | _ => True

/-- The precise premise concerns the actual native projection call with the
    ordered source columns and the membership table held in PreparedSorts. -/
def Projects (source : Sorts) (prepared : Prepared) (arena : Arena) (names : Nat → Sym)
    (original : Answer) (guards : alloc.vec.Vec Usize) (project : Projection Index) : Prop :=
  rwlog_engine.rwlog_sorts.projection.step groups decoder project ⟨prepared, arena⟩ guards.deref
    original.width original.visible_width prepared.members.deref prepared.width ⦃
      out => ProjectionAt source arena names original guards out ⦄

/-- Once the native projector's classification is exact, the actual reducer's
    projected, retained, and refuted rows have their original source meaning. -/
theorem step_project (source : Sorts) (prepared : Prepared) (arena : Arena) (names : Nat → Sym)
    (original : Answer) (guards : alloc.vec.Vec Usize) (cursor : Projection Index) (job : Option Constraint)
    (ground : Ground)
    (captured : Captured (nodes arena) names (sourceRow original))
    (columns : ColumnsScoped (nodes arena) names (nativeRecorded (sourceRow original)))
    (fits : original.visible_width.val ≤ original.width.val)
    (compact : CompactedAt source (termAt arena names original) (columnAt arena names original)
      original.constraints.val guards.val)
    (projection : Projects source prepared arena names original guards cursor) :
    rwlog_engine.row_constraints.RowReduction.step ⟨{ original with constraints := guards }, .Project cursor, job⟩
      prepared arena ground ⦃ out => StepAt source arena names original out ⦄ := by
  unfold rwlog_engine.row_constraints.RowReduction.step
  simp only [take_ground, rwlog_engine.validation.PreparedSorts.membership_table,
    rwlog.validation.PreparedSorts.membership_table, Std.bind_ok]
  unfold rwlog_engine.rwlog_sorts.reduction.step rwlog_engine.rwlog_sorts.reduction.project_step
  change WP.spec (Std.bind (Std.bind (rwlog_engine.rwlog_sorts.projection.step groups decoder cursor
    ⟨prepared, arena⟩ guards.deref original.width original.visible_width prepared.members.deref prepared.width) _) _) _
  rw [Std.bind_assoc]
  refine WP.spec_bind projection fun projectedOut observed => ?_
  rcases projectedOut with ⟨outcome, next⟩
  cases outcome with
  | Err error =>
    cases error <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      rwlog.validation.ConstraintError.Insts.CoreConvertFromGroupingError.from, StepAt]
  | Ok status =>
    cases status <;> simp [core.result.Result.Insts.CoreOpsTry.branch, StepAt]
    case KeepOriginal => exact retained captured guards compact
    case Empty => exact fun external originalHolds => observed external ((compact.2 external).mpr originalHolds)
    case Projected =>
      simp [rwlog_native_answers.Answer.project_visible]
      change (∀ id ∈ next.kept.val, id ∈ guards.val ∧ ∀ slot ∈ (termAt arena names original id).vars,
        slot < original.visible_width.val) ∧ _ at observed
      apply projected captured columns fits next.kept
      · intro id member
        have kept := observed.1 id member
        exact ⟨compact.1.subset kept.1, kept.2⟩
      · intro external
        exact (observed.2 external).trans (compact.2 external)

end Ready

end
end RwLogVerified.NativeReduction
