import RwLogVerified.RuntimeAgenda
import RwLogVerified.RuntimeRelay

/-! The extracted root completion controller reads the shared table frontiers
and calls the same scheduler, publication, and closure operations as evaluation. -/

namespace RwLogVerified.RuntimeRootCompletion

open Aeneas Aeneas.Std Result rwlog_agenda
open completion (RootPhase RootCompletion)
open RuntimeRelay (OnSuccess)

structure Effects (S : Type) where
  closed : S → Usize → Bool
  count : S → Usize → Usize
  gatePending : S → Usize → Bool
  rowWork : S → Usize → Usize
  extend : S → Option (Usize × Usize) → S → Prop
  watch : S → Usize → Usize → Usize → S → Prop
  scheduleBuild : S → S → Prop
  scheduleCopy : S → Usize → S → Prop
  publish : S → Usize → Usize → Usize → S → Prop
  sealRoot : S → Usize → S → Prop

/-- Effects on successful execution of graph, table, and agenda operations. -/
structure Realizes {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) : Prop where
  progress : ∀ state source, host.source_progress state source ⦃ out =>
    OnSuccess out (· = (view.closed state source, view.count state source)) ⦄
  gate : ∀ state root, host.ordinary_gate_pending state root ⦃ out =>
    out = view.gatePending state root ⦄
  rows : ∀ state root, host.rows_pending state root ⦃ out =>
    out = view.rowWork state root ⦄
  extend : ∀ state, host.extend_layer state ⦃ out =>
    OnSuccess out.1 fun ready => view.extend state ready out.2 ⦄
  watch : ∀ state root instruction, host.watch state root instruction ⦃ out =>
    OnSuccess out.1 fun source => view.watch state root instruction source out.2 ⦄
  scheduleBuild : ∀ state, host.schedule_build state ⦃ out =>
    OnSuccess out.1 fun _ => view.scheduleBuild state out.2 ⦄
  scheduleCopy : ∀ state root, host.schedule_copy state root ⦃ out =>
    OnSuccess out.1 fun _ => view.scheduleCopy state root out.2 ⦄
  publish : ∀ state root source row, host.publish_from state root source row ⦃ out =>
    OnSuccess out.1 fun _ => view.publish state root source row out.2 ⦄
  sealRoot : ∀ state root, host.«seal» state root ⦃ out =>
    OnSuccess out.1 fun _ => view.sealRoot state root out.2 ⦄

private theorem branch_ok {Value Error : Type} (value : Value) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok (E := Error) value) =
      ok (.Continue value) := rfl

def BuiltAt {S : Type} (view : Effects S) (state : S) (root : Usize)
    (phase : RootPhase) (next : S) : Prop :=
  ∃ extended ready, view.extend state ready extended ∧
    match ready with
    | none => phase = .Build ∧ view.scheduleBuild extended next
    | some (upper, retained) => ∃ source, phase = .Test source retained ∧
      view.watch extended root upper source next

theorem build_root_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) (state : S) (root : Usize) (invalid : Error) :
    completion.build_root host state root .Build invalid ⦃ out =>
      OnSuccess out.1 fun phase => BuiltAt view state root phase out.2 ⦄ := by
  unfold completion.build_root
  refine WP.spec_bind (laws.extend state) ?_
  rintro ⟨result, extended⟩ stepped
  cases result
  case Err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
  simp only [OnSuccess] at stepped
  change Std.bind _ _ ⦃ _ => _ ⦄
  rw [branch_ok, Std.bind_ok]
  rename_i ready
  cases ready with
  | none =>
    refine WP.spec_bind (laws.scheduleBuild extended) ?_
    rintro ⟨result, next⟩ queued
    cases result
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
    simp only [OnSuccess] at queued
    change Std.bind _ _ ⦃ _ => _ ⦄
    rw [branch_ok, Std.bind_ok]
    exact (WP.spec_ok _).mpr ⟨extended, none, stepped, rfl, queued⟩
  | some addresses =>
    obtain ⟨upper, retained⟩ := addresses
    refine WP.spec_bind (laws.watch extended root upper) ?_
    rintro ⟨result, next⟩ watched
    cases result
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
    simp only [OnSuccess] at watched
    change Std.bind _ _ ⦃ _ => _ ⦄
    rw [branch_ok, Std.bind_ok]
    rename_i source
    exact (WP.spec_ok _).mpr ⟨extended, some (upper, retained), stepped, source, rfl, watched⟩

def ObservedAt {S : Type} (view : Effects S) (state : S) (root : Usize)
    (before after : RootPhase) (next : S) : Prop :=
  match before with
  | .Build | .Copy _ _ _ => after = before ∧ next = state
  | .Test source retained =>
    if view.closed state source then
      if view.count state source = 0#usize then
        ∃ exactSource, after = .Read exactSource ∧ view.watch state root retained exactSource next
      else after = .Build ∧ view.scheduleBuild state next
    else after = before ∧ next = state
  | .Read source =>
    if view.closed state source && !view.gatePending state root then
      after = .Copy source 0#usize (view.count state source) ∧ view.scheduleCopy state root next
    else after = before ∧ next = state
  | .Drain =>
    after = .Drain ∧ if view.rowWork state root = 0#usize then view.sealRoot state root next else next = state

theorem observe_root_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) (state : S) (root : Usize) (phase : RootPhase) :
    completion.observe_root host state root phase ⦃ out =>
      OnSuccess out.1 fun after => ObservedAt view state root phase after out.2 ⦄ := by
  cases phase with
  | Build | Copy => exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  | Test source retained =>
    unfold completion.observe_root
    refine WP.spec_bind (laws.progress state source) ?_
    intro result exactResult
    cases result
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
    simp only [OnSuccess] at exactResult
    change Std.bind _ _ ⦃ _ => _ ⦄
    rw [branch_ok, Std.bind_ok]
    rename_i progress
    change progress = _ at exactResult
    subst progress
    by_cases closed : view.closed state source = true
    · change (if _ then _ else _) ⦃ _ => _ ⦄
      rw [ite_eq_left closed]
      by_cases empty : view.count state source = 0#usize
      · change (if _ then _ else _) ⦃ _ => _ ⦄
        rw [ite_eq_left empty]
        refine WP.spec_bind (laws.watch state root retained) ?_
        rintro ⟨result, next⟩ watched
        cases result
        case Err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
        simp only [OnSuccess] at watched
        change Std.bind _ _ ⦃ _ => _ ⦄
        rw [branch_ok, Std.bind_ok]
        rename_i exactSource
        exact (WP.spec_ok _).mpr (by simp [OnSuccess, ObservedAt, closed, empty, watched])
      · change (if _ then _ else _) ⦃ _ => _ ⦄
        rw [ite_eq_right empty]
        refine WP.spec_bind (laws.scheduleBuild state) ?_
        rintro ⟨result, next⟩ queued
        cases result
        case Err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
        simp only [OnSuccess] at queued
        change Std.bind _ _ ⦃ _ => _ ⦄
        rw [branch_ok, Std.bind_ok]
        exact (WP.spec_ok _).mpr (by simp [OnSuccess, ObservedAt, closed, empty, queued])
    · simp [closed, WP.spec_ok, OnSuccess, ObservedAt]
  | Read source =>
    unfold completion.observe_root
    refine WP.spec_bind (laws.progress state source) ?_
    intro result exactResult
    cases result
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
    simp only [OnSuccess] at exactResult
    change Std.bind _ _ ⦃ _ => _ ⦄
    rw [branch_ok, Std.bind_ok]
    rename_i progress
    change progress = _ at exactResult
    subst progress
    by_cases closed : view.closed state source = true
    · change (if _ then _ else _) ⦃ _ => _ ⦄
      rw [ite_eq_left closed]
      apply WP.spec_bind (laws.gate state root)
      intro pending exactPending
      subst pending
      by_cases gate : view.gatePending state root = true
      · simp [gate, closed, WP.spec_ok, OnSuccess, ObservedAt]
      · change (if _ then _ else _) ⦃ _ => _ ⦄
        rw [ite_eq_right gate]
        refine WP.spec_bind (laws.scheduleCopy state root) ?_
        rintro ⟨result, next⟩ queued
        cases result
        case Err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
        simp only [OnSuccess] at queued
        change Std.bind _ _ ⦃ _ => _ ⦄
        rw [branch_ok, Std.bind_ok]
        exact (WP.spec_ok _).mpr (by simp [OnSuccess, ObservedAt, closed, gate, queued])
    · simp [closed, WP.spec_ok, OnSuccess, ObservedAt]
  | Drain =>
    unfold completion.observe_root
    apply WP.spec_bind (laws.rows state root)
    intro amount exactAmount
    subst amount
    by_cases drained : view.rowWork state root = 0#usize
    · change (if _ then _ else _) ⦃ _ => _ ⦄
      rw [ite_eq_left drained]
      refine WP.spec_bind (laws.sealRoot state root) ?_
      rintro ⟨result, next⟩ sealed
      cases result
      case Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
      simp only [OnSuccess] at sealed
      change Std.bind _ _ ⦃ _ => _ ⦄
      rw [branch_ok, Std.bind_ok]
      exact (WP.spec_ok _).mpr (by simp [OnSuccess, ObservedAt, drained, sealed])
    · simp [drained, WP.spec_ok, OnSuccess, ObservedAt]

def CopiedAt {S : Type} (view : Effects S) (state : S) (root source index limit : Usize)
    (phase : RootPhase) (next : S) : Prop :=
  if index.val < limit.val then
    ∃ published, view.publish state root source index published ∧
      if index.val + 1 < limit.val then
        ∃ resume, resume.val = index.val + 1 ∧ phase = .Copy source resume limit ∧
          view.scheduleCopy published root next
      else phase = .Drain ∧ next = published
  else phase = .Drain ∧ next = state

theorem copy_root_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) (state : S)
    (root source index limit : Usize) (invalid : Error) :
    completion.copy_root host state root (.Copy source index limit) invalid ⦃ out =>
      OnSuccess out.1 fun phase => CopiedAt view state root source index limit phase out.2 ⦄ := by
  unfold completion.copy_root
  apply WP.spec_bind (RuntimeAgenda.consume_cursor_spec index limit)
  intro cursor exactCursor
  cases cursor with
  | none =>
    have exhausted : ¬ index.val < limit.val := by omega
    exact (WP.spec_ok _).mpr (by simp [OnSuccess, CopiedAt, exhausted])
  | some cursor =>
    obtain ⟨atRow, sameRow, nextAt, hasMore⟩ := exactCursor
    simp only [sameRow]
    refine WP.spec_bind (laws.publish state root source index) ?_
    rintro ⟨result, published⟩ publishedRow
    cases result
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
    simp only [OnSuccess] at publishedRow
    change Std.bind _ _ ⦃ _ => _ ⦄
    rw [branch_ok, Std.bind_ok]
    by_cases more : cursor.more = true
    · change (if _ then _ else _) ⦃ _ => _ ⦄
      rw [ite_eq_left more]
      refine WP.spec_bind (laws.scheduleCopy published root) ?_
      rintro ⟨result, next⟩ queued
      cases result
      case Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess]
      simp only [OnSuccess] at queued
      change Std.bind _ _ ⦃ _ => _ ⦄
      rw [branch_ok, Std.bind_ok]
      apply (WP.spec_ok _).mpr
      simp only [OnSuccess, CopiedAt, atRow, hasMore.mp more, ↓reduceIte]
      exact ⟨published, publishedRow, cursor.next, nextAt, rfl, queued⟩
    · change (if _ then _ else _) ⦃ _ => _ ⦄
      rw [ite_eq_right more]
      apply (WP.spec_ok _).mpr
      simp only [OnSuccess, CopiedAt, atRow, mt hasMore.mpr more, ↓reduceIte]
      exact ⟨published, publishedRow, by simp⟩

theorem owns_publication_spec (phase : RootPhase) :
    completion.RootPhase.owns_publication phase ⦃ owns => owns = true ↔
      (∃ source index limit, phase = .Copy source index limit) ∨ phase = .Drain ⦄ := by
  cases phase <;> simp [completion.RootPhase.owns_publication, WP.spec_ok]

end RwLogVerified.RuntimeRootCompletion
