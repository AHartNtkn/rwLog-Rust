import RwLogVerified.RuntimeAgenda
import RwLogVerified.RuntimeRelay
import RwLogVerified.RuntimeRegistry

/-! The extracted root completion controller reads the shared table frontiers
and calls the same scheduler, publication, and closure operations as evaluation. -/

namespace RwLogVerified.RuntimeRootCompletion

open Aeneas Aeneas.Std Result rwlog_agenda
open completion (RootPhase RootCompletion)
open RuntimeRelay (OnSuccess)

structure Effects (S : Type) where
  closed : S → Usize → Bool
  count : S → Usize → Usize
  rowWork : S → Usize → Usize
  extend : S → Option (Usize × Usize) → S → Prop
  watch : S → Usize → Usize → Usize → S → Prop
  scheduleBuild : S → S → Prop
  scheduleCopy : S → Usize → S → Prop
  publish : S → Usize → Usize → Usize → S → Prop
  sealRoot : S → Usize → S → Prop

/-- Associate a watched slot with the Engine's closed and retained-row views. -/
structure ProgressReadout {S : Type} (view : Effects S) where
  Table : Type
  Row : Type
  ports : registry.TableReaders Table
  tables : S → Slice Table
  rowsOf : Table → List Row
  closedOf : Table → Bool
  port : RuntimeRegistry.ProgressPortAt ports rowsOf closedOf
  closed : ∀ state (source : Usize) table, (tables state).val[source.val]? = some table →
    view.closed state source = closedOf table
  count : ∀ state (source : Usize) table, (tables state).val[source.val]? = some table →
    (view.count state source).val = (rowsOf table).length

/-- Effects on successful execution of graph, table, and agenda operations. -/
structure Realizes {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) : Prop where
  progressCall : ∃ (readout : ProgressReadout view) (errorOf : delivery.DeliveryError → Error),
    ∀ state source, host.source_progress state source = (do
      let observed ← registry.source_progress readout.ports (readout.tables state) source
      match observed with
      | .Ok value => ok (.Ok value)
      | .Err error => ok (.Err (errorOf error)))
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

/-- Frame every mutating root callback, including a callback that returns
an error after performing earlier native writes. -/
structure Frames {S Error : Type} (host : RootCompletion S Error) (frame : S → S → Prop) : Prop where
  extend : ∀ state, host.extend_layer state ⦃ out => frame state out.2 ⦄
  watch : ∀ state root instruction, host.watch state root instruction ⦃ out => frame state out.2 ⦄
  build : ∀ state, host.schedule_build state ⦃ out => frame state out.2 ⦄
  copy : ∀ state root, host.schedule_copy state root ⦃ out => frame state out.2 ⦄
  publish : ∀ state root source row, host.publish_from state root source row ⦃ out => frame state out.2 ⦄
  sealRoot : ∀ state root, host.«seal» state root ⦃ out => frame state out.2 ⦄

/-- Build and observer transitions can change the controller and agenda
without calling the retained-row publication callback. -/
structure ControllerFrames {S Error : Type} (host : RootCompletion S Error) (frame : S → S → Prop) : Prop where
  extend : ∀ state, host.extend_layer state ⦃ out => frame state out.2 ⦄
  watch : ∀ state root instruction, host.watch state root instruction ⦃ out => frame state out.2 ⦄
  build : ∀ state, host.schedule_build state ⦃ out => frame state out.2 ⦄
  copy : ∀ state root, host.schedule_copy state root ⦃ out => frame state out.2 ⦄
  sealRoot : ∀ state root, host.«seal» state root ⦃ out => frame state out.2 ⦄

/-- Only the layer step, upper watch, and build continuation are used by
a build credit. Other controller callbacks are outside this frame. -/
structure BuildFrames {S Error : Type} (host : RootCompletion S Error) (frame : S → S → Prop) : Prop where
  extend : ∀ state, host.extend_layer state ⦃ out => frame state out.2 ⦄
  watch : ∀ state root instruction, host.watch state root instruction ⦃ out => frame state out.2 ⦄
  build : ∀ state, host.schedule_build state ⦃ out => frame state out.2 ⦄

theorem ControllerFrames.forBuild {S Error : Type} {host : RootCompletion S Error} {frame : S → S → Prop}
    (frames : ControllerFrames host frame) : BuildFrames host frame :=
  ⟨frames.extend, frames.watch, frames.build⟩

private theorem Frames.controller {S Error : Type} {host : RootCompletion S Error}
    {frame : S → S → Prop} (frames : Frames host frame) : ControllerFrames host frame :=
  ⟨frames.extend, frames.watch, frames.build, frames.copy, frames.sealRoot⟩

private theorem Realizes.trivialFrames {S Error : Type} {host : RootCompletion S Error}
    {view : Effects S} (laws : Realizes host view) : Frames host (fun _ _ => True) where
  extend state := WP.spec_mono (laws.extend state) (fun _ _ => trivial)
  watch state root instruction := WP.spec_mono (laws.watch state root instruction) (fun _ _ => trivial)
  build state := WP.spec_mono (laws.scheduleBuild state) (fun _ _ => trivial)
  copy state root := WP.spec_mono (laws.scheduleCopy state root) (fun _ _ => trivial)
  publish state root source row := WP.spec_mono (laws.publish state root source row) (fun _ _ => trivial)
  sealRoot state root := WP.spec_mono (laws.sealRoot state root) (fun _ _ => trivial)

theorem Realizes.progress {S Error : Type} {host : RootCompletion S Error}
    {view : Effects S} (laws : Realizes host view) (state : S) (source : Usize) :
    host.source_progress state source ⦃ out =>
      OnSuccess out (· = (view.closed state source, view.count state source)) ⦄ := by
  obtain ⟨readout, errorOf, actual⟩ := laws.progressCall
  rw [actual]
  apply WP.spec_bind (RuntimeRegistry.source_progress_spec readout.ports readout.rowsOf
    readout.closedOf readout.port (readout.tables state) source)
  intro result received
  cases result with
  | Err => exact (WP.spec_ok _).mpr trivial
  | Ok observed =>
    obtain ⟨closed, count⟩ := observed
    obtain ⟨table, stored, closedAt, counted⟩ := received
    exact (WP.spec_ok _).mpr (Prod.ext (closedAt.trans (readout.closed state source table stored).symm)
      (UScalar.eq_of_val_eq (counted.trans (readout.count state source table stored).symm)))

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

theorem build_root_controller_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) {frame : S → S → Prop}
    (frames : BuildFrames host frame) (refl : ∀ state, frame state state) (trans : ∀ {before mid after}, frame before mid → frame mid after → frame before after) (state : S) (root : Usize) (phase : RootPhase) (invalid : Error) :
    completion.build_root host state root phase invalid ⦃ out =>
      (OnSuccess out.1 fun phase => BuiltAt view state root phase out.2) ∧ frame state out.2 ⦄ := by
  cases phase <;> try exact (WP.spec_ok _).mpr ⟨trivial, refl state⟩
  unfold completion.build_root
  refine WP.spec_bind (WP.spec_and (laws.extend state) (frames.extend state)) ?_
  rintro ⟨result, extended⟩ ⟨stepped, buildFrame⟩
  cases result
  case Err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, buildFrame]
  simp only [OnSuccess] at stepped
  change Std.bind _ _ ⦃ _ => _ ⦄
  rw [branch_ok, Std.bind_ok]
  rename_i ready
  cases ready with
  | none =>
    refine WP.spec_bind (WP.spec_and (laws.scheduleBuild extended) (frames.build extended)) ?_
    rintro ⟨result, next⟩ ⟨queued, queueFrame⟩
    cases result
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, trans buildFrame queueFrame]
    simp only [OnSuccess] at queued
    change Std.bind _ _ ⦃ _ => _ ⦄
    rw [branch_ok, Std.bind_ok]
    exact (WP.spec_ok _).mpr ⟨⟨extended, none, stepped, rfl, queued⟩, trans buildFrame queueFrame⟩
  | some addresses =>
    obtain ⟨upper, retained⟩ := addresses
    refine WP.spec_bind (WP.spec_and (laws.watch extended root upper) (frames.watch extended root upper)) ?_
    rintro ⟨result, next⟩ ⟨watched, watchFrame⟩
    cases result
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, trans buildFrame watchFrame]
    simp only [OnSuccess] at watched
    change Std.bind _ _ ⦃ _ => _ ⦄
    rw [branch_ok, Std.bind_ok]
    rename_i source
    exact (WP.spec_ok _).mpr ⟨⟨extended, some (upper, retained), stepped, source, rfl, watched⟩,
      trans buildFrame watchFrame⟩

theorem build_root_framed_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) {frame : S → S → Prop}
    (frames : Frames host frame) (refl : ∀ state, frame state state)
    (trans : ∀ {before mid after}, frame before mid → frame mid after → frame before after)
    (state : S) (root : Usize) (phase : RootPhase) (invalid : Error) :
    completion.build_root host state root phase invalid ⦃ out =>
      (OnSuccess out.1 fun phase => BuiltAt view state root phase out.2) ∧ frame state out.2 ⦄ :=
  build_root_controller_spec host view laws frames.controller.forBuild refl trans state root phase invalid

theorem build_root_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) (state : S) (root : Usize) (invalid : Error) :
    completion.build_root host state root .Build invalid ⦃ out =>
      OnSuccess out.1 fun phase => BuiltAt view state root phase out.2 ⦄ := by
  apply WP.spec_mono (build_root_framed_spec host view laws laws.trivialFrames
    (fun _ => trivial) (fun _ _ => trivial) state root .Build invalid)
  exact fun _ actual => actual.1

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
    if view.closed state source then
      after = .Copy source 0#usize (view.count state source) ∧ view.scheduleCopy state root next
    else after = before ∧ next = state
  | .Drain =>
    after = .Drain ∧ if view.rowWork state root = 0#usize then view.sealRoot state root next else next = state

/-- Observer callback frames can keep the exact selected controller
phase, and the drained frontier passed to the native seal. -/
structure ObserverFrames {S Error : Type} (host : RootCompletion S Error) (view : Effects S)
    (frame : S → S → Prop) (state : S) (root : Usize) (phase : RootPhase) : Prop where
  watch : ∀ instruction, host.watch state root instruction ⦃ out => frame state out.2 ⦄
  build : host.schedule_build state ⦃ out => frame state out.2 ⦄
  copy : host.schedule_copy state root ⦃ out => frame state out.2 ⦄
  sealRoot : phase = .Drain → view.rowWork state root = 0#usize →
    host.«seal» state root ⦃ out => frame state out.2 ⦄

theorem observe_root_exact_frame_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) {frame : S → S → Prop}
    (state : S) (root : Usize) (phase : RootPhase)
    (frames : ObserverFrames host view frame state root phase) (refl : frame state state) :
    completion.observe_root host state root phase ⦃ out =>
      (OnSuccess out.1 fun after => ObservedAt view state root phase after out.2) ∧ frame state out.2 ⦄ := by
  cases phase with
  | Build | Copy => exact (WP.spec_ok _).mpr ⟨⟨rfl, rfl⟩, refl⟩
  | Test source retained =>
    unfold completion.observe_root
    refine WP.spec_bind (laws.progress state source) ?_
    intro result exactResult
    cases result
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, refl]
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
        refine WP.spec_bind (WP.spec_and (laws.watch state root retained) (frames.watch retained)) ?_
        rintro ⟨result, next⟩ ⟨watched, moved⟩
        cases result
        case Err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, moved]
        simp only [OnSuccess] at watched
        change Std.bind _ _ ⦃ _ => _ ⦄
        rw [branch_ok, Std.bind_ok]
        rename_i exactSource
        exact (WP.spec_ok _).mpr ⟨by simp [OnSuccess, ObservedAt, closed, empty, watched], moved⟩
      · change (if _ then _ else _) ⦃ _ => _ ⦄
        rw [ite_eq_right empty]
        refine WP.spec_bind (WP.spec_and (laws.scheduleBuild state) (frames.build)) ?_
        rintro ⟨result, next⟩ ⟨queued, moved⟩
        cases result
        case Err =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, moved]
        simp only [OnSuccess] at queued
        change Std.bind _ _ ⦃ _ => _ ⦄
        rw [branch_ok, Std.bind_ok]
        exact (WP.spec_ok _).mpr ⟨by simp [OnSuccess, ObservedAt, closed, empty, queued], moved⟩
    · simp [closed, WP.spec_ok, OnSuccess, ObservedAt, refl]
  | Read source =>
    unfold completion.observe_root
    refine WP.spec_bind (laws.progress state source) ?_
    intro result exactResult
    cases result
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, refl]
    simp only [OnSuccess] at exactResult
    change Std.bind _ _ ⦃ _ => _ ⦄
    rw [branch_ok, Std.bind_ok]
    rename_i progress
    change progress = _ at exactResult
    subst progress
    by_cases closed : view.closed state source = true
    · change (if _ then _ else _) ⦃ _ => _ ⦄
      rw [ite_eq_left closed]
      refine WP.spec_bind (WP.spec_and (laws.scheduleCopy state root) (frames.copy)) ?_
      rintro ⟨result, next⟩ ⟨queued, moved⟩
      cases result
      case Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, moved]
      simp only [OnSuccess] at queued
      change Std.bind _ _ ⦃ _ => _ ⦄
      rw [branch_ok, Std.bind_ok]
      exact (WP.spec_ok _).mpr ⟨by simp [OnSuccess, ObservedAt, closed, queued], moved⟩
    · simp [closed, WP.spec_ok, OnSuccess, ObservedAt, refl]
  | Drain =>
    unfold completion.observe_root
    apply WP.spec_bind (laws.rows state root)
    intro amount exactAmount
    subst amount
    by_cases drained : view.rowWork state root = 0#usize
    · change (if _ then _ else _) ⦃ _ => _ ⦄
      rw [ite_eq_left drained]
      refine WP.spec_bind (WP.spec_and (laws.sealRoot state root) (frames.sealRoot rfl drained)) ?_
      rintro ⟨result, next⟩ ⟨sealed, moved⟩
      cases result
      case Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, moved]
      simp only [OnSuccess] at sealed
      change Std.bind _ _ ⦃ _ => _ ⦄
      rw [branch_ok, Std.bind_ok]
      exact (WP.spec_ok _).mpr ⟨by simp [OnSuccess, ObservedAt, drained, sealed], moved⟩
    · simp [drained, WP.spec_ok, OnSuccess, ObservedAt, refl]

theorem observe_root_controller_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) {frame : S → S → Prop}
    (frames : ControllerFrames host frame) (refl : ∀ state, frame state state) (state : S) (root : Usize) (phase : RootPhase) :
    completion.observe_root host state root phase ⦃ out =>
      (OnSuccess out.1 fun after => ObservedAt view state root phase after out.2) ∧ frame state out.2 ⦄ :=
  observe_root_exact_frame_spec host view laws state root phase
    ⟨frames.watch state root, frames.build state, frames.copy state root, fun _ _ => frames.sealRoot state root⟩ (refl state)

theorem observe_root_framed_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) {frame : S → S → Prop}
    (frames : Frames host frame) (refl : ∀ state, frame state state)
    (state : S) (root : Usize) (phase : RootPhase) :
    completion.observe_root host state root phase ⦃ out =>
      (OnSuccess out.1 fun after => ObservedAt view state root phase after out.2) ∧ frame state out.2 ⦄ :=
  observe_root_controller_spec host view laws frames.controller refl state root phase

theorem observe_root_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) (state : S) (root : Usize) (phase : RootPhase) :
    completion.observe_root host state root phase ⦃ out =>
      OnSuccess out.1 fun after => ObservedAt view state root phase after out.2 ⦄ := by
  apply WP.spec_mono (observe_root_framed_spec host view laws laws.trivialFrames
    (fun _ => trivial) state root phase)
  exact fun _ actual => actual.1

def CopiedAt {S : Type} (view : Effects S) (state : S) (root source index limit : Usize)
    (phase : RootPhase) (next : S) : Prop :=
  if index.val < limit.val then
    ∃ published, view.publish state root source index published ∧
      if index.val + 1 < limit.val then
        ∃ resume, resume.val = index.val + 1 ∧ phase = .Copy source resume limit ∧
          view.scheduleCopy published root next
      else phase = .Drain ∧ next = published
  else phase = .Drain ∧ next = state

/-- A copy credit only publishes the selected row and schedules its
optional continuation. These are its only mutating callbacks. -/
structure CopyFrames {S Error : Type} (host : RootCompletion S Error) (frame : S → S → Prop) : Prop where
  publish : ∀ state root source index, host.publish_from state root source index ⦃ out => frame state out.2 ⦄
  copy : ∀ state root, host.schedule_copy state root ⦃ out => frame state out.2 ⦄

theorem copy_root_callbacks_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) {frame : S → S → Prop}
    (frames : CopyFrames host frame) (refl : ∀ state, frame state state) (trans : ∀ {before mid after}, frame before mid → frame mid after → frame before after) (state : S)
    (root : Usize) (phase : RootPhase) (invalid : Error) :
    completion.copy_root host state root phase invalid ⦃ out =>
      (match phase with
      | .Copy source index limit => OnSuccess out.1 fun phase => CopiedAt view state root source index limit phase out.2
      | _ => out.1 = .Err invalid) ∧ frame state out.2 ⦄ := by
  cases phase <;> try exact (WP.spec_ok _).mpr ⟨rfl, refl state⟩
  rename_i source index limit
  unfold completion.copy_root
  apply WP.spec_bind (RuntimeAgenda.consume_cursor_spec index limit)
  intro cursor exactCursor
  cases cursor with
  | none =>
    have exhausted : ¬ index.val < limit.val := by omega
    exact (WP.spec_ok _).mpr (by simp [OnSuccess, CopiedAt, exhausted, refl state])
  | some cursor =>
    obtain ⟨atRow, sameRow, nextAt, hasMore⟩ := exactCursor
    simp only [sameRow]
    refine WP.spec_bind (WP.spec_and (laws.publish state root source index) (frames.publish state root source index)) ?_
    rintro ⟨result, published⟩ ⟨publishedRow, publishedFrame⟩
    cases result
    case Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, publishedFrame]
    simp only [OnSuccess] at publishedRow
    change Std.bind _ _ ⦃ _ => _ ⦄
    rw [branch_ok, Std.bind_ok]
    by_cases more : cursor.more = true
    · change (if _ then _ else _) ⦃ _ => _ ⦄
      rw [ite_eq_left more]
      refine WP.spec_bind (WP.spec_and (laws.scheduleCopy published root) (frames.copy published root)) ?_
      rintro ⟨result, next⟩ ⟨queued, queuedFrame⟩
      cases result
      case Err =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, OnSuccess, trans publishedFrame queuedFrame]
      simp only [OnSuccess] at queued
      change Std.bind _ _ ⦃ _ => _ ⦄
      rw [branch_ok, Std.bind_ok]
      apply (WP.spec_ok _).mpr
      simp only [OnSuccess, CopiedAt, atRow, hasMore.mp more, ↓reduceIte]
      exact ⟨⟨published, publishedRow, cursor.next, nextAt, rfl, queued⟩, trans publishedFrame queuedFrame⟩
    · change (if _ then _ else _) ⦃ _ => _ ⦄
      rw [ite_eq_right more]
      apply (WP.spec_ok _).mpr
      simp only [OnSuccess, CopiedAt, atRow, mt hasMore.mpr more, ↓reduceIte]
      exact ⟨⟨published, publishedRow, by simp⟩, publishedFrame⟩

theorem copy_root_framed_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) {frame : S → S → Prop}
    (frames : Frames host frame) (refl : ∀ state, frame state state) (trans : ∀ {before mid after}, frame before mid → frame mid after → frame before after) (state : S)
    (root : Usize) (phase : RootPhase) (invalid : Error) :
    completion.copy_root host state root phase invalid ⦃ out =>
      (match phase with
      | .Copy source index limit => OnSuccess out.1 fun phase => CopiedAt view state root source index limit phase out.2
      | _ => out.1 = .Err invalid) ∧ frame state out.2 ⦄ :=
  copy_root_callbacks_spec host view laws ⟨frames.publish, frames.copy⟩ refl trans state root phase invalid

theorem copy_root_spec {S Error : Type} (host : RootCompletion S Error)
    (view : Effects S) (laws : Realizes host view) (state : S)
    (root source index limit : Usize) (invalid : Error) :
    completion.copy_root host state root (.Copy source index limit) invalid ⦃ out =>
      OnSuccess out.1 fun phase => CopiedAt view state root source index limit phase out.2 ⦄ := by
  apply WP.spec_mono (copy_root_framed_spec host view laws laws.trivialFrames
    (fun _ => trivial) (fun _ _ => trivial) state root (.Copy source index limit) invalid)
  exact fun _ actual => actual.1

theorem owns_publication_spec (phase : RootPhase) :
    completion.RootPhase.owns_publication phase ⦃ owns => owns = true ↔
      (∃ source index limit, phase = .Copy source index limit) ∨ phase = .Drain ⦄ := by
  cases phase <;> simp [completion.RootPhase.owns_publication, WP.spec_ok]

end RwLogVerified.RuntimeRootCompletion
