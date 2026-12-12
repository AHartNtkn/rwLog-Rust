import RwLogVerified.RuntimeRowArena
import RwLogVerified.Runtime.Sorts.Projection
import RwlogAgenda.Types

/-! Connect the Engine's captured reduction input and successful native
step to the meaning of the row offered for publication. -/

namespace RwLogVerified.RuntimeReductionMeaning

open Aeneas Aeneas.Std Result RwLog
open alloc.vec (Vec)
open RuntimeRowArena (Captured decode meaning)
open Runtime.Term (Node)
open Runtime.Sorts.Filter (CompactedAt)
open RwLogAnswers (Column Row)
open RwLogAnswers.ScopeAssembly (inputRow localView)
open RwLogAnswers.RowReadback (ColumnsScoped nativeRecorded)
open RwLogAnswers.JoinAssembly (NativeAnswer)
open rwlog_sorts

/-- Ports of the extracted reducer. The filter and projection proof
contexts supply their own invariants at each resumable phase. -/
structure Ports (Buffer Poll PollError Index Decoder : Type) where
  buffer : filter.GuardBuffer Buffer
  poller : filter.GuardPoll Poll PollError
  storage : grouping.GroupIndex Index
  initial : core.default.Default Index
  decoder : projection.UnaryGuard Decoder
  convert : core.convert.From PollError grouping.GroupingError
  trim : ∀ guards kept, buffer.truncate guards kept ⦃ after => after.val = guards.val.take kept.val ⦄
  empty : Index → Prop
  fresh : initial.default ⦃ empty ⦄
  convertError : ∀ error, convert.from error ⦃ _ => True ⦄

/-- The Engine uses the reducer's retained guard buffer verbatim for
Retain and uses the extracted width update for Visible. -/
def ReturnedRow {Index : Type} (raw : NativeAnswer) (progress : reduction.ReductionProgress Index)
    (retained : Vec Usize) (row : NativeAnswer) : Prop :=
  match progress with
  | .Retain => row = {raw with constraints := retained}
  | .Visible guards => rwlog_answers.Answer.project_visible {raw with constraints := retained} guards = .ok row
  | _ => False

structure Readout {S Job Error Buffer Poll PollError Index Decoder : Type}
    (host : rwlog_agenda.reduction.ReductionHost S Job NativeAnswer Error)
    (ports : Ports Buffer Poll PollError Index Decoder) where
  arena : S → Slice Node
  raw : Job → NativeAnswer
  phase : Job → reduction.ReductionPhase Index
  poll : S → Job → Poll
  decoder : S → Decoder
  members : S → Slice (Vec Bool)
  states : S → Usize
  ready : ∀ before job result stepped,
    host.step_reduction before job = .ok (.Ok (.Ready (some result)), stepped) →
    ∃ progress retained nextPoll,
      reduction.step ports.buffer ports.convert ports.poller ports.storage ports.initial ports.decoder
        (phase job) (raw job).constraints (poll before job) (decoder before)
        ((raw job).width, (raw job).visible_width) (members before, states before) =
        .ok (.Ok progress, retained, nextPoll) ∧ ReturnedRow (raw job) progress retained result

private def CheckReadyAt {Poll PollError : Type} (sorts : Sorts) (termAt : Usize → Pat)
    (columns : List Column) (original : List Usize)
    (out : core.result.Result filter.CheckedRow PollError × filter.Cursor × Vec Usize × Poll) : Prop :=
  match out.1 with
  | .Ok .Retain => CompactedAt sorts termAt columns original out.2.2.1.val
  | .Ok .Visible => out.2.2.1.val = [] ∧ CompactedAt sorts termAt columns original out.2.2.1.val
  | _ => True

/-- The projected branch of the native mixed-projection theorem. Only
this branch can replace the current compacted rows' guard vector. -/
def ProjectReadyAt {Index : Type} (sorts : Sorts) (termAt : Usize → Pat) (columns : List Column)
    (guards : List Usize) (visible : Nat) (out : Runtime.Sorts.Projection.Answer × projection.Projection Index) : Prop :=
  match out.1 with
  | .Ok .Projected =>
    (∀ handle ∈ out.2.kept.val, handle ∈ guards ∧ ∀ slot ∈ (termAt handle).vars, slot < visible) ∧
    ∀ σ, (⟨columns, out.2.kept.val.map termAt⟩ : Row).Valid sorts σ ↔
      (⟨columns, guards.map termAt⟩ : Row).Valid sorts σ
  | _ => True

variable {S Job Error Buffer Poll PollError Index Decoder : Type}
  {host : rwlog_agenda.reduction.ReductionHost S Job NativeAnswer Error}
  {ports : Ports Buffer Poll PollError Index Decoder}

/-- The queued Check buffer can contain overwritten prefix cells.
The queued Project buffer has already been compacted. The guard-poll
and mixed-projection invariants account for these different states. -/
structure Readout.Represented (readout : Readout host ports) (sorts : Sorts) (names : Nat → Sym)
    (before : S) (job : Job) (original : NativeAnswer) : Prop where
  header : readout.raw job = {original with constraints := (readout.raw job).constraints}
  captured : Captured (readout.arena before) names original
  columns : ColumnsScoped (readout.arena before) names (nativeRecorded original)
  fits : original.visible_width.val ≤ original.width.val
  check : ∀ cursor, readout.phase job = .Check cursor →
    let termAt := fun id => decode (readout.arena before) names original.width.val (localView id)
    ∃ probe : Runtime.Sorts.Filter.Probe ports.poller sorts termAt,
      Runtime.Sorts.Filter.ScanAt sorts termAt original.constraints.val cursor (readout.raw job).constraints.val ∧
      Runtime.Sorts.Filter.ProbeAt probe (readout.poll before job) cursor (readout.raw job).constraints.val
  compacted : ∀ cursor, readout.phase job = .Project cursor →
    let termAt := fun id => decode (readout.arena before) names original.width.val (localView id)
    CompactedAt sorts termAt (inputRow original (decode (readout.arena before) names original.width.val)).columns
      original.constraints.val (readout.raw job).constraints.val
  project : ∀ cursor, readout.phase job = .Project cursor →
    let termAt := fun id => decode (readout.arena before) names original.width.val (localView id)
    projection.step ports.storage ports.decoder cursor (readout.decoder before)
      (readout.raw job).constraints.deref original.width original.visible_width (readout.members before)
      (readout.states before) ⦃ ProjectReadyAt sorts termAt
        (inputRow original (decode (readout.arena before) names original.width.val)).columns
        (readout.raw job).constraints.val original.visible_width.val ⦄

/-- Both native Ready branches keep the original candidate's denotation.
All output handles are captured at the width actually written by the
Engine, including when visible projection shrinks the row. -/
theorem Readout.ready_some_exact (readout : Readout host ports) {sorts : Sorts} {names : Nat → Sym}
    {before stepped : S} {job : Job} {original row : NativeAnswer}
    (represented : readout.Represented sorts names before job original)
    (actual : host.step_reduction before job = .ok (.Ok (.Ready (some row)), stepped)) :
    Captured (readout.arena before) names row ∧ ∀ σ,
      meaning sorts.interp (readout.arena before) names row σ ↔
        meaning sorts.interp (readout.arena before) names original σ := by
  let termAt := fun id => decode (readout.arena before) names original.width.val (localView id)
  let columns := (inputRow original (decode (readout.arena before) names original.width.val)).columns
  have check (cursor : filter.Cursor) (phase : readout.phase job = .Check cursor) :
      filter.check_row ports.buffer ports.poller cursor (readout.raw job).constraints
        (readout.poll before job) original.width original.visible_width ⦃
          CheckReadyAt sorts termAt columns original.constraints.val ⦄ := by
    obtain ⟨probe, scan, active⟩ := represented.check cursor phase
    apply WP.spec_mono (Runtime.Sorts.Filter.check_row_spec ports.buffer ports.trim ports.poller sorts
      termAt probe original.constraints.val cursor (readout.raw job).constraints (readout.poll before job)
      columns original.width original.visible_width scan active)
    rintro ⟨result, next, after, poll⟩ observed
    cases result with
    | Err _ => trivial
    | Ok checked =>
      cases checked with
      | Retain => exact observed.2
      | Visible => exact observed.2
      | _ => trivial
  obtain ⟨progress, retained, afterPoll, called, rowAt⟩ := readout.ready before job row stepped actual
  have width : (readout.raw job).width = original.width := by rw [represented.header]
  have visible : (readout.raw job).visible_width = original.visible_width := by rw [represented.header]
  rw [width, visible] at called
  rw [represented.header] at rowAt
  have run (phase : reduction.ReductionPhase Index) (same : readout.phase job = phase) :=
    Runtime.Sorts.Projection.reduction_step_spec ports.buffer ports.convert ports.poller ports.storage ports.initial
      ports.decoder phase (readout.raw job).constraints (readout.poll before job) (readout.decoder before)
      original.width original.visible_width (readout.members before) (readout.states before)
      (CheckReadyAt sorts termAt columns original.constraints.val)
      (ProjectReadyAt sorts termAt columns (readout.raw job).constraints.val original.visible_width.val) ports.empty
      (fun cursor selected => check cursor (same.trans selected))
      (fun cursor selected => represented.project cursor (same.trans selected)) ports.fresh ports.convertError
  have retain (same : progress = .Retain) (checked : CompactedAt sorts termAt columns original.constraints.val retained.val) :
      Captured (readout.arena before) names row ∧ ∀ σ,
        meaning sorts.interp (readout.arena before) names row σ ↔
          meaning sorts.interp (readout.arena before) names original σ := by
    rw [same] at rowAt
    change row = {original with constraints := retained} at rowAt
    rw [rowAt]
    exact RuntimeRowArena.compacted_guards_exact represented.captured retained sorts checked
  have projected (guards : Vec Usize) (same : progress = .Visible guards)
      (confined : ∀ handle ∈ guards.val, handle ∈ original.constraints.val ∧
        ∀ slot ∈ (termAt handle).vars, slot < original.visible_width.val)
      (exact : ∀ σ, (⟨columns, guards.val.map termAt⟩ : Row).Valid sorts σ ↔
        (inputRow original (decode (readout.arena before) names original.width.val)).Valid sorts σ) :
      Captured (readout.arena before) names row ∧ ∀ σ,
        meaning sorts.interp (readout.arena before) names row σ ↔
          meaning sorts.interp (readout.arena before) names original σ := by
    rw [same] at rowAt
    change rwlog_answers.Answer.project_visible original guards = .ok row at rowAt
    have ready := RuntimeRowArena.project_visible_exact represented.columns represented.fits represented.captured
      guards sorts confined exact
    rw [rowAt, WP.spec_ok] at ready
    exact ⟨ready.1, ready.2.2⟩
  cases phase : readout.phase job with
  | Check cursor =>
    have proof := run (.Check cursor) phase
    rw [phase] at called
    rw [called, WP.spec_ok] at proof
    obtain ⟨status, next, observed, handoff⟩ := proof progress rfl
    cases status with
    | Pending | Refuted =>
      have same := handoff
      dsimp only [Runtime.Sorts.Projection.CheckHandoff] at same
      rw [same] at rowAt
      exact rowAt.elim
    | Project =>
      obtain ⟨_, _, _, _, same⟩ := handoff
      rw [same] at rowAt
      exact rowAt.elim
    | Retain => exact retain handoff observed
    | Visible =>
      have ⟨empty, compact⟩ := (show retained.val = [] ∧
          CompactedAt sorts termAt columns original.constraints.val retained.val from observed)
      apply projected (Vec.new Usize) handoff
      · simp [Vec.new]
      · intro σ
        have same : (Vec.new Usize).val = retained.val := by simp [Vec.new, empty]
        rw [same]
        exact compact.2 σ
  | Project cursor =>
    have proof := run (.Project cursor) phase
    rw [phase] at called
    rw [called, WP.spec_ok] at proof
    obtain ⟨status, next, observed, clean, _, handoff⟩ := proof progress rfl
    have compact := represented.compacted cursor phase
    cases status with
    | Pending | Empty =>
      dsimp only [Runtime.Sorts.Projection.projectionHandoff] at handoff
      rw [handoff] at rowAt
      exact rowAt.elim
    | KeepOriginal =>
      apply retain handoff
      rw [clean]
      exact compact
    | Projected =>
      have kept := observed.1
      apply projected next.kept handoff
      · intro handle member
        have saved := kept handle member
        exact ⟨compact.1.subset saved.1, saved.2⟩
      · intro σ
        exact (observed.2 σ).trans (compact.2 σ)

end RwLogVerified.RuntimeReductionMeaning
