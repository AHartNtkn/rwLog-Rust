import RwLogVerified.RuntimeRowArena
import RwLogVerified.Runtime.Sorts.Projection
import RwlogAgenda.Types

/-! Connect the Engine's captured reduction input and successful native
step to the meaning of the row offered for publication. -/

namespace RwLogVerified.RuntimeReductionMeaning

open Aeneas Aeneas.Std Result RwLog
open Aeneas.Std.alloc.vec (Vec)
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

section Continuation

open Runtime.Sorts.Filter (Probe ProbeAt ScanAt CheckedRowAt)
open Runtime.Sorts.Projection (CheckHandoff projectionHandoff)
open RwLogAnswers (PrefixAt)

variable (readout : Readout host ports)

noncomputable def Readout.termAt (names : Nat → Sym) (state : S) (row : NativeAnswer) (guard : Usize) : Pat :=
  decode (readout.arena state) names row.width.val (localView guard)

noncomputable def Readout.columnAt (names : Nat → Sym) (state : S) (row : NativeAnswer) : List Column :=
  (inputRow row (decode (readout.arena state) names row.width.val)).columns

/-- Field readbacks from the Engine wrapper around the shared native reducer.
The poll port includes both the reducer's stored constraint job and the host's
mutable ground-state cache. -/
structure Readout.NativeTransfer (initial : NativeAnswer → Job) : Prop where
  initialRaw : ∀ row, readout.raw (initial row) = row
  initialPhase : ∀ row, readout.phase (initial row) = .Check ⟨0#usize, 0#usize⟩
  pending : ∀ before job next stepped,
    host.step_reduction before job = .ok (.Ok (.Pending next), stepped) →
    ∃ retained nextPoll,
      reduction.step ports.buffer ports.convert ports.poller ports.storage ports.initial ports.decoder
        (readout.phase job) (readout.raw job).constraints (readout.poll before job) (readout.decoder before)
        ((readout.raw job).width, (readout.raw job).visible_width) (readout.members before, readout.states before) =
        .ok (.Ok (.Pending (readout.phase next)), retained, nextPoll) ∧
      readout.raw next = {readout.raw job with constraints := retained} ∧ readout.poll stepped next = nextPoll
  arenaStep : ∀ before job outcome after, host.step_reduction before job = .ok (outcome, after) →
    PrefixAt (readout.arena before) (readout.arena after)

/-- Per-phase callbacks of the guard and hidden-sort model. These describe
its local cursor operations, independently of the source table or assignment. -/
structure Readout.CursorPorts (initial : NativeAnswer → Job) (sorts : Sorts) (names : Nat → Sym) where
  probe : ∀ state original, Probe ports.poller sorts (readout.termAt names state original)
  initialIdle : ∀ state original, (probe state original).idle (readout.poll state (initial original))
  Frame : S → S → Prop
  stepFrame : ∀ before job outcome after, host.step_reduction before job = .ok (outcome, after) → Frame before after
  pollCarry : ∀ {before after job original cursor guards},
    Frame before after → ProbeAt (probe before original) (readout.poll before job) cursor guards →
    ProbeAt (probe after original) (readout.poll after job) cursor guards
  pollReturned : ∀ {before after job original cursor guards returned},
    Frame before after → readout.poll after job = returned →
    ProbeAt (probe before original) returned cursor guards →
    ProbeAt (probe after original) (readout.poll after job) cursor guards
  projecting : S → NativeAnswer → Vec Usize → projection.Projection Index → Prop
  openProject : ∀ {state original guards index project}, ports.empty index →
    projection.begin index = .ok project → projecting state original guards project
  projectCarry : ∀ {before after original guards cursor},
    Frame before after → (∀ id ∈ guards.val, readout.termAt names before original id = readout.termAt names after original id) →
    projecting before original guards cursor → projecting after original guards cursor
  projectStep : ∀ {state original guards cursor}, projecting state original guards cursor →
    projection.step ports.storage ports.decoder cursor (readout.decoder state) guards.deref
      original.width original.visible_width (readout.members state) (readout.states state) ⦃ out =>
      ProjectReadyAt sorts (readout.termAt names state original) (readout.columnAt names state original)
        guards.val original.visible_width.val out ∧
      (out.1 = .Ok .Pending → projecting state original guards out.2) ⦄

variable {readout} {initial : NativeAnswer → Job} {sorts : Sorts} {names : Nat → Sym}

/-- The original candidate is retained while the live reducer advances its
scan or projection cursor. The header is unchanged until a ready row. -/
structure Readout.CandidateAt (logic : readout.CursorPorts (initial := initial) sorts names)
    (state : S) (job : Job) (original : NativeAnswer) : Prop where
  header : readout.raw job = {original with constraints := (readout.raw job).constraints}
  captured : Captured (readout.arena state) names original
  columns : ColumnsScoped (readout.arena state) names (nativeRecorded original)
  fits : original.visible_width.val ≤ original.width.val
  check : ∀ cursor, readout.phase job = .Check cursor →
    ScanAt sorts (readout.termAt names state original) original.constraints.val cursor (readout.raw job).constraints.val ∧
    ProbeAt (logic.probe state original) (readout.poll state job) cursor (readout.raw job).constraints.val
  compacted : ∀ cursor, readout.phase job = .Project cursor →
    CompactedAt sorts (readout.termAt names state original) (readout.columnAt names state original)
      original.constraints.val (readout.raw job).constraints.val
  project : ∀ cursor, readout.phase job = .Project cursor →
    logic.projecting state original (readout.raw job).constraints cursor

variable {logic : readout.CursorPorts (initial := initial) sorts names}

private theorem termAt_carry {before after : S} {row : NativeAnswer}
    (captured : Captured (readout.arena before) names row)
    (arena : PrefixAt (readout.arena before) (readout.arena after)) {guard : Usize}
    (seen : RuntimeRowArena.InRow row guard) :
    readout.termAt names before row guard = readout.termAt names after row guard := by
  obtain ⟨_, stored⟩ := captured guard seen
  exact (RuntimeRowArena.decode_eq stored).trans
    (RuntimeRowArena.decode_eq (RwLogAnswers.TermAt.stable arena stored)).symm

private theorem columns_carry {before after : S} {row : NativeAnswer}
    (captured : Captured (readout.arena before) names row)
    (arena : PrefixAt (readout.arena before) (readout.arena after)) :
    readout.columnAt names before row = readout.columnAt names after row := by
  exact congrArg Row.columns (captured.decode_stable arena _ _ le_rfl le_rfl
    (UScalar.hBounds row.width).le (UScalar.hBounds row.width).le)

private theorem compacted_carry {before after : S} {row : NativeAnswer} {guards : List Usize}
    (captured : Captured (readout.arena before) names row)
    (arena : PrefixAt (readout.arena before) (readout.arena after))
    (compact : CompactedAt sorts (readout.termAt names before row) (readout.columnAt names before row)
      row.constraints.val guards) :
    CompactedAt sorts (readout.termAt names after row) (readout.columnAt names after row) row.constraints.val guards := by
  have terms : ∀ id ∈ row.constraints.val,
      readout.termAt names before row id = readout.termAt names after row id := fun id hit =>
    termAt_carry captured arena (.inr hit)
  have left := List.map_congr_left (fun id hit => terms id (compact.1.subset hit) :
    ∀ id ∈ guards, readout.termAt names before row id = readout.termAt names after row id)
  have right := List.map_congr_left terms
  refine ⟨compact.1, ?_⟩
  rw [← columns_carry captured arena, ← left, ← right]
  exact compact.2

private theorem scan_carry {before after : S} {row : NativeAnswer} {guards : List Usize} {cursor : filter.Cursor}
    (captured : Captured (readout.arena before) names row)
    (arena : PrefixAt (readout.arena before) (readout.arena after))
    (scan : ScanAt sorts (readout.termAt names before row) row.constraints.val cursor guards) :
    ScanAt sorts (readout.termAt names after row) row.constraints.val cursor guards := by
  have same (id : Usize) (member : id ∈ row.constraints.val) := termAt_carry captured arena (.inr member)
  have holds (selected : List Usize) (subset : selected ⊆ row.constraints.val) (subst) :
      Runtime.Sorts.Filter.Holds sorts (readout.termAt names before row) subst selected ↔
        Runtime.Sorts.Filter.Holds sorts (readout.termAt names after row) subst selected := by
    unfold Runtime.Sorts.Filter.Holds
    exact forall_congr' fun id => forall_congr' fun hit => by rw [same id (subset hit)]
  have originalSubset : row.constraints.val.take cursor.next.val ⊆ row.constraints.val := List.take_subset _ _
  refine ⟨scan.kept_le, scan.read_le, scan.length_eq, scan.unread, ?_, scan.retained_order⟩
  intro subst
  exact (holds _ (fun _ hit => originalSubset (scan.retained_order.subset hit)) subst).symm.trans
    ((scan.prefix_exact subst).trans (holds _ originalSubset subst))

theorem Readout.CandidateAt.initialize (logic : readout.CursorPorts (initial := initial) sorts names)
    (native : readout.NativeTransfer initial) {state : S} {row : NativeAnswer}
    (captured : Captured (readout.arena state) names row)
    (columns : ColumnsScoped (readout.arena state) names (nativeRecorded row))
    (fits : row.visible_width.val ≤ row.width.val) :
    readout.CandidateAt logic state (initial row) row := by
  have raw := native.initialRaw row
  have phase := native.initialPhase row
  refine ⟨by rw [raw], captured, columns, fits, ?_, ?_, ?_⟩
  · intro cursor selected
    rw [phase] at selected
    obtain rfl := reduction.ReductionPhase.Check.inj selected
    rw [raw]
    exact ⟨Runtime.Sorts.Filter.begin_exact sorts _ _, .inl (logic.initialIdle state row)⟩
  · intro cursor selected
    rw [phase] at selected
    contradiction
  · intro cursor selected
    rw [phase] at selected
    contradiction

theorem Readout.CandidateAt.carry {before after : S} {job : Job} {row : NativeAnswer}
    (candidate : readout.CandidateAt logic before job row)
    (arena : PrefixAt (readout.arena before) (readout.arena after)) (frame : logic.Frame before after) :
    readout.CandidateAt logic after job row := by
  refine ⟨candidate.header, candidate.captured.retained arena, ?_, candidate.fits, ?_, ?_, ?_⟩
  · intro slot id member
    obtain ⟨term, read⟩ := candidate.columns slot id member
    exact ⟨term, RwLogAnswers.TermAt.stable arena read⟩
  · intro cursor selected
    obtain ⟨scan, active⟩ := candidate.check cursor selected
    exact ⟨scan_carry candidate.captured arena scan, logic.pollCarry frame active⟩
  · intro cursor selected
    exact compacted_carry candidate.captured arena (candidate.compacted cursor selected)
  · intro cursor selected
    have compact := candidate.compacted cursor selected
    exact logic.projectCarry frame (fun id hit => termAt_carry candidate.captured arena (.inr (compact.1.subset hit)))
      (candidate.project cursor selected)

theorem Readout.CandidateAt.represented {state : S} {job : Job} {row : NativeAnswer}
    (candidate : readout.CandidateAt logic state job row) : readout.Represented sorts names state job row := by
  refine ⟨candidate.header, candidate.captured, candidate.columns, candidate.fits, ?_, candidate.compacted, ?_⟩
  · intro cursor selected
    exact ⟨logic.probe state row, candidate.check cursor selected⟩
  · intro cursor selected
    exact WP.spec_mono (logic.projectStep (candidate.project cursor selected)) (fun _ => And.left)

theorem Readout.CandidateAt.ready_some_exact {before after : S} {job : Job} {row result : NativeAnswer}
    (candidate : readout.CandidateAt logic before job row)
    (actual : host.step_reduction before job = .ok (.Ok (.Ready (some result)), after)) :
    Captured (readout.arena before) names result ∧ ∀ σ,
      meaning sorts.interp (readout.arena before) names result σ ↔
        meaning sorts.interp (readout.arena before) names row σ :=
  readout.ready_some_exact candidate.represented actual

/-- A published reduction can be read after the host and its caller append
new terms. Neither the ready row nor its original candidate changes meaning. -/
theorem Readout.CandidateAt.ready_retained_exact {before stepped after : S}
    {job : Job} {row result : NativeAnswer}
    (candidate : readout.CandidateAt logic before job row) (native : readout.NativeTransfer initial)
    (actual : host.step_reduction before job = .ok (.Ok (.Ready (some result)), stepped))
    (frame : PrefixAt (readout.arena stepped) (readout.arena after)) :
    Captured (readout.arena after) names result ∧ ∀ σ,
      meaning sorts.interp (readout.arena after) names result σ ↔
        meaning sorts.interp (readout.arena after) names row σ := by
  obtain ⟨captured, correct⟩ := candidate.ready_some_exact actual
  have kept := (native.arenaStep before job _ stepped actual).trans frame
  have originalAt := candidate.captured.decode_stable kept _ _ le_rfl le_rfl
    (UScalar.hBounds row.width).le (UScalar.hBounds row.width).le
  have outputAt := captured.decode_stable kept _ _ le_rfl le_rfl
    (UScalar.hBounds result.width).le (UScalar.hBounds result.width).le
  refine ⟨captured.retained kept, fun σ => ?_⟩
  unfold meaning
  rw [← originalAt, ← outputAt]
  exact correct σ

/-- The actual pending branch returns a new local cursor and its guard
buffer. The original candidate travels with that native return. -/
theorem Readout.CandidateAt.pending {before stepped : S} {job next : Job} {row : NativeAnswer}
    (candidate : readout.CandidateAt logic before job row) (native : readout.NativeTransfer initial)
    (actual : host.step_reduction before job = .ok (.Ok (.Pending next), stepped)) :
    readout.CandidateAt logic stepped next row := by
  let term := readout.termAt names before row
  let columns := readout.columnAt names before row
  let checkModel := fun out => ∃ cursor, readout.phase job = .Check cursor ∧
    CheckedRowAt (logic.probe before row) row.constraints.val cursor (readout.poll before job)
      columns row.width row.visible_width out
  let projectModel := fun out => ProjectReadyAt sorts term columns
      (readout.raw job).constraints.val row.visible_width.val out ∧
    (out.1 = .Ok .Pending → logic.projecting before row (readout.raw job).constraints out.2)
  have check (cursor : filter.Cursor) (phase : readout.phase job = .Check cursor) :
      filter.check_row ports.buffer ports.poller cursor (readout.raw job).constraints (readout.poll before job)
        row.width row.visible_width ⦃ checkModel ⦄ := by
    obtain ⟨scan, active⟩ := candidate.check cursor phase
    exact WP.spec_mono (Runtime.Sorts.Filter.check_row_spec ports.buffer ports.trim ports.poller sorts term
      (logic.probe before row) row.constraints.val cursor (readout.raw job).constraints (readout.poll before job)
      columns row.width row.visible_width scan active) (fun _ receipt => ⟨cursor, phase, receipt⟩)
  have project (cursor : projection.Projection Index) (phase : readout.phase job = .Project cursor) :
      projection.step ports.storage ports.decoder cursor (readout.decoder before) (readout.raw job).constraints.deref
        row.width row.visible_width (readout.members before) (readout.states before) ⦃ projectModel ⦄ :=
    logic.projectStep (candidate.project cursor phase)
  obtain ⟨retained, nextPoll, called, nextRow, storedPoll⟩ := native.pending before job next stepped actual
  have width : (readout.raw job).width = row.width := by rw [candidate.header]
  have visible : (readout.raw job).visible_width = row.visible_width := by rw [candidate.header]
  rw [width, visible] at called
  have keptArena := native.arenaStep before job _ stepped actual
  have steppedFrame := logic.stepFrame before job _ stepped actual
  have stored : (readout.raw next).constraints = retained := by rw [nextRow]
  have header : readout.raw next = {row with constraints := (readout.raw next).constraints} := by
    rw [stored, nextRow, candidate.header]
  have run (selected : reduction.ReductionPhase Index) (phase : readout.phase job = selected) :=
    Runtime.Sorts.Projection.reduction_step_spec ports.buffer ports.convert ports.poller ports.storage
      ports.initial ports.decoder selected (readout.raw job).constraints (readout.poll before job)
      (readout.decoder before) row.width row.visible_width (readout.members before) (readout.states before)
      checkModel projectModel ports.empty (fun cursor same => check cursor (phase.trans same))
      (fun cursor same => project cursor (phase.trans same)) ports.fresh ports.convertError
  have compactProject {guards : Vec Usize} {cursor}
      (compact : CompactedAt sorts term columns row.constraints.val guards.val)
      (active : logic.projecting before row guards cursor) :
      CompactedAt sorts (readout.termAt names stepped row) (readout.columnAt names stepped row)
        row.constraints.val guards.val ∧ logic.projecting stepped row guards cursor :=
    ⟨compacted_carry candidate.captured keptArena compact,
      logic.projectCarry steppedFrame (fun id hit => termAt_carry candidate.captured keptArena (.inr (compact.1.subset hit))) active⟩
  have phaseFacts :
      (match readout.phase next with
      | .Check cursor =>
        ScanAt sorts (readout.termAt names stepped row) row.constraints.val cursor retained.val ∧
          ProbeAt (logic.probe stepped row) (readout.poll stepped next) cursor retained.val
      | .Project cursor =>
        CompactedAt sorts (readout.termAt names stepped row) (readout.columnAt names stepped row)
          row.constraints.val retained.val ∧ logic.projecting stepped row retained cursor) := by
    cases phase : readout.phase job with
    | Check cursor =>
      have proof := run (.Check cursor) phase
      rw [phase] at called
      rw [called, WP.spec_ok] at proof
      obtain ⟨status, checkedCursor, ⟨initialCursor, originalPhase, checked⟩, handoff⟩ :=
        proof (.Pending (readout.phase next)) rfl
      cases status with
      | Pending =>
        have nextPhase := reduction.ReductionProgress.Pending.inj handoff
        rw [nextPhase]
        exact ⟨scan_carry candidate.captured keptArena checked.1, logic.pollReturned steppedFrame storedPoll checked.2.1⟩
      | Project =>
        obtain ⟨index, project, empty, began, backed⟩ := handoff
        have nextPhase := reduction.ReductionProgress.Pending.inj backed
        rw [nextPhase]
        exact compactProject checked.2.2 (logic.openProject empty began)
      | Refuted | Retain | Visible => cases handoff
    | Project cursor =>
      have proof := run (.Project cursor) phase
      rw [phase] at called
      rw [called, WP.spec_ok] at proof
      obtain ⟨status, projected, observed, unchanged, _, handoff⟩ := proof (.Pending (readout.phase next)) rfl
      cases status with
      | Pending =>
        have nextPhase := reduction.ReductionProgress.Pending.inj handoff
        rw [nextPhase, unchanged]
        exact compactProject (candidate.compacted cursor phase) (observed.2 rfl)
      | Empty | KeepOriginal | Projected => cases handoff
  refine ⟨header, candidate.captured.retained keptArena, ?_, candidate.fits, ?_, ?_, ?_⟩
  · intro slot id member
    obtain ⟨value, read⟩ := candidate.columns slot id member
    exact ⟨value, RwLogAnswers.TermAt.stable keptArena read⟩
  · intro cursor selected
    rw [selected] at phaseFacts
    simpa only [stored] using phaseFacts
  · intro cursor selected
    rw [selected] at phaseFacts
    simpa only [stored] using phaseFacts.1
  · intro cursor selected
    rw [selected] at phaseFacts
    simpa only [stored] using phaseFacts.2

end Continuation

end RwLogVerified.RuntimeReductionMeaning
