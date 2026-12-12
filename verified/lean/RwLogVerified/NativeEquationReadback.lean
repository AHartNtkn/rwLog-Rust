import RwLogVerified.NativeReifier
import RwLogVerified.NativeReadbackColumns
import RwlogNativeAnswers.Readback
import RwLogAnswers.JobReadback

/-! A completed equation row retains one readback witness for every input
column and only emits after the native cursor has consumed them all. -/

namespace RwLogVerified.NativeEquationReadback

open Aeneas Aeneas.Std Result rwlog_native_answers RwLogAnswers
open RwLog (Interp Pat Sym)
open NativeReifier (View Bank Store nodes bankView codes StateAt AdvanceAt)
open NativeReifier.Processing (StackAt)
open NativeReadbackColumns (sink)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

def activeOutput (readback : Readback) (arena : NativeEquation.Arena) : OutputRow :=
  { readback.output with reifier := { readback.output.reifier with store := { readback.output.reifier.store with arena } } }

def ColumnAt (store : Store) (bank : Bank) (original : Usize × View) (result : Usize × Usize) : Prop :=
  original.1 = result.1 ∧ Reifies (nodes store) (bankView bank) (codes store) (NativeMatcher.view original.2) result.2

structure CursorAt (terms : Terms) (cursor : readback.RowCursor) (row : OutputRow) (bank : Bank) : Prop where
  state : StateAt row.reifier.store bank
  frames : StackAt row.reifier.store bank row.reifier.pending.val
  current : cursor.column.val ≤ terms.columns.val.length
  inputNoGuards : terms.constraints.val = []
  outputNoGuards : row.row.constraints.val = []
  paired : List.Forall₂ (ColumnAt row.reifier.store bank)
    (terms.columns.val.take cursor.column.val) row.row.columns.val

private theorem paired_stable {before after : Store} {bank : Bank} {original : List (Usize × View)} {output : List (Usize × Usize)}
    (step : AdvanceAt before after bank) (paired : List.Forall₂ (ColumnAt before bank) original output) :
    List.Forall₂ (ColumnAt after bank) original output := by
  obtain ⟨added, extension⟩ := step.codesAppend
  induction paired with
  | nil => exact .nil
  | cons column _ prior =>
    refine .cons ⟨column.1, ?_⟩ prior
    rw [extension]
    exact column.2.stable step.stable added

structure ReifierReturn (before : OutputRow) (bank : Bank) (root : View)
    (result : core.result.Result (Option Usize) AnswerError) (after : OutputRow) : Prop where
  row : after.row = before.row
  seen : after.seen = before.seen
  state : ∀ emission, result = .Ok emission → AdvanceAt before.reifier.store after.reifier.store bank ∧
    StackAt after.reifier.store bank after.reifier.pending.val
  reified : ∀ handle, result = .Ok (some handle) → after.reifier.pending.val = [] ∧
    Reifies (nodes after.reifier.store) (bankView bank) (codes after.reifier.store) (NativeMatcher.view root) handle

private theorem reifier_output (row : OutputRow) (bank : Bank) (root : View) (state : StateAt row.reifier.store bank)
    (frames : StackAt row.reifier.store bank row.reifier.pending.val) (room : NativeReadbackArena.Room row.reifier.store.arena) :
    sink.reify row root ⦃ out => ReifierReturn row bank root out.1 out.2 ⦄ := by
  change OutputRow.Insts.Rwlog_answersReadbackRowSinkViewAnswer.reify row root ⦃ _ ⦄
  unfold OutputRow.Insts.Rwlog_answersReadbackRowSinkViewAnswer.reify Reifier.step
  simp only [Aeneas.Std.bind_assoc]
  refine WP.spec_bind (NativeReifier.Service.service_exact row.reifier.store bank root row.reifier.pending state frames room) ?_
  rintro ⟨result, pending, store⟩ exactStep
  simp
  exact ⟨rfl, rfl, exactStep.step, exactStep.exactTerm⟩

private theorem finish_payload (row : OutputRow) (bank : Bank) (valid : StateAt row.reifier.store bank) :
    sink.finish row ⦃ out => out.1.columns = row.row.columns ∧ out.1.constraints = row.row.constraints ∧
      out.1.width.val = (codes row.reifier.store).length ∧ out.2.reifier = row.reifier ⦄ := by
  change OutputRow.Insts.Rwlog_answersReadbackRowSinkViewAnswer.finish row ⦃ _ ⦄
  unfold OutputRow.Insts.Rwlog_answersReadbackRowSinkViewAnswer.finish std.collections.hash.map.HashMap.len
  split
  · simp [assemble.finish_row, Answer.unit, codes, NativeReadbackMap.Alpha.codes, Usize.ofNatCore_val_eq]
  · rename_i impossible
    exact (impossible valid.alpha.room).elim

structure Complete (terms : Terms) (row : Answer) (store : Store) (bank : Bank) : Prop where
  state : StateAt store bank
  width : row.width.val = (codes store).length
  inputNoGuards : terms.constraints.val = []
  outputNoGuards : row.constraints.val = []
  columns : List.Forall₂ (ColumnAt store bank) terms.columns.val row.columns.val

private def RowReturn (terms : Terms) (row : OutputRow) (bank : Bank)
    (out : core.result.Result (Option Answer) AnswerError × OutputRow × readback.RowCursor) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok none => AdvanceAt row.reifier.store out.2.1.reifier.store bank ∧ CursorAt terms out.2.2 out.2.1 bank
  | .Ok (some answer) => AdvanceAt row.reifier.store out.2.1.reifier.store bank ∧
      Complete terms answer out.2.1.reifier.store bank

private theorem next_prefix {terms : Terms} {cursor : readback.RowCursor} {item : Usize × View} {after : Usize}
    (read : terms.columns.val[cursor.column.val]? = some item) (tick : after.val = cursor.column.val + 1) :
    terms.columns.val.take after.val = terms.columns.val.take cursor.column.val ++ [item] := by
  obtain ⟨inside, had⟩ := List.getElem?_eq_some_iff.mp read
  rw [tick, List.take_succ_eq_append_getElem inside, had]

private theorem paired_append_one {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} {x : α} {y : β}
    (prefixAt : List.Forall₂ R xs ys) (last : R x y) : List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction prefixAt with
  | nil => exact .cons last .nil
  | cons proof _ ih => exact .cons proof ih

/-- The actual equation row service either pauses with the checked prefix,
appends the selected readback, or emits the complete exact raw-column row. -/
theorem service_row_exact (terms : Terms) (cursor : readback.RowCursor) (row : OutputRow) (bank : Bank)
    (before : CursorAt terms cursor row bank) (room : NativeReadbackArena.Room row.reifier.store.arena) :
    readback.service_row NativeReifier.Processing.copy sink row terms.columns.deref terms.constraints.deref cursor ⦃
      RowReturn terms row bank ⦄ := by
  unfold readback.service_row
  refine WP.spec_bind (NativeReadbackColumns.next_column terms cursor before.inputNoGuards) ?_
  intro root selected
  cases selected with
  | «end» done =>
    have noMore : cursor.column.val = terms.columns.val.length :=
      Nat.le_antisymm before.current (List.getElem?_eq_none_iff.mp done)
    step with finish_payload row bank before.state as ⟨answer, tail, columns, guards, width, stored⟩
    have checkColumns := before.paired
    rw [noMore, List.take_length, ← columns] at checkColumns
    change AdvanceAt row.reifier.store tail.reifier.store bank ∧ Complete terms answer tail.reifier.store bank
    rw [stored]
    exact ⟨NativeReifier.stayed row.reifier.store bank before.state,
      ⟨before.state, width, before.inputNoGuards, guards ▸ before.outputNoGuards, checkColumns⟩⟩
  | column slot key index stored tick =>
    step with reifier_output row bank key before.state before.frames room as ⟨result, resolved, decoded⟩
    cases result with
    | Err reason =>
      simp [RowReturn]
    | Ok selected =>
      have ⟨semantic, validFrames⟩ := decoded.state selected rfl
      have prev := paired_stable semantic before.paired
      cases selected with
      | none =>
        simp
        change AdvanceAt row.reifier.store resolved.reifier.store bank ∧ CursorAt terms cursor resolved bank
        refine ⟨semantic, ⟨semantic.state, validFrames, before.current, before.inputNoGuards, ?_, ?_⟩⟩
        · rw [decoded.row]
          exact before.outputNoGuards
        · rw [decoded.row]
          exact prev
      | some handle =>
        have now := (decoded.reified handle rfl).2
        simp
        step with NativeReadbackColumns.write_column resolved slot handle semantic.state.alpha.room as ⟨written, after, fields⟩
        cases written with
        | Err reason =>
          simp [RowReturn]
        | Ok _ =>
          simp
          change AdvanceAt row.reifier.store after.reifier.store bank ∧ CursorAt terms { cursor with column := index } after bank
          have writable : index.val ≤ terms.columns.val.length := by
            have inBounds := (List.getElem?_eq_some_iff.mp stored).1
            omega
          have newColumns : List.Forall₂ (ColumnAt resolved.reifier.store bank)
              (terms.columns.val.take index.val) after.row.columns.val := by
            rw [next_prefix stored tick, fields.fields, decoded.row]
            exact paired_append_one prev ⟨rfl, now⟩
          refine ⟨fields.reifier.symm ▸ semantic, ⟨fields.reifier.symm ▸ semantic.state, fields.reifier.symm ▸ validFrames,
            writable, before.inputNoGuards, ?_, ?_⟩⟩
          · rw [fields.constraints, decoded.row]
            exact before.outputNoGuards
          · rw [fields.reifier]
            exact newColumns

private def ReadbackReturn (before : Readback) (arena : NativeEquation.Arena) (bank : Bank)
    (out : core.result.Result (Option Answer) AnswerError × Readback × NativeEquation.Arena) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok none => out.2.1.terms = before.terms ∧ PrefixAt (NativeObservation.termSlice arena) (NativeObservation.termSlice out.2.2) ∧
      CursorAt before.terms out.2.1.cursor (activeOutput out.2.1 out.2.2) bank
  | .Ok (some answer) => PrefixAt (NativeObservation.termSlice arena) (NativeObservation.termSlice out.2.2) ∧
      Complete before.terms answer (activeOutput out.2.1 out.2.2).reifier.store bank

/-- The production row callback preserves its real caller arena across a
pause and returns the completed column relation in the updated arena. -/
theorem readback_step_exact (before : Readback) (arena : NativeEquation.Arena) (bank : Bank)
    (state : CursorAt before.terms before.cursor (activeOutput before arena) bank)
    (room : NativeReadbackArena.Room arena) : Readback.step before arena ⦃ ReadbackReturn before arena bank ⦄ := by
  unfold Readback.step
  refine WP.spec_bind (service_row_exact before.terms before.cursor (activeOutput before arena) bank state room) ?_
  rintro ⟨result, output, cursor⟩ exactStep
  cases result with
  | Err _ => exact (WP.spec_ok _).mpr trivial
  | Ok next =>
    cases next with
    | none => exact (WP.spec_ok _).mpr ⟨rfl, exactStep.1.stable, exactStep.2⟩
    | some answer => exact (WP.spec_ok _).mpr ⟨exactStep.1.stable, exactStep.2⟩

theorem initial_readback_exact (arena : NativeEquation.Arena) (terms : Terms) (bank : Bank)
    (issued : NativeReadbackArena.Issued arena) (noGuards : terms.constraints.val = []) :
    CursorAt terms (NativeEquation.initialReadback terms bank).cursor
      (activeOutput (NativeEquation.initialReadback terms bank) arena) bank := by
  constructor
  · constructor
    · rfl
    · exact issued
    · exact NativeReadbackMap.Alpha.empty
    · intro key handle selected
      simp [NativeReifier.memo, NativeReadbackMap.find, activeOutput, NativeEquation.initialReadback] at selected
  · intro entry member
    simp [activeOutput, NativeEquation.initialReadback] at member
  · exact Nat.zero_le _
  · exact noGuards
  · rfl
  · change List.Forall₂ _ (terms.columns.val.take 0) []
    exact .nil

private noncomputable def inputColumn (arena : NativeEquation.Arena) (names : Nat → Sym) (width : Nat)
    (column : Usize × View) : RwLogAnswers.Column :=
  (column.1.val, RuntimeRowArena.decode (NativeObservation.termSlice arena) names width (NativeEquation.viewFields column.2))

private noncomputable def outputColumn (arena : NativeEquation.Arena) (names : Nat → Sym) (width : Nat)
    (column : Usize × Usize) : RwLogAnswers.Column :=
  (column.1.val, RuntimeRowArena.decode (NativeObservation.termSlice arena) names width (RwLogAnswers.ScopeAssembly.localView column.2))

private theorem checked_columns {store : Store} {bank : Bank} {lhs : List (Usize × View)} {rhs : List (Usize × Usize)}
    (names : Nat → Sym) (oWidth : Nat) (modelWidth : oWidth = (codes store).length) (θ : Nat → Pat)
    (unique : (codes store).Nodup)
    (solution : Runtime.Term.Model (nodes store) names (bankView bank).val.length (bankView bank).val θ)
    (typed : ∀ pair ∈ lhs, ∃ pattern, Runtime.Term.TermAt (nodes store) names (bankView bank).val.length
      (NativeMatcher.view pair.2) pattern) (physical : List.Forall₂ (ColumnAt store bank) lhs rhs) :
    List.Forall₂ (fun a b : RwLogAnswers.Column => a.1 = b.1 ∧
      CheckedTerm (nodes store) (bankView bank) (codes store) names a.2 b.2)
      (lhs.map (inputColumn store.arena names (bankView bank).val.length))
      (rhs.map (outputColumn store.arena names oWidth)) := by
  induction physical with
  | nil => exact .nil
  | @cons a b tail next written prior ih =>
    have ⟨pattern, captured⟩ := typed a (List.mem_cons_self)
    have decoded := written.2.exact unique names θ solution captured
    have original : (inputColumn store.arena names (bankView bank).val.length a).2 = pattern := RuntimeRowArena.decode_eq captured
    have result : (outputColumn store.arena names oWidth b).2 = (pattern.bind θ).rename (alphaName (codes store)) :=
      RuntimeRowArena.decode_eq (modelWidth.symm ▸ decoded)
    have check : CheckedTerm (nodes store) (bankView bank) (codes store) names
        (inputColumn store.arena names (bankView bank).val.length a).2 (outputColumn store.arena names oWidth b).2 := by
      rw [original, result]
      exact ⟨b.2, NativeMatcher.view a.2, captured, written.2, decoded⟩
    exact .cons ⟨congrArg UScalar.val written.1, check⟩ (ih fun pair present => typed pair (List.mem_cons_of_mem _ present))

/-- A completed native row supplies the exact column-level certificate
consumed by the verified symbolic answer denotation. -/
theorem completed_row_readback {row : Answer} {draft : NativeEquation.NativeDraft} {store : Store} {bank : Bank}
    (names : Nat → Sym) (done : Complete draft.terms row store bank) (inputWidth : draft.width.val = (bankView bank).val.length)
    (typed : ∀ pair ∈ draft.terms.columns.val, ∃ pattern, Runtime.Term.TermAt (nodes store) names (bankView bank).val.length
      (NativeMatcher.view pair.2) pattern) (θ : Nat → Pat)
    (solution : Runtime.Term.Model (nodes store) names (bankView bank).val.length (bankView bank).val θ) :
    RowReadbackAt (nodes store) (bankView bank) (codes store) names
      (NativeEquation.Draft.decoded store.arena names draft).toRow
      (RwLogAnswers.ScopeAssembly.inputRow (NativeObservation.rowFields row)
        (RuntimeRowArena.decode (nodes store) names row.width.val)) := by
  constructor
  · have paired := checked_columns names row.width.val done.width θ done.state.alpha.unique solution typed done.columns
    rw [← inputWidth] at paired
    exact paired
  · use []
    simp [NativeEquation.Draft.decoded, RwLogAnswers.ScopeAssembly.inputRow, NativeObservation.rowFields,
      done.inputNoGuards, done.outputNoGuards]

/-- The actual readback row has exactly the source equation's denotation
when its retained binding bank is principal for the decoded draft. -/
theorem completed_denotation {row : Answer} {draft : NativeEquation.NativeDraft} {store : Store} {bank : Bank} (M : Interp)
    (names : Nat → Sym) (done : Complete draft.terms row store bank) (inputWidth : draft.width.val = (bankView bank).val.length)
    (typed : ∀ pair ∈ draft.terms.columns.val, ∃ pattern, Runtime.Term.TermAt (nodes store) names (bankView bank).val.length
      (NativeMatcher.view pair.2) pattern) (θ : Nat → Pat)
    (solution : Runtime.Term.Model (nodes store) names (bankView bank).val.length (bankView bank).val θ)
    (sound : (NativeEquation.Draft.decoded store.arena names draft).equations.Unifies θ)
    (principal : ∀ σ : RwLogAnswers.Assignment, (NativeEquation.Draft.decoded store.arena names draft).equations.Unifies σ →
      ∀ x, (θ x).bind σ = σ x)
    (query : rwlog_engine.Query) (observed : query.engine.plan.arena = store.arena)
    (lhs rhs : Pat)
    (equation : ∀ σ, NativeEquation.Draft.denote M store.arena names draft σ ↔ lhs.bind σ = rhs.bind σ)
    (σ : RwLogAnswers.Assignment) :
    NativeObservation.answerDenotation M names query row σ ↔ lhs.bind σ = rhs.bind σ := by
  have checked := completed_row_readback names done inputWidth typed θ solution
  unfold NativeObservation.answerDenotation RuntimeRowArena.meaning
  rw [observed]
  exact (job_readback_exact_interp checked done.state.alpha.unique solution sound principal M σ).trans (equation σ)

/-- Another admitted job can append nodes between readback pulses without
changing the retained readback proof. -/
theorem cursor_arena_extended (readback : Readback) (before after : NativeEquation.Arena) (bank : Bank)
    (cursor : CursorAt readback.terms readback.cursor (activeOutput readback before) bank)
    (stable : NativeReadbackArena.Stable before after) :
    CursorAt readback.terms readback.cursor (activeOutput readback after) bank := by
  have ⟨advanced, frames⟩ := NativeReifier.Processing.arena_extended (activeOutput readback before).reifier.store
    after bank cursor.state _ cursor.frames stable
  exact ⟨advanced.state, frames, cursor.current, cursor.inputNoGuards, cursor.outputNoGuards, paired_stable advanced cursor.paired⟩

/-- A suspended native row keeps its immutable input and advances using its
actual active arena. Only paid successful readback pulses appear in the trace. -/
inductive ReadTrace : Readback → NativeEquation.Arena → Readback → NativeEquation.Arena → Prop where
  | start (readback : Readback) (arena : NativeEquation.Arena) : ReadTrace readback arena readback arena
  | extend {initial before after : Readback} {start arena updated : NativeEquation.Arena} :
      ReadTrace initial start before arena → NativeReadbackArena.Room arena →
      Readback.step before arena = .ok (.Ok none, after, updated) → ReadTrace initial start after updated
  | interleave {initial cursor : Readback} {start before after : NativeEquation.Arena} :
      ReadTrace initial start cursor before → NativeReadbackArena.Stable before after → ReadTrace initial start cursor after

theorem trace_exact {initial after : Readback} {start finish : NativeEquation.Arena} {bank : Bank}
    (trace : ReadTrace initial start after finish) (ready : CursorAt initial.terms initial.cursor (activeOutput initial start) bank) :
    after.terms = initial.terms ∧ PrefixAt (NativeObservation.termSlice start) (NativeObservation.termSlice finish) ∧
      CursorAt after.terms after.cursor (activeOutput after finish) bank := by
  induction trace with
  | start => exact ⟨rfl, PrefixAt.refl _, ready⟩
  | extend _ room resumed ih =>
    obtain ⟨prior, prefixAt, current⟩ := ih ready
    have checked := readback_step_exact _ _ _ current room
    rw [resumed, WP.spec_ok] at checked
    obtain ⟨same, stable, next⟩ := checked
    exact ⟨same.trans prior, prefixAt.trans stable, same.symm ▸ next⟩
  | interleave _ stable ih =>
    obtain ⟨same, earlier, current⟩ := ih ready
    exact ⟨same, earlier.trans stable.nodes, cursor_arena_extended _ _ _ bank current stable⟩

/-- The live answer job returns the completed row and its exact native
readback proof when the actual production cursor reports that row. -/
theorem answer_job_readback_trace {initial before after : Readback} {start arena nextArena : NativeEquation.Arena} {bank : Bank}
    (trace : ReadTrace initial start before arena)
    (ready : CursorAt initial.terms initial.cursor (activeOutput initial start) bank)
    (room : NativeReadbackArena.Room arena) (row : Answer)
    (returned : Readback.step before arena = .ok (.Ok (some row), after, nextArena)) :
    AnswerJob.step ⟨.Solve (.Read before)⟩ arena = .ok (.Ok (.Ready (some row)), nextArena) ∧
      PrefixAt (NativeObservation.termSlice start) (NativeObservation.termSlice nextArena) ∧
      Complete initial.terms row (activeOutput after nextArena).reifier.store bank := by
  obtain ⟨same, prior, held⟩ := trace_exact trace ready
  have exactStep := readback_step_exact before arena bank held room
  rw [returned, WP.spec_ok] at exactStep
  exact ⟨AnswerJob.readback_ready arena nextArena before after row returned,
    prior.trans exactStep.1, same ▸ exactStep.2⟩

/-- Starting from the bound native readback, a reported Ready row has
exactly the original equation's semantics in the returned query arena. -/
theorem answer_job_readback_denotation (start arena nextArena : NativeEquation.Arena) (bank : Bank)
    (before after : Readback) (draft : NativeEquation.NativeDraft) (row : Answer)
    (M : Interp) (names : Nat → Sym) (issued : NativeReadbackArena.Issued start)
    (noGuards : draft.terms.constraints.val = [])
    (trace : ReadTrace (NativeEquation.initialReadback draft.terms bank) start before arena)
    (room : NativeReadbackArena.Room arena)
    (returned : Readback.step before arena = .ok (.Ok (some row), after, nextArena))
    (inputWidth : draft.width.val = (bankView bank).val.length)
    (typed : ∀ pair ∈ draft.terms.columns.val, ∃ pattern, Runtime.Term.TermAt (NativeObservation.termSlice start) names
      (bankView bank).val.length (NativeMatcher.view pair.2) pattern) (θ : Nat → Pat)
    (solution : Runtime.Term.Model (NativeObservation.termSlice start) names (bankView bank).val.length (bankView bank).val θ)
    (sound : (NativeEquation.Draft.decoded nextArena names draft).equations.Unifies θ)
    (principal : ∀ σ : RwLogAnswers.Assignment, (NativeEquation.Draft.decoded nextArena names draft).equations.Unifies σ →
      ∀ x, (θ x).bind σ = σ x)
    (query : rwlog_engine.Query) (observed : query.engine.plan.arena = nextArena) (lhs rhs : Pat)
    (equation : ∀ σ, NativeEquation.Draft.denote M nextArena names draft σ ↔ lhs.bind σ = rhs.bind σ) :
    AnswerJob.step ⟨.Solve (.Read before)⟩ arena = .ok (.Ok (.Ready (some row)), nextArena) ∧
      ∀ σ, NativeObservation.answerDenotation M names query row σ ↔ lhs.bind σ = rhs.bind σ := by
  obtain ⟨called, retained, complete⟩ := answer_job_readback_trace trace (initial_readback_exact start draft.terms bank issued noGuards)
    room row returned
  have preserved pair (seen : pair ∈ draft.terms.columns.val) :
      ∃ pattern, Runtime.Term.TermAt (NativeObservation.termSlice nextArena) names
        (bankView bank).val.length (NativeMatcher.view pair.2) pattern := by
    obtain ⟨pattern, captured⟩ := typed pair seen
    exact ⟨pattern, TermAt.stable retained captured⟩
  have modelAt := model_stable retained solution
  exact ⟨called, completed_denotation M names complete inputWidth preserved θ modelAt sound principal query observed lhs rhs equation⟩

end RwLogVerified.NativeEquationReadback
