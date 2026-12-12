import RwLogVerified.NativeGuardWrite
import RwLogVerified.NativeEquationReadback
import RwLogVerified.NativeJoinJob

/-! Use the established symbolic prefix invariant on the actual native
row cursor, including constraints retained once per reified handle. -/

namespace RwLogVerified.NativeRowReadback

open Aeneas Aeneas.Std Result rwlog_native_answers
open RwLogAnswers (Reifies)
open NativeReifier (View Bank Store nodes bankView codes StateAt AdvanceAt)
open NativeReifier.Processing (StackAt)
open NativeReadbackColumns (sink)
open NativeEquationReadback (activeOutput)
open RwLogAnswers.RowReadback (Recorded ReadAt WriteAt)

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame.from

def cursorOf (cursor : readback.RowCursor) : rwlog_answers.readback.RowCursor :=
  ⟨cursor.column, cursor.constraint⟩

def destinationOf : readback.Destination → rwlog_answers.readback.Destination
  | .Column slot => .Column slot
  | .Constraint => .Constraint

def itemOf {K : Type} (item : readback.RowItem K) : rwlog_answers.readback.RowItem K :=
  ⟨item.root, destinationOf item.destination, cursorOf item.after⟩

def recorded (row : Answer) : Recorded := RwLogAnswers.RowReadback.nativeRecorded (NativeObservation.rowFields row)

def Reified (store : Store) (bank : Bank) (root : View) (handle : Usize) : Prop :=
  Reifies (nodes store) (bankView bank) (codes store) (NativeMatcher.view root) handle

abbrev copy := rwlog_native_answers.rwlog_term.view.View.Insts.CoreMarkerCopy

theorem next_root (terms : Terms) (cursor : readback.RowCursor) :
    readback.next_root copy terms.columns.deref terms.constraints.deref cursor ⦃ out =>
      ReadAt terms.columns.val terms.constraints.val (cursorOf cursor) (out.map itemOf) ⦄ := by
  simp only [readback.next_root, Runtime.Term.slice_get_list, alloc.vec.Vec.deref, Slice.from_val, bind_ok]
  cases col : terms.columns.val[cursor.column.val]? with
  | some column =>
    obtain ⟨slot, root⟩ := column
    have inside := (List.getElem?_eq_some_iff.mp col).1
    step with Usize.add_spec (x := cursor.column) (y := 1#usize) (by scalar_tac) as ⟨advanced, tick⟩
    simp [ReadAt, col, cursorOf, itemOf, destinationOf, tick]
  | none =>
    cases guard : terms.constraints.val[cursor.constraint.val]? with
    | none => simp [ReadAt, col, guard, cursorOf]
    | some root =>
      have inside := (List.getElem?_eq_some_iff.mp guard).1
      step with Usize.add_spec (x := cursor.constraint) (y := 1#usize) (by scalar_tac) as ⟨advanced, tick⟩
      simp [ReadAt, col, guard, cursorOf, itemOf, destinationOf, tick]

structure CursorAt (terms : Terms) (cursor : readback.RowCursor) (row : OutputRow) (bank : Bank) : Prop where
  state : StateAt row.reifier.store bank
  frames : StackAt row.reifier.store bank row.reifier.pending.val
  indexed : NativeGuardWrite.Indexed row
  read : RwLogAnswers.RowReadback.PrefixAt (Reified row.reifier.store bank) terms.columns.val
    terms.constraints.val (cursorOf cursor) (recorded row.row)

private theorem reified_stable {before after : Store} {bank : Bank} (extended : AdvanceAt before after bank)
    {root : View} {handle : Usize} (already : Reified before bank root handle) :
    Reified after bank root handle := by
  obtain ⟨added, codesEq⟩ := extended.codesAppend
  unfold Reified
  rw [codesEq]
  exact already.stable extended.stable added

private theorem prefix_stable {before after : Store} {bank : Bank} {columns : List (Usize × View)}
    {constraints : List View} {cursor : rwlog_answers.readback.RowCursor} {payload : Recorded}
    (extended : AdvanceAt before after bank)
    (previous : RwLogAnswers.RowReadback.PrefixAt (Reified before bank) columns constraints cursor payload) :
    RwLogAnswers.RowReadback.PrefixAt (Reified after bank) columns constraints cursor payload := by
  obtain ⟨columnBound, constraintBound, matched, handles, guards, same⟩ := previous
  exact ⟨columnBound, constraintBound, matched.imp fun _ _ pair => ⟨pair.1, reified_stable extended pair.2⟩,
    handles, guards.imp (fun _ _ => reified_stable extended), same⟩

structure Complete (terms : Terms) (row : Answer) (store : Store) (bank : Bank) : Prop where
  state : StateAt store bank
  width : row.width.val = (codes store).length
  columns : List.Forall₂ (fun src dst => src.1 = dst.1 ∧ Reified store bank src.2 dst.2)
    terms.columns.val row.columns.val
  constraints : ∃ handles, List.Forall₂ (Reified store bank) terms.constraints.val handles ∧
    ∀ term, term ∈ row.constraints.val ↔ term ∈ handles

private def Returned (terms : Terms) (before : OutputRow) (bank : Bank)
    (out : core.result.Result (Option Answer) AnswerError × OutputRow × readback.RowCursor) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok none => AdvanceAt before.reifier.store out.2.1.reifier.store bank ∧ CursorAt terms out.2.2 out.2.1 bank
  | .Ok (some answer) => AdvanceAt before.reifier.store out.2.1.reifier.store bank ∧
      Complete terms answer out.2.1.reifier.store bank

/-- A native service credit either retains the cursor, writes exactly one
ordered column or guard receipt, or emits the complete readback. -/
theorem service_row (terms : Terms) (cursor : readback.RowCursor) (row : OutputRow) (bank : Bank)
    (before : CursorAt terms cursor row bank) (room : NativeReadbackArena.Room row.reifier.store.arena) :
    readback.service_row copy sink row terms.columns.deref terms.constraints.deref cursor ⦃
      Returned terms row bank ⦄ := by
  unfold readback.service_row
  refine WP.spec_bind (next_root terms cursor) ?_
  intro root selected
  cases root with
  | none =>
    step with NativeEquationReadback.finish_payload row bank before.state as ⟨answer, tail, columns, guards, width, kept⟩
    have complete := before.read.finish selected
    change AdvanceAt row.reifier.store tail.reifier.store bank ∧ Complete terms answer tail.reifier.store bank
    rw [kept]
    exact ⟨NativeReifier.stayed row.reifier.store bank before.state, before.state, width, columns.symm ▸ complete.1,
      guards.symm ▸ complete.2⟩
  | some item =>
    step with NativeEquationReadback.reifier_output row bank item.root before.state before.frames room as
      ⟨result, resolved, exactReify⟩
    cases result with
    | Err => simp [Returned]
    | Ok output =>
      have ⟨extended, frame⟩ := exactReify.state output rfl
      have unchanged : recorded resolved.row = recorded row.row := congrArg recorded exactReify.row
      have indexed : NativeGuardWrite.Indexed resolved := by
        unfold NativeGuardWrite.Indexed
        rw [exactReify.seen, exactReify.row]
        exact before.indexed
      have reading : RwLogAnswers.RowReadback.PrefixAt (Reified resolved.reifier.store bank) terms.columns.val
          terms.constraints.val (cursorOf cursor) (recorded resolved.row) := by
        rw [unchanged]
        exact prefix_stable extended before.read
      cases output with
      | none =>
        simp
        exact ⟨extended, extended.state, frame, indexed, reading⟩
      | some handle =>
        have rootRead : Reified resolved.reifier.store bank item.root handle := (exactReify.reified handle rfl).2
        simp
        cases kind : item.destination with
        | Column slot =>
          step with NativeReadbackColumns.write_column resolved slot handle extended.state.alpha.room as ⟨result, after, receipt⟩
          cases result with
          | Err => simp [Returned]
          | Ok _ =>
            simp
            have wrote : WriteAt (itemOf item).destination handle resolved.reifier.store.variables.length
                (recorded resolved.row) (recorded after.row) := by
              change WriteAt (destinationOf item.destination) handle _ _ _
              rw [kind]
              exact ⟨receipt.fields, congrArg alloc.vec.Vec.val receipt.constraints, receipt.width⟩
            have progressed := reading.advance selected rootRead wrote
            have sameGuardIndex : NativeGuardWrite.Indexed after := by
              unfold NativeGuardWrite.Indexed
              rw [receipt.seen, receipt.constraints]
              exact indexed
            change AdvanceAt row.reifier.store after.reifier.store bank ∧ CursorAt terms item.after after bank
            refine ⟨receipt.reifier.symm ▸ extended, receipt.reifier.symm ▸ extended.state,
              receipt.reifier.symm ▸ frame, sameGuardIndex, ?_⟩
            rw [receipt.reifier]
            exact progressed
        | Constraint =>
          step with NativeGuardWrite.write_constraint resolved handle indexed as ⟨result, after, receipt⟩
          cases result with
          | Err => simp [Returned]
          | Ok _ =>
            simp
            have wrote : WriteAt (itemOf item).destination handle resolved.reifier.store.variables.length
                (recorded resolved.row) (recorded after.row) := by
              change WriteAt (destinationOf item.destination) handle _ _ _
              rw [kind]
              exact ⟨congrArg alloc.vec.Vec.val receipt.columns, congrArg UScalar.val receipt.visible, receipt.constraints⟩
            have progressed := reading.advance selected rootRead wrote
            change AdvanceAt row.reifier.store after.reifier.store bank ∧ CursorAt terms item.after after bank
            refine ⟨receipt.reifier.symm ▸ extended, receipt.reifier.symm ▸ extended.state,
              receipt.reifier.symm ▸ frame, receipt.indexed, ?_⟩
            rw [receipt.reifier]
            exact progressed

private def ReadbackReturn (before : Readback) (arena : NativeEquation.Arena) (bank : Bank)
    (out : core.result.Result (Option Answer) AnswerError × Readback × NativeEquation.Arena) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok none => out.2.1.terms = before.terms ∧
      RwLogAnswers.PrefixAt (NativeObservation.termSlice arena) (NativeObservation.termSlice out.2.2) ∧
      CursorAt before.terms out.2.1.cursor (activeOutput out.2.1 out.2.2) bank
  | .Ok (some answer) => RwLogAnswers.PrefixAt (NativeObservation.termSlice arena) (NativeObservation.termSlice out.2.2) ∧
      Complete before.terms answer (activeOutput out.2.1 out.2.2).reifier.store bank

theorem readback_step (before : Readback) (arena : NativeEquation.Arena) (bank : Bank)
    (cursor : CursorAt before.terms before.cursor (activeOutput before arena) bank)
    (room : NativeReadbackArena.Room arena) : Readback.step before arena ⦃ ReadbackReturn before arena bank ⦄ := by
  unfold Readback.step
  refine WP.spec_bind (service_row before.terms before.cursor (activeOutput before arena) bank cursor room) ?_
  rintro ⟨result, output, cursor⟩ exactStep
  cases result with
  | Err _ => exact (WP.spec_ok _).mpr trivial
  | Ok next =>
    cases next with
    | none => exact (WP.spec_ok _).mpr ⟨rfl, exactStep.1.stable, exactStep.2⟩
    | some answer => exact (WP.spec_ok _).mpr ⟨exactStep.1.stable, exactStep.2⟩

theorem cursor_arena_extended (readback : Readback) (before after : NativeEquation.Arena) (bank : Bank)
    (cursor : CursorAt readback.terms readback.cursor (activeOutput readback before) bank)
    (stable : NativeReadbackArena.Stable before after) :
    CursorAt readback.terms readback.cursor (activeOutput readback after) bank := by
  have ⟨advanced, frames⟩ := NativeReifier.Processing.arena_extended (activeOutput readback before).reifier.store
    after bank cursor.state _ cursor.frames stable
  exact ⟨advanced.state, frames, cursor.indexed, prefix_stable advanced cursor.read⟩

open NativeEquationReadback (ReadTrace)
open RwLogAnswers (PrefixAt)

theorem trace_exact {initial after : Readback} {start finish : NativeEquation.Arena} {bank : Bank}
    (trace : ReadTrace initial start after finish)
    (ready : CursorAt initial.terms initial.cursor (activeOutput initial start) bank) :
    after.terms = initial.terms ∧ PrefixAt (NativeObservation.termSlice start) (NativeObservation.termSlice finish) ∧
      CursorAt after.terms after.cursor (activeOutput after finish) bank := by
  induction trace with
  | start => exact ⟨rfl, PrefixAt.refl _, ready⟩
  | extend _ room resumed ih =>
    obtain ⟨prior, prefixAt, current⟩ := ih ready
    have checked := readback_step _ _ _ current room
    rw [resumed, WP.spec_ok] at checked
    obtain ⟨same, stable, next⟩ := checked
    exact ⟨same.trans prior, prefixAt.trans stable, same.symm ▸ next⟩
  | interleave _ stable ih =>
    obtain ⟨same, earlier, current⟩ := ih ready
    exact ⟨same, earlier.trans stable.nodes, cursor_arena_extended _ _ _ bank current stable⟩

theorem answer_job_readback {initial before after : Readback} {start arena nextArena : NativeEquation.Arena} {bank : Bank}
    (trace : ReadTrace initial start before arena)
    (ready : CursorAt initial.terms initial.cursor (activeOutput initial start) bank)
    (room : NativeReadbackArena.Room arena) (row : Answer)
    (returned : Readback.step before arena = .ok (.Ok (some row), after, nextArena)) :
    AnswerJob.step ⟨.Solve (.Read before)⟩ arena = .ok (.Ok (.Ready (some row)), nextArena) ∧
      PrefixAt (NativeObservation.termSlice start) (NativeObservation.termSlice nextArena) ∧
      Complete initial.terms row (activeOutput after nextArena).reifier.store bank := by
  obtain ⟨same, prior, held⟩ := trace_exact trace ready
  have exactStep := readback_step before arena bank held room
  rw [returned, WP.spec_ok] at exactStep
  exact ⟨AnswerJob.readback_ready arena nextArena before after row returned,
    prior.trans exactStep.1, same ▸ exactStep.2⟩

theorem initial_bound (arena : NativeEquation.Arena) (terms : Terms) (bank : Bank)
    (issued : NativeReadbackArena.Issued arena) :
    CursorAt terms (NativeEquation.initialReadback terms bank).cursor
      (activeOutput (NativeEquation.initialReadback terms bank) arena) bank := by
  constructor
  · constructor
    · exact .inl rfl
    · exact issued
    · exact NativeReadbackMap.Alpha.empty
    · intro key handle selected
      simp [NativeReifier.memo, NativeReadbackMap.find, activeOutput, NativeEquation.initialReadback] at selected
  · intro entry member
    simp [activeOutput, NativeEquation.initialReadback] at member
  · rfl
  · exact ⟨Nat.zero_le _, Nat.zero_le _, .nil, [], .nil, fun _ => Iff.rfl⟩

open RwLog (Pat Sym Interp)
open RuntimeRowArena (decode)
open RwLogAnswers (Assignment RowReadbackAt CheckedTerm)
open NativeObservation (rowFields)

private noncomputable def sourceTerm (store : Store) (bank : Bank) (names : Nat → Sym) (root : View) : Pat :=
  decode (nodes store) names (bankView bank).val.length (NativeEquation.viewFields root)

private noncomputable def outputTerm (store : Store) (row : Answer) (names : Nat → Sym) (term : Usize) : Pat :=
  decode (nodes store) names row.width.val ⟨term, 0#usize⟩

private theorem checked_term {store : Store} {bank : Bank} {row : Answer} {names : Nat → Sym}
    {root : View} {handle : Usize} {θ : Nat → Pat} (reified : Reified store bank root handle)
    (width : row.width.val = (codes store).length) (unique : (codes store).Nodup)
    (typed : ∃ pattern, Runtime.Term.TermAt (nodes store) names (bankView bank).val.length
      (NativeMatcher.view root) pattern)
    (model : Runtime.Term.Model (nodes store) names (bankView bank).val.length (bankView bank).val θ) :
    CheckedTerm (nodes store) (bankView bank) (codes store) names
      (sourceTerm store bank names root) (outputTerm store row names handle) := by
  obtain ⟨pattern, input⟩ := typed
  have final := reified.exact unique names θ model input
  have original : sourceTerm store bank names root = pattern := RuntimeRowArena.decode_eq input
  have returned : outputTerm store row names handle = (pattern.bind θ).rename (RwLogAnswers.alphaName (codes store)) :=
    RuntimeRowArena.decode_eq (width.symm ▸ final)
  rw [original, returned]
  exact ⟨handle, NativeMatcher.view root, input, reified, final⟩

private theorem checked_columns {store : Store} {bank : Bank} {row : Answer} {names : Nat → Sym}
    {θ : Nat → Pat} (width : row.width.val = (codes store).length) (unique : (codes store).Nodup)
    (model : Runtime.Term.Model (nodes store) names (bankView bank).val.length (bankView bank).val θ)
    {inputs : List (Usize × View)} {outputs : List (Usize × Usize)}
    (reads : List.Forall₂ (fun src dst => src.1 = dst.1 ∧ Reified store bank src.2 dst.2) inputs outputs)
    (typed : ∀ pair ∈ inputs, ∃ pattern, Runtime.Term.TermAt (nodes store) names (bankView bank).val.length
      (NativeMatcher.view pair.2) pattern) :
    List.Forall₂ (fun a b : RwLogAnswers.Column => a.1 = b.1 ∧
      CheckedTerm (nodes store) (bankView bank) (codes store) names a.2 b.2)
      (inputs.map fun pair => (pair.1.val, sourceTerm store bank names pair.2))
      (outputs.map fun pair => (pair.1.val, outputTerm store row names pair.2)) := by
  induction reads with
  | nil => exact .nil
  | @cons src dst xs ys head _ ih =>
    exact .cons ⟨congrArg UScalar.val head.1, checked_term head.2 width unique (typed src List.mem_cons_self) model⟩
      (ih fun pair member => typed pair (List.mem_cons_of_mem _ member))

private theorem checked_guards {store : Store} {bank : Bank} {row : Answer} {names : Nat → Sym}
    {θ : Nat → Pat} (width : row.width.val = (codes store).length) (unique : (codes store).Nodup)
    (model : Runtime.Term.Model (nodes store) names (bankView bank).val.length (bankView bank).val θ)
    {inputs : List View} {handles : List Usize}
    (reads : List.Forall₂ (Reified store bank) inputs handles)
    (typed : ∀ guard ∈ inputs, ∃ pattern, Runtime.Term.TermAt (nodes store) names (bankView bank).val.length
      (NativeMatcher.view guard) pattern) :
    List.Forall₂ (CheckedTerm (nodes store) (bankView bank) (codes store) names)
      (inputs.map (sourceTerm store bank names)) (handles.map (outputTerm store row names)) := by
  induction reads with
  | nil => exact .nil
  | @cons src dst xs ys head _ ih =>
    exact .cons (checked_term head width unique (typed src List.mem_cons_self) model)
      (ih fun guard member => typed guard (List.mem_cons_of_mem _ member))

/-- The completed native row preserves every decoded column and the
membership of every checked, reified constraint. -/
theorem Complete.row_readback {row : Answer} {draft : NativeEquation.NativeDraft} {store : Store} {bank : Bank}
    (names : Nat → Sym) (done : Complete draft.terms row store bank)
    (inputWidth : draft.width.val = (bankView bank).val.length)
    (columns : ∀ pair ∈ draft.terms.columns.val, ∃ pattern, Runtime.Term.TermAt (nodes store) names (bankView bank).val.length
      (NativeMatcher.view pair.2) pattern)
    (guards : ∀ guard ∈ draft.terms.constraints.val, ∃ pattern, Runtime.Term.TermAt (nodes store) names (bankView bank).val.length
      (NativeMatcher.view guard) pattern)
    (θ : Nat → Pat) (solution : Runtime.Term.Model (nodes store) names (bankView bank).val.length (bankView bank).val θ) :
    RowReadbackAt (nodes store) (bankView bank) (codes store) names
      (NativeEquation.Draft.decoded store.arena names draft).toRow
      (RwLogAnswers.ScopeAssembly.inputRow (rowFields row) (decode (nodes store) names row.width.val)) := by
  obtain ⟨handles, related, duplicates⟩ := done.constraints
  have paired := checked_columns (row := row) done.width done.state.alpha.unique solution done.columns columns
  have constraints := checked_guards (row := row) done.width done.state.alpha.unique solution related guards
  unfold sourceTerm at paired constraints
  rw [← inputWidth] at paired constraints
  refine ⟨paired, handles.map (outputTerm store row names), constraints, ?_⟩
  intro condition
  change condition ∈ row.constraints.val.map (outputTerm store row names) ↔ _
  simp only [List.mem_map]
  exact ⟨fun ⟨handle, present, exactValue⟩ => ⟨handle, (duplicates handle).mp present, exactValue⟩,
    fun ⟨handle, present, exactValue⟩ => ⟨handle, (duplicates handle).mpr present, exactValue⟩⟩

theorem Complete.denotation {row : Answer} {draft : NativeEquation.NativeDraft} {store : Store} {bank : Bank}
    (M : Interp) (names : Nat → Sym) (done : Complete draft.terms row store bank)
    (inputWidth : draft.width.val = (bankView bank).val.length)
    (columns : ∀ pair ∈ draft.terms.columns.val, ∃ pattern, Runtime.Term.TermAt (nodes store) names (bankView bank).val.length
      (NativeMatcher.view pair.2) pattern)
    (guards : ∀ guard ∈ draft.terms.constraints.val, ∃ pattern, Runtime.Term.TermAt (nodes store) names (bankView bank).val.length
      (NativeMatcher.view guard) pattern)
    (θ : Nat → Pat) (solution : Runtime.Term.Model (nodes store) names (bankView bank).val.length (bankView bank).val θ)
    (sound : (NativeEquation.Draft.decoded store.arena names draft).equations.Unifies θ)
    (principal : ∀ σ : Assignment, (NativeEquation.Draft.decoded store.arena names draft).equations.Unifies σ →
      ∀ x, (θ x).bind σ = σ x) :
    ∀ σ, RuntimeRowArena.meaning M (nodes store) names (rowFields row) σ ↔
      NativeEquation.Draft.denote M store.arena names draft σ :=
  RwLogAnswers.job_readback_exact_interp (done.row_readback names inputWidth columns guards θ solution)
    done.state.alpha.unique solution sound principal M

/-- The true unbound cursor starts with an empty reifier. Its proof-only
bank records the native width without asking Rust to allocate registers. -/
theorem initial_unbound (arena : NativeEquation.Arena) (terms : Terms) (width : Usize)
    (issued : NativeReadbackArena.Issued arena) :
    let readback := NativeJoinJob.initialUnbound terms width
    CursorAt terms readback.cursor (activeOutput readback arena) (NativeReifier.blankBank width) := by
  constructor
  · constructor
    · exact .inr ⟨width, rfl, rfl⟩
    · exact issued
    · exact NativeReadbackMap.Alpha.empty
    · intro key handle selected
      simp [NativeReifier.memo, NativeReadbackMap.find, activeOutput, NativeJoinJob.initialUnbound,
        NativeEquation.initialReadback] at selected
  · intro entry member
    simp [activeOutput, NativeJoinJob.initialUnbound, NativeEquation.initialReadback] at member
  · rfl
  · exact ⟨Nat.zero_le _, Nat.zero_le _, .nil, [], .nil, fun _ => Iff.rfl⟩

end RwLogVerified.NativeRowReadback
