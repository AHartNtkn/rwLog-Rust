import RwLogAnswers.JoinSelect
import RwLogAnswers.SolveFlow

/-! The native join cursor and writer share one charged step. Selected
handles carry their two distinct local scopes into the matching draft. -/

open Aeneas Aeneas.Std Result alloc.vec rwlog_answers

namespace RwLogAnswers.JoinAssembly

open JoinSelect (ChoiceAt Position InRange remaining choice_progress)

abbrev NativeView := rwlog_answers.rwlog_term.view.View
abbrev NativeDraft := rwlog_answers.Draft
abbrev NativeAnswer := rwlog_answers.Answer

def Reserves {Space : Type} (native : assemble.Reserve Space) : Prop :=
  ∀ {T : Type} (before : Vec T), native.reserve before ⦃ (_, after) => after = before ⦄

theorem push_spec {T Space : Type} (native : assemble.Reserve Space)
    (law : Reserves native) (before : Vec T) (item : T) :
    assemble.push native before item ⦃ (result, after) =>
      match result with
      | .Err error => error = .Capacity ∧ after = before
      | .Ok _ => after.val = before.val ++ [item] ⦄ := by
  unfold assemble.push
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  · rename_i notFull
    refine WP.spec_bind (law before) ?_
    rintro ⟨reserve, reserved⟩ same
    change reserved = before at same
    subst reserved
    cases reserve with
    | true =>
      change (do let after ← before.push item; ok ((.Ok () : core.result.Result Unit AnswerError), after)) ⦃
        (result, after) => match result with
          | .Err error => error = .Capacity ∧ after = before
          | .Ok _ => after.val = before.val ++ [item] ⦄
      have room : before.val.length < Usize.max := by
        have unequal : before.len.val ≠ core.num.Usize.MAX.val :=
          fun eq => notFull (UScalar.val_eq_imp _ _ eq)
        scalar_tac
      step with Vec.push_spec before item room as ⟨after, appended⟩
      exact appended
    | false => exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

def toView (offset : Usize) (id : ScopedId) : NativeView :=
  ⟨id.2, if id.1 then offset else 0#usize⟩

def toColumn (offset : Usize) (column : ScopedColumn) : Usize × NativeView :=
  (column.1, toView offset column.2)

def toEquation (offset : Usize) (pair : ScopedEquation) : NativeView × NativeView :=
  (toView offset pair.1, toView offset pair.2)

def selectedColumn : columns.JoinAction → List ScopedColumn
  | .Left column | .Shared column _ => [(column.1, false, column.2)]
  | .Right column => [(column.1, true, column.2)]
  | _ => []

def selectedEquation : columns.JoinAction → List ScopedEquation
  | .Shared column other => [((false, column.2), (true, other))]
  | _ => []

def selectedConstraint : columns.JoinAction → List ScopedId
  | .LeftConstraint term => [(false, term)]
  | .RightConstraint term => [(true, term)]
  | _ => []

def Finished : columns.JoinAction → Bool
  | .Done => true
  | _ => false

def Written (offset : Usize) (before after : NativeDraft) (action : columns.JoinAction) : Prop :=
  after.terms.columns.val = before.terms.columns.val ++ (selectedColumn action).map (toColumn offset) ∧
  after.terms.constraints.val =
    before.terms.constraints.val ++ (selectedConstraint action).map (toView offset) ∧
  after.equations.val = before.equations.val ++ (selectedEquation action).map (toEquation offset)

def StepAt (left right : NativeAnswer) (before : Position) (draft : NativeDraft)
    (out : core.result.Result Bool AnswerError × Position × NativeDraft) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok complete => out.2.2.width.val = left.width.val + right.width.val ∧ ∃ action,
    ChoiceAt left.columns.val right.columns.val left.constraints.val right.constraints.val
      before out.2.1 action ∧ complete = Finished action ∧ Written left.width draft out.2.2 action

theorem join_spec {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (left right : NativeAnswer) (position : Position) (draft : NativeDraft) :
    assemble.join native left right position draft ⦃ out => StepAt left right position draft out ⦄ := by
  unfold assemble.join
  simp only [lift, Std.bind_ok]
  have addition := Usize.checked_add_bv_spec left.width right.width
  cases widthAt : left.width.checked_add right.width with
  | none =>
    simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
  | some width =>
    rw [widthAt] at addition
    have size : width.val = left.width.val + right.width.val := addition.2.1
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    step with JoinSelect.select_join_spec left.columns.deref right.columns.deref left.constraints.deref
      right.constraints.deref position as ⟨action, ready, selected⟩
    have exactChoice : ChoiceAt left.columns.val right.columns.val left.constraints.val right.constraints.val
        position ready action := by simpa [Vec.deref] using selected
    cases action with
    | Left column =>
      obtain ⟨slot, term⟩ := column
      simp only [rwlog_answers.«at», Std.bind_ok]
      step with push_spec native law draft.terms.columns (slot, ⟨term, 0#usize⟩)
        as ⟨result, after, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok]
        exact ⟨size, .Left (slot, term), exactChoice, rfl, written, by simp [selectedConstraint],
          by simp [selectedEquation]⟩
    | Right column =>
      obtain ⟨slot, term⟩ := column
      simp only [rwlog_answers.«at», Std.bind_ok]
      step with push_spec native law draft.terms.columns (slot, ⟨term, left.width⟩)
        as ⟨result, after, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok]
        exact ⟨size, .Right (slot, term), exactChoice, rfl, written, by simp [selectedConstraint],
          by simp [selectedEquation]⟩
    | Shared column other =>
      obtain ⟨slot, term⟩ := column
      simp only [rwlog_answers.«at», Std.bind_ok]
      step with push_spec native law draft.terms.columns (slot, ⟨term, 0#usize⟩)
        as ⟨result, after, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
      | Ok =>
        simp only [Std.bind_ok]
        step with push_spec native law draft.equations (⟨term, 0#usize⟩, ⟨other, left.width⟩)
          as ⟨result, equations, paired⟩
        cases result with
        | Err =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
        | Ok =>
          simp only [Std.bind_ok, WP.spec_ok]
          exact ⟨size, .Shared (slot, term) other, exactChoice, rfl, written,
            by simp [selectedConstraint], paired⟩
    | LeftConstraint term =>
      simp only [rwlog_answers.«at», Std.bind_ok]
      step with push_spec native law draft.terms.constraints ⟨term, 0#usize⟩
        as ⟨result, after, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok]
        exact ⟨size, .LeftConstraint term, exactChoice, rfl, by simp [selectedColumn], written,
          by simp [selectedEquation]⟩
    | RightConstraint term =>
      simp only [rwlog_answers.«at», Std.bind_ok]
      step with push_spec native law draft.terms.constraints ⟨term, left.width⟩
        as ⟨result, after, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok]
        exact ⟨size, .RightConstraint term, exactChoice, rfl, by simp [selectedColumn], written,
          by simp [selectedEquation]⟩
    | Done =>
      exact (WP.spec_ok _).mpr ⟨size, .Done, exactChoice, rfl, by simp [Written, selectedColumn,
        selectedConstraint, selectedEquation]⟩

/-- Successful assembly either exhausts both row buffers or reduces the
remaining number of column and constraint reads. -/
theorem join_progress {Space : Type} (native : assemble.Reserve Space) (law : Reserves native)
    (left right : NativeAnswer) (position : Position) (draft : NativeDraft)
    (healthy : InRange left.columns.val.length right.columns.val.length
      left.constraints.val.length right.constraints.val.length position) :
    assemble.join native left right position draft ⦃ out => StepAt left right position draft out ∧
      let count := remaining left.columns.val.length right.columns.val.length
        left.constraints.val.length right.constraints.val.length
      match out.1 with
      | .Err _ => True
      | .Ok finished =>
        InRange left.columns.val.length right.columns.val.length
          left.constraints.val.length right.constraints.val.length out.2.1 ∧
        if finished then count out.2.1 = 0 else count out.2.1 < count position ⦄ := by
  refine WP.spec_mono (join_spec native law left right position draft) ?_
  rintro ⟨result, after, updated⟩ receipt
  refine ⟨receipt, ?_⟩
  cases result with
  | Err _ => trivial
  | Ok done =>
    obtain ⟨_, action, chosen, rfl, _⟩ := receipt
    obtain ⟨valid, progressed⟩ := choice_progress healthy chosen
    refine ⟨valid, ?_⟩
    cases action <;> try exact progressed
    have same : after = position := chosen.2.2.2.2
    subst after
    exact progressed

private theorem drop_read {T : Type} {items : List T} {index : Nat} {item : T}
    (read : items[index]? = some item) : items.drop index = item :: items.drop (index + 1) := by
  obtain ⟨inside, atItem⟩ := List.getElem?_eq_some_iff.mp read
  rw [List.drop_eq_getElem_cons inside, atItem]

private theorem drop_empty {T : Type} {items : List T} {index : Nat} (read : items[index]? = none) :
    items.drop index = [] :=
  List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp read)

private theorem add_selection {left right : List NativeColumn} {c d : List Usize} {before after : Position}
    {action : columns.JoinAction} (chosen : ChoiceAt left right c d before after action)
    (pending : action ≠ .Done) {cols : List ScopedColumn} {eqs : List ScopedEquation}
    (later : MergeTrace (left.drop after.left_column.val) (right.drop after.right_column.val) cols eqs) :
    MergeTrace (left.drop before.left_column.val) (right.drop before.right_column.val)
      (selectedColumn action ++ cols) (selectedEquation action ++ eqs) := by
  have merge := JoinSelect.selection_has_merge chosen
  cases action with
  | Left column =>
    have ⟨selected, moved⟩ := chosen
    have found := JoinSelect.selectedLeft selected
    rw [drop_read found]
    apply MergeTrace.left
    · simpa [found, JoinSelect.selectedMerge] using merge
    · simpa [selectedEquation, moved.1, moved.2.1] using later
  | Right column =>
    have ⟨selected, moved⟩ := chosen
    have found := JoinSelect.selectedRight selected
    rw [drop_read found]
    apply MergeTrace.right
    · simpa [found, JoinSelect.selectedMerge] using merge
    · simpa [selectedEquation, moved.1, moved.2.1] using later
  | Shared column other =>
    have ⟨selected, moved⟩ := chosen
    obtain ⟨l, sibling, r⟩ := JoinSelect.selectedShared selected
    have exactHandle : other = sibling.2 := by
      simp only [l, r, MergeAt] at selected
      exact selected.2.1
    subst other
    rw [drop_read l, drop_read r]
    apply MergeTrace.shared
    · simpa [l, r, JoinSelect.selectedMerge] using merge
    · simpa [moved.1, moved.2.1] using later
  | LeftConstraint term =>
    obtain ⟨_, _, _, moved⟩ := chosen
    simpa [selectedColumn, selectedEquation, moved.1, moved.2.1] using later
  | RightConstraint term =>
    obtain ⟨_, _, _, _, moved⟩ := chosen
    simpa [selectedColumn, selectedEquation, moved.1, moved.2.1] using later
  | Done => exact False.elim (pending rfl)

private def remainingGuards (c d : List Usize) (position : Position) : List ScopedId :=
  (c.drop position.left_constraint.val).map (false, ·) ++
    (d.drop position.right_constraint.val).map (true, ·)

private theorem add_constraint {left right : List NativeColumn} {c d : List Usize} {before after : Position}
    {action : columns.JoinAction} (chosen : ChoiceAt left right c d before after action) :
    remainingGuards c d before = selectedConstraint action ++ remainingGuards c d after := by
  cases action with
  | Left column | Right column | Shared column other =>
    obtain ⟨_, moved⟩ := chosen
    simp [remainingGuards, selectedConstraint, moved.2.2.1, moved.2.2.2]
  | LeftConstraint term =>
    obtain ⟨_, _, got, moved⟩ := chosen
    simp [remainingGuards, selectedConstraint, drop_read got, moved.2.2.1, moved.2.2.2]
  | RightConstraint term =>
    obtain ⟨_, _, noneLeft, got, moved⟩ := chosen
    simp [remainingGuards, selectedConstraint, drop_empty noneLeft, drop_read got, moved.2.2.1, moved.2.2.2]
  | Done =>
    obtain ⟨_, _, _, _, rfl⟩ := chosen
    rfl

/-- Each edge is a successful call of the same Rust join assembly step. -/
inductive Compiled {Space : Type} (native : assemble.Reserve Space) (left right : NativeAnswer) :
    Position → NativeDraft → NativeDraft → Prop where
  | done {before after : Position} {draft final : NativeDraft} :
    assemble.join native left right before draft = .ok (.Ok true, after, final) →
    Compiled native left right before draft final
  | next {before after : Position} {draft updated final : NativeDraft} :
    assemble.join native left right before draft = .ok (.Ok false, after, updated) →
    Compiled native left right after updated final →
    Compiled native left right before draft final

/-- Finishing the real assembly cursor yields the mathematical scoped
zipper and both original guard lists in their separate variable ranges. -/
theorem Compiled.exact {Space : Type} {native : assemble.Reserve Space} (law : Reserves native)
    {left right : NativeAnswer} {position : Position} {draft final : NativeDraft}
    (finished : Compiled native left right position draft final) :
    final.width.val = left.width.val + right.width.val ∧ ∃ cols eqs,
      MergeTrace (left.columns.val.drop position.left_column.val) (right.columns.val.drop position.right_column.val)
        cols eqs ∧
      final.terms.columns.val = draft.terms.columns.val ++ cols.map (toColumn left.width) ∧
      final.equations.val = draft.equations.val ++ eqs.map (toEquation left.width) ∧
      final.terms.constraints.val = draft.terms.constraints.val ++
        (remainingGuards left.constraints.val right.constraints.val position).map (toView left.width) := by
  induction finished with
  | @done before after draft final ran =>
    have certified := join_spec native law left right before draft
    rw [ran, WP.spec_ok] at certified
    obtain ⟨width, action, chosen, ready, wrote⟩ := certified
    have completed : action = .Done := by cases action <;> first | rfl | exact Bool.noConfusion ready
    subst action
    obtain ⟨l, r, c, d, _⟩ := chosen
    refine ⟨width, [], [], ?_, ?_, ?_, ?_⟩
    · rw [drop_empty l, drop_empty r]
      exact .finished
    · exact wrote.1
    · exact wrote.2.2
    · simpa [remainingGuards, drop_empty c, drop_empty d, Written, selectedConstraint] using wrote.2.1
  | @next before after draft updated final ran rest ih =>
    have certified := join_spec native law left right before draft
    rw [ran, WP.spec_ok] at certified
    obtain ⟨_, action, chosen, ongoing, wrote⟩ := certified
    have live : action ≠ .Done := by
      rintro rfl
      exact Bool.noConfusion ongoing
    obtain ⟨width, cols, eqs, traced, kept, paired, guards⟩ := ih
    refine ⟨width, selectedColumn action ++ cols, selectedEquation action ++ eqs,
      add_selection chosen live traced, ?_, ?_, ?_⟩
    · rw [kept, wrote.1, List.map_append, List.append_assoc]
    · rw [paired, wrote.2.2, List.map_append, List.append_assoc]
    · have expected := add_constraint chosen
      rw [guards, wrote.2.1, expected, List.map_append, List.append_assoc]

def decodedDraft (term : NativeView → RwLog.Pat) (native : NativeDraft) : RwLogAnswers.Draft :=
  ⟨⟨native.terms.columns.val.map fun (slot, view) => (slot.val, term view),
    native.terms.constraints.val.map term⟩,
    native.equations.val.map fun (left, right) => (term left, term right)⟩

/-- Both operands are captured before assembly. Every saved column and
constraint uses the corresponding interpretation of the same arena. -/
structure InputsAt (left right : NativeAnswer) (lhs rhs : RwLogAnswers.Row)
    (term : NativeView → RwLog.Pat) where
  lhsScope : lhs.Supported (· < left.width.val)
  lhsColumns : left.columns.val.map (decodeColumn fun id => term ⟨id, 0#usize⟩) = lhs.columns
  rhsColumns : right.columns.val.map (decodeColumn fun id => term ⟨id, left.width⟩) =
    (rhs.rename (left.width.val + ·)).columns
  lhsConstraints : left.constraints.val.map (fun id => term ⟨id, 0#usize⟩) = lhs.constraints
  rhsConstraints : right.constraints.val.map (fun id => term ⟨id, left.width⟩) =
    (rhs.rename (left.width.val + ·)).constraints

def firstPosition : Position := ⟨0#usize, 0#usize, 0#usize, 0#usize⟩

/-- The completed native draft is semantically the join of both captured
rows. It can be handed to the same solver as a primitive equation. -/
theorem Compiled.decoded_exact {Space : Type} {native : assemble.Reserve Space} (law : Reserves native)
    {left right : NativeAnswer} {draft final : NativeDraft}
    (finished : Compiled native left right firstPosition draft final)
    (empty : draft.terms.columns.val = [] ∧ draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (lhs rhs : RwLogAnswers.Row) (term : NativeView → RwLog.Pat) (inputs : InputsAt left right lhs rhs term)
    (meaning : RwLog.Interp) (external : Assignment) :
    (decodedDraft term final).ValidInterp meaning external ↔ lhs.ValidInterp meaning external ∧ rhs.ValidInterp meaning external := by
  obtain ⟨_, cols, eqs, ran, copied, paired, retained⟩ := finished.exact law
  have columns : MergeTrace left.columns.val right.columns.val cols eqs := by simpa [firstPosition] using ran
  let dl : Usize → RwLog.Pat := fun id => term ⟨id, 0#usize⟩
  let dr : Usize → RwLog.Pat := fun id => term ⟨id, left.width⟩
  have reads (id : ScopedId) : term (toView left.width id) = decodeScope dl dr id := by
    obtain ⟨rightSide, handle⟩ := id
    cases rightSide <;> rfl
  have guards : final.terms.constraints.val.map term = lhs.constraints ++
      (rhs.rename (left.width.val + ·)).constraints := by
    rw [retained, empty.2.2, List.nil_append]
    simpa [remainingGuards, firstPosition, List.map_append, List.map_map, toView, Function.comp_def] using
      congrArg₂ List.append inputs.lhsConstraints inputs.rhsConstraints
  have shape : decodedDraft term final = mergeDraft lhs rhs left.width.val cols eqs dl dr := by
    unfold decodedDraft mergeDraft
    apply congrArg₂ RwLogAnswers.Draft.mk
    · apply congrArg₂ RwLogAnswers.Row.mk
      · rw [copied, empty.1, List.nil_append, List.map_map]
        apply List.map_congr_left
        rintro ⟨slot, id⟩ _
        simp [toColumn, decodeProjected, reads]
      · exact guards
    · rw [paired, empty.2.1, List.nil_append, List.map_map]
      apply List.map_congr_left
      rintro ⟨a, b⟩ _
      simp [toEquation, decodeEquation, reads]
  rw [shape]
  have selected := columns.decoded dl dr
  have leftRead : left.columns.val.map (decodeColumn dl) = lhs.columns := inputs.lhsColumns
  have rightRead : right.columns.val.map (decodeColumn dr) = (rhs.rename (left.width.val + ·)).columns :=
    inputs.rhsColumns
  rw [leftRead, rightRead] at selected
  exact join_exact_interp meaning lhs rhs left.width.val external inputs.lhsScope _ _ selected

/-- The live column assembler and answer-job controller agree on the draft.
When matching and readback finish, the result denotes the conjunction of
the captured inputs, including when it is empty. -/
theorem ready_assembled_join {Space S Reg M R Native : Type}
    {storage : assemble.Reserve Space} (reserves : Reserves storage)
    {left right : NativeAnswer} {draft ready : NativeDraft}
    (compiled : Compiled storage left right firstPosition draft ready)
    (empty : draft.terms.columns.val = [] ∧ draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (lhs rhs : RwLogAnswers.Row) (term : NativeView → RwLog.Pat) (inputs : InputsAt left right lhs rhs term)
    (native : solve.DraftSolver S Reg M R Native) (model : SolveFlow.DraftAt S Reg M R Native)
    (meaning : RwLog.Interp) (law : SolveFlow.SolverAtInterp native model meaning)
    {first pending : solve.SolvePhase Reg M R} {initial current : S} {steps : Nat}
    (began : SolveFlow.PhaseAt model (decodedDraft term ready) initial first)
    (run : SolveFlow.Pauses native initial first steps current pending) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) → ∀ external,
        SolveFlow.ObservesInterp model meaning after value external ↔ lhs.ValidInterp meaning external ∧ rhs.ValidInterp meaning external ⦄ := by
  apply SolveFlow.ready_observes_interp native model meaning _ law began run
  exact compiled.decoded_exact reserves empty lhs rhs term inputs meaning

end RwLogAnswers.JoinAssembly
