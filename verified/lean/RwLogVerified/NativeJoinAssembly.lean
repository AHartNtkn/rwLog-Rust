import RwLogVerified.NativeEquation
import RwLogAnswers.JoinAssembly

/-! The public native answer job uses the checked scoped column zipper.
The extraction of the complete native job has its own Rust constructor
types, which are read into the established zipper specification. -/

namespace RwLogVerified.NativeJoinAssembly

open Aeneas Aeneas.Std Result alloc.vec rwlog_native_answers RwLog
open RwLogAnswers
open RwLogAnswers.JoinSelect (ChoiceAt Advanced selectedLeft selectedRight selectedShared)

abbrev Position := columns.JoinPosition
abbrev NativeView := rwlog_native_answers.rwlog_term.view.View
abbrev NativeDraft := rwlog_native_answers.Draft
abbrev NativeAnswer := rwlog_native_answers.Answer
noncomputable abbrev reserve := CheckedReserve.Insts.Rwlog_answersAssembleReserve

def positionOf (p : Position) : rwlog_answers.columns.JoinPosition :=
  ⟨p.left_column, p.right_column, p.left_constraint, p.right_constraint⟩

def actionOf : columns.JoinAction → rwlog_answers.columns.JoinAction
  | .Left col => .Left col
  | .Right col => .Right col
  | .Shared col other => .Shared col other
  | .LeftConstraint term => .LeftConstraint term
  | .RightConstraint term => .RightConstraint term
  | .Done => .Done

private def mergeOf : columns.Merge → rwlog_answers.columns.Merge
  | .Left col => .Left col
  | .Right col => .Right col
  | .Shared col other => .Shared col other
  | .End => .End

private theorem native_merge_spec (left right : Option NativeColumn) :
    columns.merge left right ⦃ selected => MergeAt left right (mergeOf selected) ⦄ := by
  cases left with
  | none =>
    cases right with
    | none => exact (WP.spec_ok _).mpr trivial
    | some r => exact (WP.spec_ok _).mpr rfl
  | some left =>
    cases right with
    | none => exact (WP.spec_ok _).mpr rfl
    | some right =>
      rcases left with ⟨l, lt⟩
      rcases right with ⟨r, rt⟩
      change (if l < r then ok (.Left (l, lt)) else
        if l = r then ok (.Shared (l, lt) rt) else ok (.Right (r, rt))) ⦃ selected =>
          MergeAt (some (l, lt)) (some (r, rt)) (mergeOf selected) ⦄
      split
      · exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac⟩
      · split
        · exact (WP.spec_ok _).mpr ⟨rfl, rfl, by scalar_tac⟩
        · exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac⟩

private theorem selectedEnd {l r : Option NativeColumn} (chosen : MergeAt l r .End) : l = none ∧ r = none := by
  cases l <;> cases r <;> simp_all [MergeAt]

theorem read_at_spec {A : Type} (copy : core.marker.Copy A) (items : Slice A) (index : Usize) :
    columns.read_at copy items index ⦃ found => found = items.val[index.val]? ⦄ := by
  rw [columns.read_at]
  split
  · have inside : index.val < items.val.length := by scalar_tac
    step with Slice.index_usize_spec items index inside as ⟨value, selected⟩
    rw [List.getElem?_eq_getElem inside, selected]
  · exact (WP.spec_ok _).mpr (List.getElem?_eq_none (by scalar_tac)).symm

theorem select_join_spec (left right : Slice NativeColumn) (c d : Slice Usize) (before : Position) :
    columns.select_join left right c d before ⦃ action after =>
      ChoiceAt left.val right.val c.val d.val (positionOf before) (positionOf after) (actionOf action) ⦄ := by
  rw [columns.select_join]
  step with read_at_spec _ left before.left_column as ⟨lhs, l⟩
  step with read_at_spec _ right before.right_column as ⟨rhs, r⟩
  subst lhs rhs
  step with native_merge_spec left.val[before.left_column.val]? right.val[before.right_column.val]?
    as ⟨choice, known⟩
  cases choice with
  | Left column =>
    have inside := (List.getElem?_eq_some_iff.mp (selectedLeft known)).1
    step with Usize.add_spec (x := before.left_column) (y := 1#usize) (by scalar_tac) as ⟨l, advanced⟩
    exact ⟨known, by simp [Advanced, positionOf, advanced]⟩
  | Right column =>
    have inside := (List.getElem?_eq_some_iff.mp (selectedRight known)).1
    step with Usize.add_spec (x := before.right_column) (y := 1#usize) (by scalar_tac) as ⟨r, advanced⟩
    exact ⟨known, by simp [Advanced, positionOf, advanced]⟩
  | Shared column other =>
    obtain ⟨l, next, r⟩ := selectedShared known
    have withinL := (List.getElem?_eq_some_iff.mp l).1
    have withinR := (List.getElem?_eq_some_iff.mp r).1
    step with Usize.add_spec (x := before.left_column) (y := 1#usize) (by scalar_tac) as ⟨liftL, advancedL⟩
    step with Usize.add_spec (x := before.right_column) (y := 1#usize) (by scalar_tac) as ⟨liftR, advancedR⟩
    exact ⟨known, by simp [Advanced, positionOf, advancedL, advancedR]⟩
  | End =>
    obtain ⟨noLeft, noRight⟩ := selectedEnd known
    step with read_at_spec _ c before.left_constraint as ⟨found, read⟩
    subst found
    cases nextC : c.val[before.left_constraint.val]? with
    | some item =>
      have inside := (List.getElem?_eq_some_iff.mp nextC).1
      step with Usize.add_spec (x := before.left_constraint) (y := 1#usize) (by scalar_tac) as ⟨added, advanced⟩
      exact ⟨noLeft, noRight, nextC, by simp [Advanced, positionOf, advanced]⟩
    | none =>
      step with read_at_spec _ d before.right_constraint as ⟨found, read⟩
      subst found
      cases nextD : d.val[before.right_constraint.val]? with
      | some item =>
        have inside := (List.getElem?_eq_some_iff.mp nextD).1
        step with Usize.add_spec (x := before.right_constraint) (y := 1#usize) (by scalar_tac) as ⟨added, advanced⟩
        exact ⟨noLeft, noRight, nextC, nextD, by simp [Advanced, positionOf, advanced]⟩
      | none =>
        exact (WP.spec_ok _).mpr ⟨noLeft, noRight, nextC, nextD, rfl⟩

private theorem reserve_keeps {T : Type} (items : alloc.vec.Vec T) :
    CheckedReserve.Insts.Rwlog_answersAssembleReserve.reserve items ⦃
      out => out.2 = items ⦄ := by
  obtain ⟨status, stored⟩ := StdStorage.reserve_payload .vector T items items.val.length 1#usize
  cases status <;>
    simp [CheckedReserve.Insts.Rwlog_answersAssembleReserve.reserve, alloc.vec.Vec.try_reserve,
      stored, core.result.Result.is_ok, WP.spec_ok]

theorem push_exact {T : Type} (items : alloc.vec.Vec T) (item : T) :
    assemble.push CheckedReserve.Insts.Rwlog_answersAssembleReserve items item ⦃ out =>
      match out.1 with
      | .Ok _ => out.2.val = items.val ++ [item]
      | .Err error => error = .Capacity ∧ out.2 = items ⦄ := by
  unfold assemble.push
  dsimp only
  split
  · exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  · rename_i room
    step with reserve_keeps items as ⟨reserved, buffer, unchanged⟩
    subst buffer
    split
    · have fits : items.val.length < Usize.max := by scalar_tac
      step with alloc.vec.Vec.push_spec items item fits as ⟨stored, appended⟩
      exact appended
    · exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩

def toView (offset : Usize) (id : ScopedId) : NativeView :=
  ⟨id.2, if id.1 then offset else 0#usize⟩

def toColumn (offset : Usize) (column : ScopedColumn) : Usize × NativeView :=
  (column.1, toView offset column.2)

def toEquation (offset : Usize) (pair : ScopedEquation) : NativeView × NativeView :=
  (toView offset pair.1, toView offset pair.2)

open RwLogAnswers.JoinAssembly (selectedColumn selectedEquation selectedConstraint Finished)

def Written (offset : Usize) (before after : NativeDraft) (action : columns.JoinAction) : Prop :=
  after.terms.columns.val = before.terms.columns.val ++ (selectedColumn (actionOf action)).map (toColumn offset) ∧
  after.terms.constraints.val =
    before.terms.constraints.val ++ (selectedConstraint (actionOf action)).map (toView offset) ∧
  after.equations.val = before.equations.val ++ (selectedEquation (actionOf action)).map (toEquation offset)

def StepAt (left right : NativeAnswer) (before : Position) (draft : NativeDraft)
    (out : core.result.Result Bool AnswerError × Position × NativeDraft) : Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok complete => out.2.2.width.val = left.width.val + right.width.val ∧ ∃ action,
    ChoiceAt left.columns.val right.columns.val left.constraints.val right.constraints.val
      (positionOf before) (positionOf out.2.1) (actionOf action) ∧ complete = Finished (actionOf action) ∧ Written left.width draft out.2.2 action

theorem join_spec
    (left right : NativeAnswer) (position : Position) (draft : NativeDraft) :
    assemble.join reserve left right position draft ⦃ out => StepAt left right position draft out ⦄ := by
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
    step with select_join_spec left.columns.deref right.columns.deref left.constraints.deref
      right.constraints.deref position as ⟨action, ready, selected⟩
    have exactChoice : ChoiceAt left.columns.val right.columns.val left.constraints.val right.constraints.val
        (positionOf position) (positionOf ready) (actionOf action) := by simpa [Vec.deref] using selected
    cases action with
    | Left column =>
      obtain ⟨slot, term⟩ := column
      simp only [rwlog_native_answers.«at», Std.bind_ok]
      step with push_exact draft.terms.columns (slot, ⟨term, 0#usize⟩)
        as ⟨result, after, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok]
        exact ⟨size, .Left (slot, term), exactChoice, rfl, written, by simp [selectedConstraint, actionOf],
          by simp [selectedEquation, actionOf]⟩
    | Right column =>
      obtain ⟨slot, term⟩ := column
      simp only [rwlog_native_answers.«at», Std.bind_ok]
      step with push_exact draft.terms.columns (slot, ⟨term, left.width⟩)
        as ⟨result, after, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok]
        exact ⟨size, .Right (slot, term), exactChoice, rfl, written, by simp [selectedConstraint, actionOf],
          by simp [selectedEquation, actionOf]⟩
    | Shared column other =>
      obtain ⟨slot, term⟩ := column
      simp only [rwlog_native_answers.«at», Std.bind_ok]
      step with push_exact draft.terms.columns (slot, ⟨term, 0#usize⟩)
        as ⟨result, after, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
      | Ok =>
        simp only [Std.bind_ok]
        step with push_exact draft.equations (⟨term, 0#usize⟩, ⟨other, left.width⟩)
          as ⟨result, equations, paired⟩
        cases result with
        | Err =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
        | Ok =>
          simp only [Std.bind_ok, WP.spec_ok]
          exact ⟨size, .Shared (slot, term) other, exactChoice, rfl, written,
            by simp [selectedConstraint, actionOf], paired⟩
    | LeftConstraint term =>
      simp only [rwlog_native_answers.«at», Std.bind_ok]
      step with push_exact draft.terms.constraints ⟨term, 0#usize⟩
        as ⟨result, after, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok]
        exact ⟨size, .LeftConstraint term, exactChoice, rfl, by simp [selectedColumn, actionOf], written,
          by simp [selectedEquation, actionOf]⟩
    | RightConstraint term =>
      simp only [rwlog_native_answers.«at», Std.bind_ok]
      step with push_exact draft.terms.constraints ⟨term, left.width⟩
        as ⟨result, after, written⟩
      cases result with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAt]
      | Ok =>
        simp only [Std.bind_ok, WP.spec_ok]
        exact ⟨size, .RightConstraint term, exactChoice, rfl, by simp [selectedColumn, actionOf], written,
          by simp [selectedEquation, actionOf]⟩
    | Done =>
      exact (WP.spec_ok _).mpr ⟨size, .Done, exactChoice, rfl, by simp [Written, actionOf, selectedColumn,
        selectedConstraint, selectedEquation]⟩


private theorem drop_read {T : Type} {items : List T} {index : Nat} {item : T}
    (read : items[index]? = some item) : items.drop index = item :: items.drop (index + 1) := by
  obtain ⟨inside, atItem⟩ := List.getElem?_eq_some_iff.mp read
  rw [List.drop_eq_getElem_cons inside, atItem]

private theorem drop_empty {T : Type} {items : List T} {index : Nat} (read : items[index]? = none) :
    items.drop index = [] :=
  List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp read)

private theorem add_selection {left right : List NativeColumn} {c d : List Usize} {before after : rwlog_answers.columns.JoinPosition}
    {action : rwlog_answers.columns.JoinAction} (chosen : ChoiceAt left right c d before after action)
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

def remainingGuards (c d : List Usize) (position : rwlog_answers.columns.JoinPosition) : List ScopedId :=
  (c.drop position.left_constraint.val).map (false, ·) ++
    (d.drop position.right_constraint.val).map (true, ·)

private theorem add_constraint {left right : List NativeColumn} {c d : List Usize} {before after : rwlog_answers.columns.JoinPosition}
    {action : rwlog_answers.columns.JoinAction} (chosen : ChoiceAt left right c d before after action) :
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
inductive Compiled (left right : NativeAnswer) :
    Position → NativeDraft → NativeDraft → Prop where
  | done {before after : Position} {draft final : NativeDraft} :
    assemble.join reserve left right before draft = .ok (.Ok true, after, final) →
    Compiled left right before draft final
  | next {before after : Position} {draft updated final : NativeDraft} :
    assemble.join reserve left right before draft = .ok (.Ok false, after, updated) →
    Compiled left right after updated final →
    Compiled left right before draft final

/-- Finishing the real assembly cursor yields the mathematical scoped
zipper and both original guard lists in their separate variable ranges. -/
theorem Compiled.exact
    {left right : NativeAnswer} {position : Position} {draft final : NativeDraft}
    (finished : Compiled left right position draft final) :
    final.width.val = left.width.val + right.width.val ∧ ∃ cols eqs,
      MergeTrace (left.columns.val.drop position.left_column.val) (right.columns.val.drop position.right_column.val)
        cols eqs ∧
      final.terms.columns.val = draft.terms.columns.val ++ cols.map (toColumn left.width) ∧
      final.equations.val = draft.equations.val ++ eqs.map (toEquation left.width) ∧
      final.terms.constraints.val = draft.terms.constraints.val ++
        (remainingGuards left.constraints.val right.constraints.val (positionOf position)).map (toView left.width) := by
  induction finished with
  | @done before after draft final ran =>
    have certified := join_spec left right before draft
    rw [ran, WP.spec_ok] at certified
    obtain ⟨width, action, chosen, ready, wrote⟩ := certified
    have completed : action = .Done := by cases action <;> first | rfl | exact Bool.noConfusion ready
    subst action
    obtain ⟨l, r, c, d, _⟩ := chosen
    simp only [positionOf] at l r c d
    refine ⟨width, [], [], ?_, ?_, ?_, ?_⟩
    · rw [drop_empty l, drop_empty r]
      exact .finished
    · exact wrote.1
    · exact wrote.2.2
    · simpa [remainingGuards, positionOf, drop_empty c, drop_empty d, selectedConstraint, actionOf] using wrote.2.1
  | @next before after draft updated final ran rest ih =>
    have certified := join_spec left right before draft
    rw [ran, WP.spec_ok] at certified
    obtain ⟨_, action, chosen, ongoing, wrote⟩ := certified
    have live : actionOf action ≠ .Done := by
      intro complete
      rw [complete] at ongoing
      exact Bool.noConfusion ongoing
    obtain ⟨width, cols, eqs, traced, kept, paired, guards⟩ := ih
    refine ⟨width, selectedColumn (actionOf action) ++ cols, selectedEquation (actionOf action) ++ eqs,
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
theorem Compiled.decoded_exact
    {left right : NativeAnswer} {draft final : NativeDraft}
    (finished : Compiled left right firstPosition draft final)
    (empty : draft.terms.columns.val = [] ∧ draft.equations.val = [] ∧ draft.terms.constraints.val = [])
    (lhs rhs : RwLogAnswers.Row) (term : NativeView → RwLog.Pat) (inputs : JoinAssembly.InputsAt (NativeObservation.rowFields left) (NativeObservation.rowFields right) lhs rhs
      (fun view => term ⟨view.term, view.offset⟩))
    (meaning : RwLog.Interp) (external : Assignment) :
    (decodedDraft term final).ValidInterp meaning external ↔ lhs.ValidInterp meaning external ∧ rhs.ValidInterp meaning external := by
  obtain ⟨_, cols, eqs, ran, copied, paired, retained⟩ := finished.exact
  have columns : MergeTrace left.columns.val right.columns.val cols eqs := by simpa [firstPosition] using ran
  let dl : Usize → RwLog.Pat := fun id => term ⟨id, 0#usize⟩
  let dr : Usize → RwLog.Pat := fun id => term ⟨id, left.width⟩
  have reads (id : ScopedId) : term (toView left.width id) = decodeScope dl dr id := by
    obtain ⟨rightSide, handle⟩ := id
    cases rightSide <;> rfl
  have guards : final.terms.constraints.val.map term = lhs.constraints ++
      (rhs.rename (left.width.val + ·)).constraints := by
    rw [retained, empty.2.2, List.nil_append]
    simpa [remainingGuards, firstPosition, positionOf, NativeObservation.rowFields, List.map_append, List.map_map, toView, Function.comp_def] using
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

end RwLogVerified.NativeJoinAssembly
