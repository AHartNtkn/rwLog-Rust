import RwLogVerified.NativeJoinAssembly

/-! The actual native join captures both input rows and advances the
verified zipper one charged AnswerJob step at a time. -/

namespace RwLogVerified.NativeJoinJob

open Aeneas Aeneas.Std Result RwLog rwlog_native_answers
open RwLogAnswers
open NativeJoinAssembly (Position NativeDraft NativeView Compiled reserve firstPosition)
open NativeEquation (Arena)

def selection (left right : Answer) (position : Position) (draft : NativeDraft) : Select :=
  { row := left
    operation := .Join right position.right_column position.right_constraint
    column := position.left_column
    constraint := position.left_constraint
    draft }

def initialDraft (left : Answer) : NativeDraft := { NativeEquation.initialDraft with width := left.width }

theorem start_join (left right : Answer) :
    AnswerJob.start_join left right =
      .ok ⟨.Select (selection left right firstPosition (initialDraft left))⟩ := by
  apply AnswerJob.start_join_fields left right left NativeEquation.initialDraft (StdStorage.arc_deref _)
  simp [NativeEquation.initialDraft, rwlog_native_answers.Draft.Insts.CoreDefaultDefault.default,
    rwlog_native_answers.Terms.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
  apply UScalar.eq_of_val_eq
  rfl

def initialUnbound (terms : Terms) (width : Usize) : Readback :=
  let initial := NativeEquation.initialReadback terms (alloc.vec.Vec.new _)
  { initial with output := { initial.output with reifier := { initial.output.reifier with
      store := { initial.output.reifier.store with scope := .Unbound width } } } }

theorem next_readback (draft : NativeDraft) (noEquations : draft.equations.val = []) :
    Draft.next draft = .ok (.Solve (.Read (initialUnbound draft.terms draft.width))) := by
  simp [Draft.next, alloc.vec.Vec.is_empty, noEquations, Readback.new, Reifier.new,
    rwlog_native_graph.arena.Arena.new, std.collections.hash.set.HashSetTRandomStateGlobal.new,
    std.collections.hash.map.HashMapKVRandomStateGlobal.new, native_storage.Index.new,
    native_storage.Model.new, readback.RowCursor.Insts.CoreDefaultDefault.default, Answer.unit,
    initialUnbound, NativeEquation.initialReadback]

theorem next_allocate (draft : NativeDraft) (nonempty : draft.equations.val ≠ []) :
    Draft.next draft = .ok (.Solve (.Allocate (draft, alloc.vec.Vec.new _))) := by
  simp [Draft.next, alloc.vec.Vec.is_empty, nonempty]

private theorem assemble_step (arena : Arena) (left right : Answer) (position : Position)
    (draft updated : NativeDraft) (after : Position) (complete : Bool)
    (called : assemble.join reserve left right position draft = .ok (.Ok complete, after, updated)) :
    let selected := selection left right position draft
    if complete then
      ∀ phase, Draft.next updated = .ok phase →
        AnswerJob.step ⟨.Select selected⟩ arena = .ok (.Ok (.Pending ⟨phase⟩), arena)
    else
      AnswerJob.step ⟨.Select selected⟩ arena =
        .ok (.Ok (.Pending ⟨.Select (selection left right after updated)⟩), arena) := by
  cases complete
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact AnswerJob.select_result arena _ (.Ok (.Select (selection left right after updated))) (by
      simp [Select.step, selection, StdStorage.arc_deref, called, core.result.Result.Insts.CoreOpsTry.branch])
  · simp only [↓reduceIte]
    intro phase next
    exact AnswerJob.select_result arena _ (.Ok phase) (by
      simp [Select.step, selection, StdStorage.arc_deref, called, core.result.Result.Insts.CoreOpsTry.branch, next])

/-- A successful selection trace follows the extracted AnswerJob itself.
Every credit may use a newer compatible arena; selection touches no arena
fields, and each observed call retains its own arena exactly. -/
inductive Trace (left right : Answer) : Position → NativeDraft → Phase → Prop where
  | finish {before : Position} {draft : NativeDraft} {target : Phase} (arena : Arena)
      (solving : ∃ phase, target = .Solve phase)
      (returned : AnswerJob.step ⟨.Select (selection left right before draft)⟩ arena =
        .ok (.Ok (.Pending ⟨target⟩), arena)) : Trace left right before draft target
  | step {before after : Position} {draft updated : NativeDraft} {target : Phase} (arena : Arena)
      (returned : AnswerJob.step ⟨.Select (selection left right before draft)⟩ arena =
        .ok (.Ok (.Pending ⟨.Select (selection left right after updated)⟩), arena))
      (later : Trace left right after updated target) : Trace left right before draft target

private theorem step_assembled (arena : Arena) (left right : Answer) (before : Position)
    (draft : NativeDraft) (phase : Phase)
    (returned : AnswerJob.step ⟨.Select (selection left right before draft)⟩ arena =
      .ok (.Ok (.Pending ⟨phase⟩), arena)) :
    (∃ after updated, assemble.join reserve left right before draft = .ok (.Ok false, after, updated) ∧
        phase = .Select (selection left right after updated)) ∨
      (∃ after final, assemble.join reserve left right before draft = .ok (.Ok true, after, final) ∧
        Draft.next final = .ok phase ∧ ∃ working, phase = .Solve working) := by
  obtain ⟨⟨result, after, updated⟩, called, _⟩ :=
    result_exact (NativeJoinAssembly.join_spec left right before draft)
  cases result with
  | Err error =>
    simp [AnswerJob.step, Select.step, selection, StdStorage.arc_deref, called,
      core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at returned
  | Ok complete =>
    cases complete
    · have expected := assemble_step arena left right before draft updated after false called
      change AnswerJob.step _ _ = _ at expected
      rw [expected] at returned
      exact .inl ⟨after, updated, called, by simpa using returned.symm⟩
    · have expected := assemble_step arena left right before draft updated after true called
      by_cases empty : updated.equations.val = []
      · have next := next_readback updated empty
        have exactStep := expected _ next
        rw [exactStep] at returned
        have target : phase = .Solve (.Read (initialUnbound updated.terms updated.width)) := by
          simpa using returned.symm
        exact .inr ⟨after, updated, called, target ▸ next, _, target⟩
      · have next := next_allocate updated empty
        have exactStep := expected _ next
        rw [exactStep] at returned
        have target : phase = .Solve (.Allocate (updated, alloc.vec.Vec.new _)) := by
          simpa using returned.symm
        exact .inr ⟨after, updated, called, target ▸ next, _, target⟩

private theorem selection_inj {left right : Answer} {a b : Position} {c d : NativeDraft}
    (same : selection left right a c = selection left right b d) : a = b ∧ c = d := by
  obtain ⟨al, ar, ac, ad⟩ := a
  obtain ⟨bl, br, bc, bd⟩ := b
  simp [selection] at same
  aesop

theorem Trace.compiled {left right : Answer} {before : Position} {draft : NativeDraft} {phase : Phase}
    (trace : Trace left right before draft phase) :
    ∃ final, Compiled left right before draft final ∧ Draft.next final = .ok phase := by
  induction trace with
  | finish arena solving returned =>
    obtain ⟨work, rfl⟩ := solving
    rcases step_assembled arena left right _ _ _ returned with ⟨_, _, _, impossible⟩ |
      ⟨_, final, complete, next, _⟩
    · cases impossible
    · exact ⟨final, .done complete, next⟩
  | step arena returned _ ih =>
    obtain ⟨final, later, next⟩ := ih
    rcases step_assembled arena left right _ _ _ returned with ⟨_, _, complete, retained⟩ |
      ⟨_, _, _, _, _, impossible⟩
    · have same : _ = _ := Phase.Select.inj retained
      obtain ⟨rfl, rfl⟩ := selection_inj same
      exact ⟨final, .next complete later, next⟩
    · cases impossible

private theorem merge_support {left right : List NativeColumn} {cols : List ScopedColumn}
    {eqs : List ScopedEquation} (trace : MergeTrace left right cols eqs)
    (admitted : ScopedId → Prop)
    (lhs : ∀ col ∈ left, admitted (false, col.2))
    (rhs : ∀ col ∈ right, admitted (true, col.2)) :
    (∀ col ∈ cols, admitted col.2) ∧
      ∀ eq ∈ eqs, admitted eq.1 ∧ admitted eq.2 := by
  induction trace with
  | finished => simp
  | @left l ls rs out eqs _ _ ih =>
    obtain ⟨columns, equations⟩ := ih (fun col member => lhs col (List.mem_cons_of_mem _ member)) rhs
    refine ⟨?_, equations⟩
    intro col member
    rcases List.mem_cons.mp member with rfl | retained
    · exact lhs l (by simp)
    · exact columns col retained
  | @right r ls rs out eqs _ _ ih =>
    obtain ⟨columns, equations⟩ := ih lhs (fun col member => rhs col (List.mem_cons_of_mem _ member))
    refine ⟨?_, equations⟩
    intro col member
    rcases List.mem_cons.mp member with rfl | retained
    · exact rhs r (by simp)
    · exact columns col retained
  | @shared l r ls rs out eqs _ _ ih =>
    obtain ⟨columns, equations⟩ := ih (fun col member => lhs col (List.mem_cons_of_mem _ member))
      (fun col member => rhs col (List.mem_cons_of_mem _ member))
    constructor
    · intro col member
      rcases List.mem_cons.mp member with rfl | retained
      · exact lhs l (by simp)
      · exact columns col retained
    · intro eq member
      rcases List.mem_cons.mp member with rfl | retained
      · exact ⟨lhs l (by simp), rhs r (by simp)⟩
      · exact equations eq retained

open RuntimeRowArena (Captured decode meaning)
open NativeObservation (rowFields termSlice)
open RwLogAnswers.ScopeAssembly (inputRow)

def At (arena : Arena) (names : Nat → Sym) (width : Nat) (view : NativeView) : Prop :=
  ∃ pattern, Runtime.Term.TermAt (termSlice arena) names width
    (RuntimeRowArena.viewOf (NativeEquation.viewFields view)) pattern

structure Prepared (arena : Arena) (names : Nat → Sym) (left right : Answer) (draft : NativeDraft) : Prop where
  width : draft.width.val = left.width.val + right.width.val
  columns : ∀ column ∈ draft.terms.columns.val, At arena names draft.width.val column.2
  guards : ∀ guard ∈ draft.terms.constraints.val, At arena names draft.width.val guard
  equations : ∀ pair ∈ draft.equations.val, At arena names draft.width.val pair.1 ∧ At arena names draft.width.val pair.2
  exact : ∀ M σ, NativeEquation.Draft.denote M arena names draft σ ↔
    meaning M (termSlice arena) names (rowFields left) σ ∧ meaning M (termSlice arena) names (rowFields right) σ

/-- The zipper separates the original scopes by using a fixed left-width
offset on the right. Computational guards stay attached to both rows. -/
theorem prepared_compiled (arena : Arena) (names : Nat → Sym) (left right : Answer)
    (lhs : Captured (termSlice arena) names (rowFields left))
    (rhs : Captured (termSlice arena) names (rowFields right))
    (draft : NativeDraft)
    (compiled : Compiled left right firstPosition (initialDraft left) draft) :
    Prepared arena names left right draft := by
  obtain ⟨width, cols, eqs, traced, writtenColumns, writtenEquations, writtenGuards⟩ := compiled.exact
  have room : draft.width.val ≤ 2^UScalarTy.Usize.numBits :=
    Nat.le_of_lt (by simpa [UScalarTy.Usize_numBits_eq] using draft.width.bv.isLt)
  have roomSum : left.width.val + right.width.val ≤ 2^UScalarTy.Usize.numBits := width ▸ room
  have leftAt (handle : Usize) (present : RuntimeRowArena.InRow (rowFields left) handle) :
      At arena names draft.width.val (NativeJoinAssembly.toView left.width (false, handle)) := by
    obtain ⟨pattern, read⟩ := lhs handle present
    exact ⟨pattern, read.widen (by change left.width.val ≤ draft.width.val; omega) room⟩
  have rightAt (handle : Usize) (present : RuntimeRowArena.InRow (rowFields right) handle) :
      At arena names draft.width.val (NativeJoinAssembly.toView left.width (true, handle)) := by
    obtain ⟨pattern, read⟩ := rhs handle present
    exact ⟨pattern.rename (left.width.val + ·),
      read.relocate left.width left.width.val (by simp) (by change left.width.val + right.width.val ≤ draft.width.val; omega) room⟩
  have exactTrace : MergeTrace left.columns.val right.columns.val cols eqs := by
    simpa [firstPosition] using traced
  obtain ⟨typedColumns, typedEquations⟩ := merge_support exactTrace
    (fun id => At arena names draft.width.val (NativeJoinAssembly.toView left.width id))
    (fun column member => leftAt column.2 (.inl ⟨column.1, member⟩))
    (fun column member => rightAt column.2 (.inl ⟨column.1, member⟩))
  have actualColumns : draft.terms.columns.val = cols.map (NativeJoinAssembly.toColumn left.width) := by
    simpa [initialDraft, NativeEquation.initialDraft] using writtenColumns
  have actualEquations : draft.equations.val = eqs.map (NativeJoinAssembly.toEquation left.width) := by
    simpa [initialDraft, NativeEquation.initialDraft] using writtenEquations
  have actualGuards : draft.terms.constraints.val = left.constraints.val.map (fun term => ⟨term, 0#usize⟩) ++
      right.constraints.val.map (fun term => ⟨term, left.width⟩) := by
    simpa [NativeJoinAssembly.remainingGuards, NativeJoinAssembly.positionOf, firstPosition,
      initialDraft, NativeEquation.initialDraft, NativeJoinAssembly.toView, List.map_append, List.map_map,
      Function.comp_def] using writtenGuards
  refine ⟨width, ?_, ?_, ?_, ?_⟩
  · intro column stored
    obtain ⟨selected, member, rfl⟩ := List.mem_map.mp (actualColumns ▸ stored)
    exact typedColumns selected member
  · intro guard stored
    rcases List.mem_append.mp (actualGuards ▸ stored) with l | r
    · obtain ⟨term, member, rfl⟩ := List.mem_map.mp l
      exact leftAt term (.inr member)
    · obtain ⟨term, member, rfl⟩ := List.mem_map.mp r
      exact rightAt term (.inr member)
  · intro equation stored
    obtain ⟨selected, member, rfl⟩ := List.mem_map.mp (actualEquations ▸ stored)
    exact typedEquations selected member
  · intro M σ
    let read := decode (termSlice arena) names (left.width.val + right.width.val)
    let readNative (view : NativeView) := read (NativeEquation.viewFields view)
    have inputs := RuntimeRowArena.join_inputs lhs rhs roomSum
    have semantic := compiled.decoded_exact
      (by simp [initialDraft, NativeEquation.initialDraft])
      (inputRow (rowFields left) read) (inputRow (rowFields right) read) readNative inputs M σ
    have sameDraft : NativeEquation.Draft.decoded arena names draft =
        NativeJoinAssembly.decodedDraft readNative draft := by
      unfold NativeEquation.Draft.decoded NativeJoinAssembly.decodedDraft
      rw [width]
    have leftRetained := lhs.decode_stable (PrefixAt.refl _) (rowFields left).width.val
      (left.width.val + right.width.val) (Nat.le_refl _) (by change left.width.val ≤ _; omega)
      (by change left.width.val ≤ _; omega) roomSum
    have rightRetained := rhs.decode_stable (PrefixAt.refl _) (rowFields right).width.val
      (left.width.val + right.width.val) (Nat.le_refl _) (by change right.width.val ≤ _; omega)
      (by change right.width.val ≤ _; omega) roomSum
    unfold NativeEquation.Draft.denote meaning
    rw [sameDraft, leftRetained, rightRetained]
    exact semantic

/-- A real native joining trace preserves both captured operands exactly
and installs its proven draft into the live matcher or unbound reifier. -/
theorem prepared (arena : Arena) (names : Nat → Sym) (left right : Answer) (job : AnswerJob) (target : Phase)
    (lhs : Captured (termSlice arena) names (rowFields left))
    (rhs : Captured (termSlice arena) names (rowFields right))
    (started : AnswerJob.start_join left right = .ok job)
    (trace : ∃ position draft, job.phase = .Select (selection left right position draft) ∧
      Trace left right position draft target) :
    ∃ draft, Prepared arena names left right draft ∧
      if draft.equations.val = [] then target = .Solve (.Read (initialUnbound draft.terms draft.width))
      else target = .Solve (.Allocate (draft, alloc.vec.Vec.new _)) := by
  rw [start_join left right] at started
  have initial := congrArg AnswerJob.phase (Result.ok_injective started)
  obtain ⟨position, blank, observed, service⟩ := trace
  have same := Phase.Select.inj (initial.trans observed)
  obtain ⟨rfl, rfl⟩ := selection_inj same
  obtain ⟨draft, compiled, installed⟩ := service.compiled
  refine ⟨draft, prepared_compiled arena names left right lhs rhs draft compiled, ?_⟩
  split
  · rename_i empty
    rw [next_readback draft empty] at installed
    exact (Result.ok_injective installed).symm
  · rename_i nonempty
    rw [next_allocate draft nonempty] at installed
    exact (Result.ok_injective installed).symm

end RwLogVerified.NativeJoinJob
