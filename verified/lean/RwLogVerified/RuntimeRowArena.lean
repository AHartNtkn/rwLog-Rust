import RwLogAnswers.ScopeAssembly
import RwLogAnswers.Intern
import RwLogAnswers.RowReadback
import RwLogVerified.Runtime.Sorts.Filter

/-! A captured row is read in the same immutable arena as the answer
kernels. Joining rows changes only the view offset of the right operand. -/

namespace RwLogVerified.RuntimeRowArena

open Aeneas Aeneas.Std RwLog
open Runtime.Term (Node View TermAt term_unique)
open RwLogAnswers.JoinAssembly (NativeView NativeAnswer InputsAt)
open RwLogAnswers.ScopeAssembly (inputRow localView)
open RwLogAnswers.RowReadback (ColumnsScoped nativeRecorded)

def InRow (row : NativeAnswer) (term : Usize) : Prop :=
  (∃ slot, (slot, term) ∈ row.columns.val) ∨ term ∈ row.constraints.val

def Captured (nodes : Slice Node) (names : Nat → Sym) (row : NativeAnswer) : Prop :=
  ∀ term, InRow row term → ∃ pattern, TermAt nodes names row.width.val ⟨term, 0#usize⟩ pattern

def viewOf (view : NativeView) : View := ⟨view.term, view.offset⟩

open Classical in
noncomputable def decode (nodes : Slice Node) (names : Nat → Sym) (width : Nat)
    (view : NativeView) : Pat :=
  if h : ∃ pattern, TermAt nodes names width (viewOf view) pattern
  then Classical.choose h
  else .sym ""

def meaning (M : Interp) (nodes : Slice Node) (names : Nat → Sym) (row : NativeAnswer) :
    Set RwLogAnswers.Assignment :=
  (inputRow row (decode nodes names row.width.val)).ValidInterp M

theorem decode_eq {nodes : Slice Node} {names : Nat → Sym} {width : Nat} {view : NativeView} {pattern : Pat}
    (stored : TermAt nodes names width (viewOf view) pattern) :
    decode nodes names width view = pattern := by
  unfold decode
  rw [dite_eq_left ⟨pattern, stored⟩]
  exact term_unique (Classical.choose_spec _) stored

theorem Captured.retained {prior next : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (captured : Captured prior names row) (extension : RwLogAnswers.PrefixAt prior next) :
    Captured next names row := by
  intro term present
  obtain ⟨pattern, read⟩ := captured term present
  exact ⟨pattern, RwLogAnswers.TermAt.stable extension read⟩

/-- The compacted guard vector still uses the original scoped handles. -/
theorem compacted_guards_exact {nodes : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (captured : Captured nodes names row) (guards : alloc.vec.Vec Usize) (sorts : Sorts)
    (checked : Runtime.Sorts.Filter.CompactedAt sorts (fun id => decode nodes names row.width.val (localView id))
      (inputRow row (decode nodes names row.width.val)).columns row.constraints.val guards.val) :
    Captured nodes names {row with constraints := guards} ∧ ∀ external,
      (inputRow {row with constraints := guards} (decode nodes names row.width.val)).Valid sorts external ↔
        (inputRow row (decode nodes names row.width.val)).Valid sorts external := by
  refine ⟨?_, checked.2⟩
  intro term present
  rcases present with column | guard
  · exact captured term (.inl column)
  · exact captured term (.inr (checked.1.subset guard))

theorem Captured.decode_stable {prior next : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (captured : Captured prior names row) (extension : RwLogAnswers.PrefixAt prior next)
    (oldWidth newWidth : Nat) (fitsOld : row.width.val ≤ oldWidth) (fitsNew : row.width.val ≤ newWidth)
    (spaceOld : oldWidth ≤ 2^UScalarTy.Usize.numBits) (spaceNew : newWidth ≤ 2^UScalarTy.Usize.numBits) :
    inputRow row (decode prior names oldWidth) = inputRow row (decode next names newWidth) := by
  have preserves (term : Usize) (present : InRow row term) :
      decode prior names oldWidth (localView term) = decode next names newWidth (localView term) := by
    obtain ⟨pattern, read⟩ := captured term present
    exact (decode_eq (read.widen fitsOld spaceOld)).trans
      (decode_eq ((RwLogAnswers.TermAt.stable extension read).widen fitsNew spaceNew)).symm
  unfold inputRow
  apply congrArg₂ RwLogAnswers.Row.mk
  · apply List.map_congr_left
    rintro ⟨slot, term⟩ member
    exact congrArg (fun pattern => (slot.val, pattern)) (preserves term (.inl ⟨slot, member⟩))
  · exact List.map_congr_left (fun term member => preserves term (.inr member))

private theorem decode_visible_column {nodes : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (covered : ColumnsScoped nodes names (nativeRecorded row))
    (fits : row.visible_width.val ≤ row.width.val) {slot handle : Usize}
    (present : (slot, handle) ∈ row.columns.val) :
    TermAt nodes names row.visible_width.val (viewOf (localView handle))
      (decode nodes names row.width.val (localView handle)) := by
  obtain ⟨term, read⟩ := covered slot handle present
  have widened : TermAt nodes names row.width.val (viewOf (localView handle)) term :=
    read.in_scope fun index used => (read.variables_lt index used).trans_le fits
  rw [decode_eq widened]
  exact read

theorem visible_columns {nodes : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (covered : ColumnsScoped nodes names (nativeRecorded row)) (fits : row.visible_width.val ≤ row.width.val) :
    ∀ column ∈ (inputRow row (decode nodes names row.width.val)).columns,
      ∀ slot ∈ column.2.vars, slot < row.visible_width.val := by
  intro column present
  obtain ⟨⟨slot, handle⟩, stored, rfl⟩ := List.mem_map.mp present
  exact (decode_visible_column covered fits stored).variables_lt

/-- The live scope update moves the retained guard buffer. Its column
handles and each retained guard have the same reading in the smaller scope. -/
theorem project_visible {nodes : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (covered : ColumnsScoped nodes names (nativeRecorded row)) (fits : row.visible_width.val ≤ row.width.val)
    (captured : Captured nodes names row) (guards : alloc.vec.Vec Usize)
    (confined : ∀ handle ∈ guards.val, handle ∈ row.constraints.val ∧
      ∀ slot ∈ (decode nodes names row.width.val (localView handle)).vars, slot < row.visible_width.val) :
    rwlog_answers.Answer.project_visible row guards ⦃ result =>
      Captured nodes names result ∧ result.width = row.visible_width ∧
      inputRow result (decode nodes names result.width.val) =
        ⟨(inputRow row (decode nodes names row.width.val)).columns,
          guards.val.map (fun handle => decode nodes names row.width.val (localView handle))⟩ ⦄ := by
  rw [rwlog_answers.Answer.project_visible, WP.spec_ok]
  have guardAt (handle : Usize) (member : handle ∈ guards.val) :
      TermAt nodes names row.visible_width.val (viewOf (localView handle))
        (decode nodes names row.width.val (localView handle)) := by
    obtain ⟨input, supported⟩ := confined handle member
    obtain ⟨term, read⟩ := captured handle (.inr input)
    have same := decode_eq (view := localView handle) read
    rw [same] at supported ⊢
    exact read.in_scope supported
  refine ⟨?_, rfl, ?_⟩
  · intro handle present
    rcases present with ⟨slot, means⟩ | guard
    · exact ⟨_, decode_visible_column covered fits means⟩
    · exact ⟨_, guardAt handle guard⟩
  · unfold inputRow
    apply congrArg₂ RwLogAnswers.Row.mk
    · apply List.map_congr_left
      rintro ⟨slot, handle⟩ member
      exact congrArg (fun term => (slot.val, term)) (decode_eq (decode_visible_column covered fits member))
    · exact List.map_congr_left (fun handle member => decode_eq (guardAt handle member))

/-- Applying the projected guard buffer preserves the solver's exact
source-sort observation after the physical row shrinks its local width. -/
theorem project_visible_exact {nodes : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (covered : ColumnsScoped nodes names (nativeRecorded row)) (fits : row.visible_width.val ≤ row.width.val)
    (captured : Captured nodes names row) (guards : alloc.vec.Vec Usize) (sorts : Sorts)
    (confined : ∀ handle ∈ guards.val, handle ∈ row.constraints.val ∧
      ∀ slot ∈ (decode nodes names row.width.val (localView handle)).vars, slot < row.visible_width.val)
    (exactGuards : ∀ external,
      (⟨(inputRow row (decode nodes names row.width.val)).columns,
        guards.val.map (fun id => decode nodes names row.width.val (localView id))⟩ :
        RwLogAnswers.Row).Valid sorts external ↔
        (inputRow row (decode nodes names row.width.val)).Valid sorts external) :
    rwlog_answers.Answer.project_visible row guards ⦃ result =>
      Captured nodes names result ∧ result.width = row.visible_width ∧ ∀ external,
        (inputRow result (decode nodes names result.width.val)).Valid sorts external ↔
          (inputRow row (decode nodes names row.width.val)).Valid sorts external ⦄ := by
  apply WP.spec_mono (project_visible covered fits captured guards confined)
  intro result ⟨frame, width, rowEq⟩
  exact ⟨frame, width, fun external => rowEq ▸ exactGuards external⟩

theorem Captured.supported {nodes : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (captured : Captured nodes names row) (width : Nat) (fits : row.width.val ≤ width)
    (space : width ≤ 2^UScalarTy.Usize.numBits) :
    (inputRow row (decode nodes names width)).Supported (· < row.width.val) := by
  have bounds (term : Usize) (present : InRow row term) :
      ∀ slot ∈ (decode nodes names width (localView term)).vars, slot < row.width.val := by
    obtain ⟨pattern, read⟩ := captured term present
    rw [decode_eq (read.widen fits space)]
    exact read.variables_lt
  constructor
  · intro column present
    obtain ⟨⟨slot, term⟩, member, rfl⟩ := List.mem_map.mp present
    exact bounds term (.inl ⟨slot, member⟩)
  · intro condition present
    obtain ⟨term, member, rfl⟩ := List.mem_map.mp present
    exact bounds term (.inr member)

theorem Captured.shifted {nodes : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (captured : Captured nodes names row) (offset : Usize) (width : Nat)
    (fits : offset.val + row.width.val ≤ width) (space : width ≤ 2^UScalarTy.Usize.numBits)
    (term : Usize) (present : InRow row term) :
    decode nodes names width ⟨term, offset⟩ =
      (decode nodes names width (localView term)).rename (offset.val + ·) := by
  obtain ⟨pattern, read⟩ := captured term present
  rw [decode_eq (view := localView term) (read.widen (by omega) space)]
  exact decode_eq (read.relocate offset offset.val (by simp) fits space)

theorem functional_columns (row : NativeAnswer) (term : NativeView → Pat)
    (ordered : row.columns.val.Pairwise (fun a b => a.1.val < b.1.val)) :
    RwLogAnswers.ColumnFunctional (inputRow row term).columns := by
  intro first inFirst second inSecond same
  obtain ⟨a, readA, rfl⟩ := List.mem_map.mp inFirst
  obtain ⟨b, readB, rfl⟩ := List.mem_map.mp inSecond
  obtain ⟨i, hi, atA⟩ := List.getElem_of_mem readA
  obtain ⟨j, hj, atB⟩ := List.getElem_of_mem readB
  change a.1.val = b.1.val at same
  have index : i = j := by
    by_contra distinct
    rcases Nat.lt_or_gt_of_ne distinct with earlier | later
    · have lt := ordered.rel_getElem_of_lt hi hj earlier
      rw [atA, atB] at lt
      exact (Nat.ne_of_lt lt) same
    · have lt := ordered.rel_getElem_of_lt hj hi later
      rw [atB, atA] at lt
      exact (Nat.ne_of_lt lt) same.symm
  subst j
  rw [← atA, ← atB]

/-- The column and constraint reads of the join assembler follow from one
arena interpretation and two captured row bounds. -/
theorem join_inputs {nodes : Slice Node} {names : Nat → Sym} {left right : NativeAnswer}
    (lhs : Captured nodes names left) (rhs : Captured nodes names right)
    (space : left.width.val + right.width.val ≤ 2^UScalarTy.Usize.numBits) :
    let term := decode nodes names (left.width.val + right.width.val)
    InputsAt left right (inputRow left term) (inputRow right term) term := by
  dsimp only
  refine ⟨lhs.supported _ (by omega) space, rfl, ?_, rfl, ?_⟩
  · simp only [RwLogAnswers.Row.rename, RwLogAnswers.Row.transform, inputRow, List.map_map]
    apply List.map_congr_left
    rintro ⟨slot, handle⟩ member
    exact congrArg (fun pattern => (slot.val, pattern))
      (rhs.shifted left.width _ (Nat.le_refl _) space handle (.inl ⟨slot, member⟩))
  · simp only [RwLogAnswers.Row.rename, RwLogAnswers.Row.transform, inputRow, List.map_map]
    apply List.map_congr_left
    intro handle member
    exact rhs.shifted left.width _ (Nat.le_refl _) space handle (.inr member)

/-- The handles certified by the finished readback are the handles the
table will later decode and forward, within the output's own local scope. -/
theorem finished_readback {nodes : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (term : Usize → Pat)
    (handles : ∀ handle, InRow row handle → TermAt nodes names row.width.val ⟨handle, 0#usize⟩ (term handle)) :
    Captured nodes names row ∧
      inputRow row (decode nodes names row.width.val) = RwLogAnswers.RowReadback.decodeRow term (RwLogAnswers.RowReadback.nativeRecorded row) := by
  refine ⟨fun handle found => ⟨term handle, handles handle found⟩, ?_⟩
  unfold inputRow RwLogAnswers.RowReadback.decodeRow RwLogAnswers.RowReadback.nativeRecorded
  apply congrArg₂ RwLogAnswers.Row.mk
  · apply List.map_congr_left
    rintro ⟨slot, handle⟩ member
    exact congrArg (fun pattern => (slot.val, pattern)) (decode_eq (handles handle (.inl ⟨slot, member⟩)))
  · exact List.map_congr_left (fun handle member => decode_eq (handles handle (.inr member)))

end RwLogVerified.RuntimeRowArena
