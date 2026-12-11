import RwLogAnswers.ScopeAssembly
import RwLogAnswers.Intern
import RwLogAnswers.RowReadback

/-! A captured row is read in the same immutable arena as the answer
kernels. Joining rows changes only the view offset of the right operand. -/

namespace RwLogVerified.RuntimeRowArena

open Aeneas Aeneas.Std RwLog
open Runtime.Term (Node View TermAt term_unique)
open RwLogAnswers.JoinAssembly (NativeView NativeAnswer InputsAt)
open RwLogAnswers.ScopeAssembly (inputRow localView)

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

def recorded (row : NativeAnswer) : RwLogAnswers.RowReadback.Recorded :=
  ⟨row.columns.val, row.constraints.val, row.visible_width.val⟩

/-- The handles certified by the finished readback are the handles the
table will later decode and forward, within the output's own local scope. -/
theorem finished_readback {nodes : Slice Node} {names : Nat → Sym} {row : NativeAnswer}
    (term : Usize → Pat)
    (handles : ∀ handle, InRow row handle → TermAt nodes names row.width.val ⟨handle, 0#usize⟩ (term handle)) :
    Captured nodes names row ∧
      inputRow row (decode nodes names row.width.val) = RwLogAnswers.RowReadback.decodeRow term (recorded row) := by
  refine ⟨fun handle found => ⟨term handle, handles handle found⟩, ?_⟩
  unfold inputRow RwLogAnswers.RowReadback.decodeRow recorded
  apply congrArg₂ RwLogAnswers.Row.mk
  · apply List.map_congr_left
    rintro ⟨slot, handle⟩ member
    exact congrArg (fun pattern => (slot.val, pattern)) (decode_eq (handles handle (.inl ⟨slot, member⟩)))
  · exact List.map_congr_left (fun handle member => decode_eq (handles handle (.inr member)))

end RwLogVerified.RuntimeRowArena
