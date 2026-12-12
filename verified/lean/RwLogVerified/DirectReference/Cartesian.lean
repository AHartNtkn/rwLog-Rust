import RwlogCertificate.Funs

/-! Exact pair ownership by the extracted reference Cartesian cursor. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result
open rwlog_certificate

private def columns (row first endCol : Nat) : List (Nat × Nat) :=
  (List.range' first (endCol - first)).map fun col => (row, col)

private def rows (first endRow firstCol endCol : Nat) : List (Nat × Nat) :=
  (List.range' first (endRow - first)).flatMap fun row => columns row firstCol endCol

/-- The exact ordered work owed by a native pair frame. Absolute positions
index the two retained immutable product ranges. -/
def pendingPairs (pair : machine.Cross) : List (Nat × Nat) :=
  if pair.left.val < pair.left_end.val ∧ pair.right_start.val < pair.right_end.val then
    columns pair.left.val pair.right.val pair.right_end.val ++
      rows (pair.left.val + 1) pair.left_end.val pair.right_start.val pair.right_end.val
  else []

private theorem columns_tick {row first endCol : Nat} (inside : first < endCol) :
    columns row first endCol = (row, first) :: columns row (first + 1) endCol := by
  unfold columns
  rw [show endCol - first = (endCol - (first + 1)) + 1 by omega, List.range'_succ]
  rfl

private theorem rows_tick {first endRow firstCol endCol : Nat} (inside : first < endRow) :
    rows first endRow firstCol endCol = columns first firstCol endCol ++
      rows (first + 1) endRow firstCol endCol := by
  unfold rows
  rw [show endRow - first = (endRow - (first + 1)) + 1 by omega, List.range'_succ]
  rfl

private theorem rows_done {first endRow firstCol endCol : Nat} (done : endRow ≤ first) :
    rows first endRow firstCol endCol = [] := by
  simp [rows, Nat.sub_eq_zero_of_le done]

private theorem pairs_horizontal (pair : machine.Cross) (next : Usize)
    (rowIn : pair.left.val < pair.left_end.val) (colIn : pair.right.val < pair.right_end.val)
    (colStart : pair.right_start.val ≤ pair.right.val) (tick : next.val = pair.right.val + 1) :
    pendingPairs pair = (pair.left.val, pair.right.val) :: pendingPairs { pair with right := next } := by
  have width : pair.right_start.val < pair.right_end.val := by omega
  simp only [pendingPairs, rowIn, width, and_self, ite_true]
  rw [columns_tick colIn, List.cons_append, tick]

private theorem pairs_wrap (pair : machine.Cross) (next : Usize)
    (rowIn : pair.left.val < pair.left_end.val) (colIn : pair.right.val < pair.right_end.val)
    (colStart : pair.right_start.val ≤ pair.right.val)
    (last : pair.right.val + 1 = pair.right_end.val) (tick : next.val = pair.left.val + 1) :
    pendingPairs pair = (pair.left.val, pair.right.val) ::
      pendingPairs { pair with left := next, right := pair.right_start } := by
  have width : pair.right_start.val < pair.right_end.val := by omega
  simp only [pendingPairs, rowIn, width, and_self, ite_true]
  rw [columns_tick colIn, List.cons_append, last]
  simp only [columns, Nat.sub_self, List.range'_zero, List.map_nil, List.nil_append]
  simp only [List.cons.injEq, true_and, and_true]
  change rows (pair.left.val + 1) pair.left_end.val pair.right_start.val pair.right_end.val =
    (if next.val < pair.left_end.val then
      (List.range' pair.right_start.val (pair.right_end.val - pair.right_start.val)).map (fun j => (next.val, j)) ++
        rows (next.val + 1) pair.left_end.val pair.right_start.val pair.right_end.val else [])
  rw [← tick]
  by_cases more : next.val < pair.left_end.val
  · simpa [more, columns] using
      (rows_tick (firstCol := pair.right_start.val) (endCol := pair.right_end.val) more)
  · simp [more, rows_done (show pair.left_end.val ≤ next.val by omega)]

/-- A nonterminal native cursor owes its current index pair first. -/
theorem pending_head (pair : machine.Cross) (left : pair.left.val < pair.left_end.val)
    (right : pair.right.val < pair.right_end.val) (starts : pair.right_start.val ≤ pair.right.val) :
    ∃ tail, pendingPairs pair = (pair.left.val, pair.right.val) :: tail := by
  have width : pair.right_start.val < pair.right_end.val := by omega
  unfold pendingPairs
  rw [ite_eq_left ⟨left, width⟩, columns_tick right, List.cons_append]
  exact ⟨_, rfl⟩

/-- A newly installed pair frame owes the entire product in left-major order. -/
theorem pending_start (pair : machine.Cross) (start : pair.right = pair.right_start) :
    pendingPairs pair =
      (List.range' pair.left.val (pair.left_end.val - pair.left.val)).flatMap fun i =>
        (List.range' pair.right_start.val (pair.right_end.val - pair.right_start.val)).map fun j => (i, j) := by
  change pendingPairs pair = rows pair.left.val pair.left_end.val pair.right_start.val pair.right_end.val
  by_cases left : pair.left.val < pair.left_end.val
  · by_cases right : pair.right_start.val < pair.right_end.val
    · simpa [pendingPairs, left, right, start] using
        (rows_tick (firstCol := pair.right_start.val) (endCol := pair.right_end.val) left).symm
    · simp [pendingPairs, right, rows, columns, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt right)]
  · simp [pendingPairs, left, rows_done (Nat.le_of_not_gt left)]

theorem replace_frame_spec (before : machine.Reference) (frame : machine.Frame)
    (nonempty : before.frames.val ≠ []) :
    before.replace_frame frame ⦃ after =>
      after.frames.val = before.frames.val.set (before.frames.val.length - 1) frame ∧
      after = { before with frames := after.frames } ⦄ := by
  unfold machine.Reference.replace_frame
  have positive : 0 < before.frames.val.length := List.length_pos_iff.mpr nonempty
  step with Usize.sub_spec (x := before.frames.len) (y := 1#usize) (by scalar_tac) as ⟨top, index⟩
  have inside : top.val < before.frames.val.length := by scalar_tac
  step with alloc.vec.Vec.index_mut_usize_spec before.frames top inside as ⟨_, write, _, updated⟩
  rw [updated, alloc.vec.Vec.set_val_eq, index, alloc.vec.Vec.len_val]

/-- The cursor keeps the same operand windows and output anchor, moving
only the pair position within those windows. -/
structure PairAdvance (pair next : machine.Cross) : Prop where
  operation : next.operation = pair.operation
  leftEnd : next.left_end = pair.left_end
  rightStart : next.right_start = pair.right_start
  rightEnd : next.right_end = pair.right_end
  output : next.output = pair.output
  leftBound : next.left.val ≤ next.left_end.val
  rightFrom : next.right_start.val ≤ next.right.val
  rightBound : next.right.val < next.right_end.val

/-- The exact Rust commit appends at most one result and retires exactly the
current pair. Every other position remains in the same order. -/
theorem commit_advance_spec (before : machine.Reference) (pair : machine.Cross) (product : Option machine.Product)
    (rowIn : pair.left.val < pair.left_end.val) (colIn : pair.right.val < pair.right_end.val)
    (colStart : pair.right_start.val ≤ pair.right.val) (frames : before.frames.val ≠ [])
    (space : product.isSome = true → before.products.val.length < Usize.max) :
    before.commit pair product ⦃ event after => event = .Pending ∧
      after.products.val = before.products.val ++ product.toList ∧
      after = { before with frames := after.frames, products := after.products } ∧
      ∃ next, after.frames.val = before.frames.val.set (before.frames.val.length - 1) (.Cross next) ∧
        PairAdvance pair next ∧ pendingPairs pair = (pair.left.val, pair.right.val) :: pendingPairs next ⦄ := by
  have rightRoom : pair.right.val + 1 ≤ Usize.max := by scalar_tac
  have leftRoom : pair.left.val + 1 ≤ Usize.max := by scalar_tac
  unfold machine.Reference.commit
  have selected : (match product with
    | none => ok before
    | some row => do
      let appended ← alloc.vec.Vec.push before.products row
      ok { before with products := appended }) ⦃ ready =>
      ready = { before with products := ready.products } ∧
      ready.products.val = before.products.val ++ product.toList ⦄ := by
    cases product with
    | none => simp [WP.spec_ok]
    | some row =>
      step with alloc.vec.Vec.push_spec before.products row (space rfl) as ⟨appended, stored⟩
      exact stored
  refine WP.spec_bind selected fun ready ⟨shape, stored⟩ => ?_
  have framesEq : ready.frames = before.frames := by rw [shape]
  have nonempty : ready.frames.val ≠ [] := framesEq ▸ frames
  step with Usize.add_spec (x := pair.right) (y := 1#usize) rightRoom as ⟨right, tick⟩
  split
  · rename_i wrap
    have last : pair.right.val + 1 = pair.right_end.val := by simpa [wrap] using tick.symm
    step with Usize.add_spec (x := pair.left) (y := 1#usize) leftRoom as ⟨left, moved⟩
    let next : machine.Cross := { pair with left, right := pair.right_start }
    step with replace_frame_spec ready (.Cross next) nonempty as ⟨after, updated, exactFrame⟩
    have same : after.products = ready.products := by rw [exactFrame]
    have cursor : PairAdvance pair next := ⟨rfl, rfl, rfl, rfl, rfl,
      by change left.val ≤ pair.left_end.val; omega,
      le_rfl, Nat.lt_of_le_of_lt colStart colIn⟩
    refine ⟨?_, ?_, next, ?_, cursor, pairs_wrap pair left rowIn colIn colStart last moved⟩
    · exact same ▸ stored
    · conv_lhs => rw [exactFrame, shape]
      rw [same]
    · simpa only [framesEq] using updated
  · rename_i noWrap
    have distinct : right.val ≠ pair.right_end.val := fun equal => noWrap (UScalar.eq_of_val_eq equal)
    simp only [bind_ok]
    let next : machine.Cross := { pair with right }
    step with replace_frame_spec ready (.Cross next) nonempty as ⟨after, updated, exactFrame⟩
    have same : after.products = ready.products := by rw [exactFrame]
    have cursor : PairAdvance pair next := ⟨rfl, rfl, rfl, rfl, rfl, rowIn.le,
      by change pair.right_start.val ≤ right.val; omega,
      by change right.val < pair.right_end.val; omega⟩
    refine ⟨?_, ?_, next, ?_, cursor, pairs_horizontal pair right rowIn colIn colStart tick⟩
    · exact same ▸ stored
    · conv_lhs => rw [exactFrame, shape]
      rw [same]
    · simpa only [framesEq] using updated

/-- A commit discharges precisely the head of the ordered pair list. -/
theorem commit_spec (before : machine.Reference) (pair : machine.Cross) (product : Option machine.Product)
    (rowIn : pair.left.val < pair.left_end.val) (colIn : pair.right.val < pair.right_end.val)
    (colStart : pair.right_start.val ≤ pair.right.val) (frames : before.frames.val ≠ [])
    (space : product.isSome = true → before.products.val.length < Usize.max) :
    before.commit pair product ⦃ event after => event = .Pending ∧
      after.products.val = before.products.val ++ product.toList ∧
      after = { before with frames := after.frames, products := after.products } ∧
      ∃ next, after.frames.val = before.frames.val.set (before.frames.val.length - 1) (.Cross next) ∧
        pendingPairs pair = (pair.left.val, pair.right.val) :: pendingPairs next ⦄ := by
  apply WP.spec_mono (commit_advance_spec before pair product rowIn colIn colStart frames space)
  rintro ⟨_, _⟩ ⟨pending, append, kept, next, frames, _, tail⟩
  exact ⟨pending, append, kept, next, frames, tail⟩

end RwLogVerified.DirectReference
