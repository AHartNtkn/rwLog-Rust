import RwLogVerified.DirectReference.Structural

/-! Ordered union service on the extracted product and frame stacks. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate

/-- A native product window is a contiguous list within the work tape. -/
def rangeProducts (state : machine.Reference) (range : machine.Range) : List machine.Product :=
  window state.products.val range.first.val range.end.val

theorem window_retained {α : Type} (before tail : List α) {first stop : Nat}
    (order : first ≤ stop) (within : stop ≤ before.length) :
    window (before ++ tail) first stop = window before first stop := by
  unfold window
  rw [List.drop_append_of_le_length (Nat.le_trans order within), List.take_append_of_le_length]
  rw [List.length_drop]
  omega

private theorem window_head {α : Type} {before : List α} {first stop : Nat} {product : α}
    (inside : first < stop) (within : stop ≤ before.length) (read : before[first]? = some product) :
    window before first stop = product :: window before (first + 1) stop := by
  have physical : first < before.length := by omega
  have exact := Option.some.inj ((List.getElem?_eq_getElem physical).symm.trans read)
  unfold window
  rw [List.drop_eq_getElem_cons physical, exact, show stop - first = (stop - (first + 1)) + 1 by omega]
  rfl

private theorem window_end {α : Type} (values : List α) (start : Nat) :
    window values start values.length = values.drop start := by
  simp [window, ← List.length_drop]

/-- The output prefix and both outstanding suffixes together still denote
the exact ordered list assigned to this union work item. -/
structure UnionWork (before : machine.Reference) (left right : machine.Range) (output : Usize)
    (expected : List machine.Product) : Prop where
  leftFrom : left.first.val ≤ left.end.val
  leftBound : left.end.val ≤ before.products.val.length
  rightFrom : right.first.val ≤ right.end.val
  rightBound : right.end.val ≤ before.products.val.length
  outputBound : output.val ≤ before.products.val.length
  ordered : before.products.val.drop output.val ++ rangeProducts before left ++ rangeProducts before right = expected

/-- At installation the output is empty and the exact remaining value is
left followed by right. -/
theorem UnionWork.start (before : machine.Reference) (left right : machine.Range)
    (leftOrder : left.first.val ≤ left.end.val) (leftBound : left.end.val ≤ before.products.val.length)
    (rightOrder : right.first.val ≤ right.end.val) (rightBound : right.end.val ≤ before.products.val.length) :
    UnionWork before left right before.products.len (rangeProducts before left ++ rangeProducts before right) := by
  exact ⟨leftOrder, leftBound, rightOrder, rightBound, by simp, by simp⟩

private theorem UnionWork.advance_left {before after : machine.Reference} {left right : machine.Range}
    {output next : Usize} {expected : List machine.Product} {product : machine.Product}
    (known : UnionWork before left right output expected)
    (inside : left.first.val < left.end.val) (tick : next.val = left.first.val + 1)
    (read : before.products.val[left.first.val]? = some product)
    (append : after.products.val = before.products.val ++ [product]) :
    UnionWork after { left with first := next } right output expected := by
  have order : next.val ≤ left.end.val := by omega
  have cut := window_head inside known.leftBound read
  refine ⟨order, by rw [append]; simpa using Nat.le_succ_of_le known.leftBound,
    known.rightFrom, by rw [append]; simpa using Nat.le_succ_of_le known.rightBound,
    by rw [append]; simpa using Nat.le_succ_of_le known.outputBound, ?_⟩
  change after.products.val.drop output.val ++ window after.products.val next.val left.end.val ++
    window after.products.val right.first.val right.end.val = expected
  rw [append, window_retained _ _ order known.leftBound, window_retained _ _ known.rightFrom known.rightBound,
    List.drop_append_of_le_length known.outputBound, tick]
  rw [← known.ordered]
  simp [rangeProducts, cut, List.append_assoc]

private theorem UnionWork.advance_right {before after : machine.Reference} {left right : machine.Range}
    {output next : Usize} {expected : List machine.Product} {product : machine.Product}
    (known : UnionWork before left right output expected)
    (exhausted : left.end.val ≤ left.first.val) (inside : right.first.val < right.end.val)
    (tick : next.val = right.first.val + 1)
    (read : before.products.val[right.first.val]? = some product)
    (append : after.products.val = before.products.val ++ [product]) :
    UnionWork after left { right with first := next } output expected := by
  have order : next.val ≤ right.end.val := by omega
  have cut := window_head inside known.rightBound read
  refine ⟨known.leftFrom, by rw [append]; simpa using Nat.le_succ_of_le known.leftBound,
    order, by rw [append]; simpa using Nat.le_succ_of_le known.rightBound,
    by rw [append]; simpa using Nat.le_succ_of_le known.outputBound, ?_⟩
  change after.products.val.drop output.val ++ window after.products.val left.first.val left.end.val ++
    window after.products.val next.val right.end.val = expected
  rw [append, window_retained _ _ known.leftFrom known.leftBound, window_retained _ _ order known.rightBound,
    List.drop_append_of_le_length known.outputBound, tick]
  rw [← known.ordered]
  have empty : window before.products.val left.first.val left.end.val = [] := by
    simp [window, Nat.sub_eq_zero_of_le exhausted]
  simp [rangeProducts, cut, empty, List.append_assoc]

/-- The pending result either remains at the updated union frame or has
been transferred to exactly one value window when both suffixes were read. -/
inductive UnionStep (before : machine.Reference) (outer : List machine.Frame) (output : Usize)
    (expected : List machine.Product) : machine.Reference → Prop where
  | copied {after left right product}
      (frames : after.frames.val = outer ++ [.Union left right output])
      (products : after.products.val = before.products.val ++ [product])
      (same : after = { before with frames := after.frames, products := after.products })
      (work : UnionWork after left right output expected) : UnionStep before outer output expected after
  | finished {after}
      (frames : after.frames.val = outer)
      (values : after.values.val = before.values.val ++ [⟨output, before.products.len⟩])
      (same : after = { before with frames := after.frames, values := after.values })
      (result : rangeProducts after ⟨output, before.products.len⟩ = expected) :
      UnionStep before outer output expected after


/-- Consume exactly the next left product, otherwise the next right product,
then finish the actual union frame only after both windows are exhausted. -/
theorem union_work_spec (before : machine.Reference) (outer : List machine.Frame) (left right : machine.Range)
    (output : Usize) (expected : List machine.Product) (known : UnionWork before left right output expected)
    (frames : before.frames.val = outer ++ [.Union left right output])
    (productsRoom : before.products.val.length < Usize.max) (valuesRoom : before.values.val.length < Usize.max) :
    before.union left right output ⦃ event after =>
      event = .Pending ∧ UnionStep before outer output expected after ⦄ := by
  unfold machine.Reference.union
  split
  · have inside : left.first.val < left.end.val := by scalar_tac
    have physical : left.first.val < before.products.val.length := Nat.lt_of_lt_of_le inside known.leftBound
    step with alloc.vec.Vec.index_usize_spec before.products left.first physical as ⟨product, read⟩
    step with alloc.vec.Vec.push_spec before.products product productsRoom as ⟨stored, appended⟩
    step with Usize.add_spec (x := left.first) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
    step with replace_top_spec { before with products := stored } (.Union left right output)
      (.Union { left with first := next } right output) outer frames as ⟨after, written, same⟩
    have productTape : after.products = stored := by rw [same]
    have added : after.products.val = before.products.val ++ [product] := productTape ▸ appended
    have exactState : after = { before with frames := after.frames, products := after.products } := by
      rw [productTape, same]
    have found : before.products.val[left.first.val]? = some product :=
      List.getElem?_eq_some_iff.mpr ⟨physical, read.symm⟩
    exact .copied written added exactState (known.advance_left inside moved found added)
  · have leftDone : left.end.val ≤ left.first.val := by scalar_tac
    split
    · have inside : right.first.val < right.end.val := by scalar_tac
      have physical : right.first.val < before.products.val.length := Nat.lt_of_lt_of_le inside known.rightBound
      step with alloc.vec.Vec.index_usize_spec before.products right.first physical as ⟨product, read⟩
      step with alloc.vec.Vec.push_spec before.products product productsRoom as ⟨stored, appended⟩
      step with Usize.add_spec (x := right.first) (y := 1#usize) (by scalar_tac) as ⟨next, moved⟩
      step with replace_top_spec { before with products := stored } (.Union left right output)
        (.Union left { right with first := next } output) outer frames as ⟨after, written, same⟩
      have productTape : after.products = stored := by rw [same]
      have added : after.products.val = before.products.val ++ [product] := productTape ▸ appended
      have exactState : after = { before with frames := after.frames, products := after.products } := by
        rw [productTape, same]
      have found : before.products.val[right.first.val]? = some product :=
        List.getElem?_eq_some_iff.mpr ⟨physical, read.symm⟩
      exact .copied written added exactState (known.advance_right leftDone inside moved found added)
    · have rightDone : right.end.val ≤ right.first.val := by scalar_tac
      apply WP.spec_mono (finish_spec before output outer (.Union left right output) frames valuesRoom)
      rintro ⟨_, after⟩ ⟨pending, popped, value, same⟩
      refine ⟨pending, .finished popped value same ?_⟩
      have kept : after.products = before.products := by rw [same]
      change window after.products.val output.val before.products.val.length = expected
      rw [kept, window_end]
      simpa [rangeProducts, window, Nat.sub_eq_zero_of_le leftDone, Nat.sub_eq_zero_of_le rightDone]
        using known.ordered

/-- Actual preparation installs an ordered union and starts its output at the
end of the work tape. -/
theorem combine_union_spec (before : machine.Reference) (left right : machine.Range)
    (outer : List machine.Frame) (frame : before.frames.val = outer ++ [.Combine .Union])
    (values : List machine.Range) (stack : before.values.val = values ++ [left, right])
    (leftFrom : left.first.val ≤ left.end.val) (leftBound : left.end.val ≤ before.products.val.length)
    (rightFrom : right.first.val ≤ right.end.val) (rightBound : right.end.val ≤ before.products.val.length) :
    before.combine .Union ⦃ event after => event = .Pending ∧ after.values.val = values ∧
      after.frames.val = outer ++ [.Union left right before.products.len] ∧
      after = { before with frames := after.frames, values := after.values } ∧
      UnionWork after left right before.products.len (rangeProducts before left ++ rangeProducts before right) ⦄ := by
  unfold machine.Reference.combine
  have top : before.values.val = (values ++ [left]) ++ [right] := by simpa using stack
  step with pop_spec machine.Range.Insts.CoreMarkerCopy before.values (values ++ [left]) right top as
    ⟨rhs, remaining, gotRight, lower⟩
  rw [gotRight]
  step with pop_spec machine.Range.Insts.CoreMarkerCopy remaining values left lower as
    ⟨lhs, below, gotLeft, base⟩
  rw [gotLeft]
  step with replace_top_spec { before with values := below } (.Combine .Union)
    (.Union left right before.products.len) outer frame as ⟨after, written, exactState⟩
  have valuesKept : after.values = below := by rw [exactState]
  have stateKept : after = { before with frames := after.frames, values := after.values } := by
    rw [valuesKept, exactState]
  have productsKept : after.products = before.products := by rw [exactState]
  refine ⟨valuesKept ▸ base, written, stateKept, ?_⟩
  refine ⟨leftFrom, ?_, rightFrom, ?_, ?_, ?_⟩ <;>
    simp [rangeProducts, productsKept, leftBound, rightBound]

end RwLogVerified.DirectReference
