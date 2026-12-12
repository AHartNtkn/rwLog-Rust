import RwLogVerified.DirectReference.CrossExecution

/-! One pending Cartesian value in the actual normalization continuation. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate

private def PairMeaning (row : Usize → Span → Prop) (products : List machine.Product)
    (positions : Nat × Nat) (logical : Chain × Chain) : Prop :=
  ∃ left right, products[positions.1]? = some left ∧ products[positions.2]? = some right ∧
    ProductAt row left logical.1 ∧ ProductAt row right logical.2

/-- The finished portion of one Cartesian value is physically stored in an
ordered suffix. Every remaining logical pair has its exact live input indices. -/
structure CrossWork (row : Usize → Span → Prop) (state : machine.Reference) (outer : List machine.Frame)
    (pair : machine.Cross) (done : ProductList) (todo : List (Chain × Chain)) : Prop where
  top : state.frames.val = outer ++ [.Cross pair]
  leftBound : pair.left.val ≤ pair.left_end.val
  rightOrder : pair.right_start.val ≤ pair.right_end.val
  rightFrom : pair.right_start.val ≤ pair.right.val
  rightBound : pair.right_start.val < pair.right_end.val → pair.right.val < pair.right_end.val
  outputBound : pair.output.val ≤ state.products.val.length
  workDone : List.Forall₂ (ProductAt row) (state.products.val.drop pair.output.val) done
  workTodo : List.Forall₂ (PairMeaning row state.products.val) (pendingPairs pair) todo

/-- Recover the exact next two packed operands from the logically ordered
pending list and the live physical cursor. -/
theorem CrossWork.current {row before outer pair done p q tail}
    (known : CrossWork row before outer pair done ((p,q) :: tail)) :
    ∃ left right, PairAt before outer pair left right ∧ ProductAt row left p ∧ ProductAt row right q := by
  have existsPair : pendingPairs pair ≠ [] := by
    intro empty
    have length := known.workTodo.length_eq
    simp [empty] at length
  have leftIn : pair.left.val < pair.left_end.val := by
    by_contra! noLeft
    exact existsPair (by simp [pendingPairs, noLeft])
  have width : pair.right_start.val < pair.right_end.val := by
    by_contra! noWidth
    exact existsPair (by simp [pendingPairs, noWidth])
  have rightIn := known.rightBound width
  obtain ⟨pending, head⟩ := pending_head pair leftIn rightIn known.rightFrom
  have atPair := known.workTodo
  rw [head] at atPair
  cases atPair with
  | cons selection _ =>
    obtain ⟨left, right, leftRead, rightRead, l, r⟩ := selection
    exact ⟨left, right, ⟨known.top, leftIn, rightIn, known.rightFrom, leftRead, rightRead⟩, l, r⟩

private theorem PairMeaning.kept {row : Usize → Span → Prop} {products added : List machine.Product}
    {positions : Nat × Nat} {logical : Chain × Chain} (before : PairMeaning row products positions logical) :
    PairMeaning row (products ++ added) positions logical := by
  obtain ⟨left, right, readLeft, readRight, l, r⟩ := before
  have leftIn := (List.getElem?_eq_some_iff.mp readLeft).1
  have rightIn := (List.getElem?_eq_some_iff.mp readRight).1
  exact ⟨left, right, by rwa [List.getElem?_append_left leftIn], by rwa [List.getElem?_append_left rightIn], l, r⟩

private theorem concat_at {α β : Type} {Rel : α → β → Prop} {l r : List α} {a b : List β}
    (left : List.Forall₂ Rel l a) (right : List.Forall₂ Rel r b) : List.Forall₂ Rel (l ++ r) (a ++ b) := by
  induction left with
  | nil => exact right
  | cons first _ tail => exact .cons first tail

/-- Move exactly the current logical pair's physical survivor into the
committed suffix, leaving every later logical pair in order. -/
theorem CrossWork.advance {row before after outer pair done p q tail product}
    (known : CrossWork row before outer pair done ((p,q) :: tail))
    (actual : CommittedPair before outer pair product after)
    (meaning : PairResultAt row product (pairProduct pair.operation p q)) :
    ∃ next, PairAdvance pair next ∧ CrossWork row after outer next
      (done ++ (pairProduct pair.operation p q).toList) tail := by
  obtain ⟨next, frames, cursor, pending⟩ := actual.cursor
  refine ⟨next, cursor, ?_⟩
  refine ⟨frames, cursor.leftBound, cursor.rightFrom.trans cursor.rightBound.le, cursor.rightFrom,
    fun _ => cursor.rightBound, ?_, ?_, ?_⟩
  · rw [cursor.output, actual.products, List.length_append]
    exact known.outputBound.trans (Nat.le_add_right _ _)
  · rw [cursor.output, actual.products, List.drop_append_of_le_length known.outputBound]
    exact concat_at known.workDone meaning
  · have atPair := known.workTodo
    rw [pending] at atPair
    have remaining := (List.forall₂_cons.mp atPair).2
    rw [actual.products]
    exact remaining.imp (fun _ _ selected => selected.kept)

theorem CrossWork.mapRow {before outer pair done todo} {left right : Usize → Span → Prop}
    (keep : ∀ {id span}, left id span → right id span)
    (known : CrossWork left before outer pair done todo) :
    CrossWork right before outer pair done todo := by
  refine ⟨known.top, known.leftBound, known.rightOrder, known.rightFrom, known.rightBound,
    known.outputBound, known.workDone.imp (fun _ _ value => value.mapRow keep), ?_⟩
  apply known.workTodo.imp
  rintro _ _ ⟨l, r, lAt, rAt, lMeaning, rMeaning⟩
  exact ⟨l, r, lAt, rAt, lMeaning.mapRow keep, rMeaning.mapRow keep⟩

/-- An exhausted Cartesian frame appends precisely its represented survivor
range above the caller's untouched saved stack. -/
theorem step_cross_finish {row before outer pair done}
    (known : CrossWork row before outer pair done [])
    (phase : before.phase = .Normalize) (closed : pair.left = pair.left_end ∨ pair.right_start = pair.right_end)
    (room : before.values.val.length < Usize.max) :
    before.step ⦃ event after => event = .Pending ∧
      after.frames.val = outer ∧ after.values.val = before.values.val ++ [⟨pair.output, after.products.len⟩] ∧
      after = { before with frames := after.frames, values := after.values } ∧
      RangeAt row after ⟨pair.output, after.products.len⟩ done ⦄ := by
  apply step_top_pending_spec before outer (.Cross pair) known.top phase
  apply WP.spec_mono (cross_exhausted_spec before pair outer known.top closed room)
  rintro ⟨_, after⟩ ⟨pending, _, frames, transferred, same⟩
  have pool : after.products = before.products := by rw [same]
  refine ⟨pending, frames, by rw [pool]; exact transferred, same, ?_⟩
  refine ⟨by simpa [pool] using known.outputBound, by simp, ?_⟩
  change List.Forall₂ (ProductAt row)
    (window after.products.val pair.output.val after.products.len.val) done
  simpa only [pool, alloc.vec.Vec.len_val, window, ← List.length_drop, List.take_length] using known.workDone

private def SlotMeaning (row : Usize → Span → Prop) (products : List machine.Product)
    (position : Nat) (value : Chain) : Prop :=
  ∃ packed, products[position]? = some packed ∧ ProductAt row packed value

private theorem range_slots {row : Usize → Span → Prop} {state : machine.Reference}
    {range : machine.Range} {value : ProductList} (known : RangeAt row state range value) :
    List.Forall₂ (SlotMeaning row state.products.val)
      (List.range' range.first.val (range.end.val - range.first.val)) value := by
  apply List.forall₂_iff_get.mpr
  have len : (rangeProducts state range).length = range.end.val - range.first.val := by
    simp only [rangeProducts, window, List.length_take, List.length_drop]
    exact Nat.min_eq_left (Nat.sub_le_sub_right known.bounded _)
  refine ⟨by rw [List.length_range', ← len, known.exact.length_eq], ?_⟩
  intro i fromIndex fromValue
  have less : i < range.end.val - range.first.val := by simpa using fromIndex
  have fromWindow : i < (rangeProducts state range).length := by rw [len]; exact less
  let packed := (rangeProducts state range)[i]
  have held : ProductAt row packed (value.get ⟨i, fromValue⟩) := known.exact.get fromWindow fromValue
  refine ⟨packed, ?_, held⟩
  rw [List.get_eq_getElem, List.getElem_range', Nat.one_mul]
  have found : (rangeProducts state range)[i]? = some packed := List.getElem?_eq_getElem fromWindow
  simpa only [rangeProducts, window, List.getElem?_take, less, ite_true, List.getElem?_drop] using found

private theorem zip_right {row : Usize → Span → Prop} {products : List machine.Product}
    {i : Nat} {p : Chain} (left : SlotMeaning row products i p)
    {right : List Nat} {q : ProductList} (rights : List.Forall₂ (SlotMeaning row products) right q) :
    List.Forall₂ (PairMeaning row products) (right.map fun j => (i, j)) (q.map fun v => (p, v)) := by
  induction rights with
  | nil => exact .nil
  | cons current _ rest =>
    obtain ⟨a, ra, pa⟩ := left
    obtain ⟨b, rb, pb⟩ := current
    exact .cons ⟨a, b, ra, rb, pa, pb⟩ rest

def orderedPairs {α β : Type} (left : List α) (right : List β) : List (α × β) :=
  left.flatMap fun a => right.map fun b => (a, b)

private theorem slots_product {row : Usize → Span → Prop} {products : List machine.Product}
    {left right : List Nat} {l r : ProductList}
    (lhs : List.Forall₂ (SlotMeaning row products) left l) (rhs : List.Forall₂ (SlotMeaning row products) right r) :
    List.Forall₂ (PairMeaning row products) (orderedPairs left right) (orderedPairs l r) := by
  induction lhs with
  | nil => exact .nil
  | cons current _ rest => exact concat_at (zip_right current rhs) rest

theorem ordered_result (operation : machine.Binary) (left right : ProductList)
    (crossOperation : operation ≠ .Union) :
    (orderedPairs left right).filterMap (fun pair => pairProduct operation pair.1 pair.2) =
      combineProducts operation left right := by
  cases operation
  · exact (crossOperation rfl).elim
  · simp [orderedPairs, List.filterMap_flatMap, List.filterMap_map, combineProducts, pairProduct]
  · simp [orderedPairs, List.filterMap_flatMap, List.filterMap_map, combineProducts, pairProduct]

/-- Combining the final two values installs a left-major Cartesian cursor.
Its prepare step keeps every saved value below the operands. -/
theorem step_cross_prepare {row before outer saved left right leftValue rightValue}
    (operation : machine.Binary) (crossOperation : operation ≠ .Union)
    (phase : before.phase = .Normalize)
    (top : before.frames.val = outer ++ [.Combine operation])
    (read : before.values.val = saved ++ [left, right])
    (lhs : RangeAt row before left leftValue) (rhs : RangeAt row before right rightValue) :
    before.step ⦃ event after => event = .Pending ∧
      after.values.val = saved ∧ after = { before with frames := after.frames, values := after.values } ∧
      CrossWork row after outer (initialCross before operation left right) [] (orderedPairs leftValue rightValue) ⦄ := by
  apply step_top_pending_spec before outer (.Combine operation) top phase
  apply WP.spec_mono (combine_cross_frame_spec before operation left right saved read (by simp [top]) crossOperation)
  rintro ⟨_, after⟩ ⟨pending, popped, kept, frames, same⟩
  let pair := initialCross before operation left right
  have physicalFrames : after.frames.val = outer ++ [.Cross pair] := by
    simpa [top, List.set_append_right] using frames
  refine ⟨pending, popped, same, physicalFrames, lhs.ordered, rhs.ordered, le_rfl, (fun h => h), ?_, ?_, ?_⟩
  · simp [initialCross, kept]
  · change List.Forall₂ (ProductAt row) (after.products.val.drop before.products.len.val) []
    simp [kept]
  · rw [pending_start pair rfl, kept]
    exact slots_product (range_slots lhs) (range_slots rhs)

end RwLogVerified.DirectReference
