import RwLogVerified.Gate
import RwLogVerified.DirectReference.CrossWork
import RwLogVerified.DirectReference.LeafHeap

/-! Finite iteration of the concrete reference Cartesian cursor. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Gate (ReferenceRun)

/-- The remaining pair list is empty only at the actual terminal guard of
`Reference.cross`. -/
private theorem CrossWork.exhausted {row state outer pair done}
    (known : CrossWork row state outer pair done []) :
    pair.left = pair.left_end ∨ pair.right_start = pair.right_end := by
  by_cases left : pair.left = pair.left_end
  · exact .inl left
  by_cases right : pair.right_start = pair.right_end
  · exact .inr right
  have leftIn : pair.left.val < pair.left_end.val := by
    exact Nat.lt_of_le_of_ne known.leftBound (fun equal => left (UScalar.eq_of_val_eq equal))
  have width : pair.right_start.val < pair.right_end.val := by
    exact Nat.lt_of_le_of_ne known.rightOrder (fun equal => right (UScalar.eq_of_val_eq equal))
  obtain ⟨_, head⟩ := pending_head pair leftIn (known.rightBound width) known.rightFrom
  have empty := known.workTodo.length_eq
  simp [head] at empty

/-- Readback may append to the row, node and guard arenas while the
Cartesian frame and its operand indices remain suspended. -/
private theorem CrossWork.with_buffers {row before outer pair done todo}
    (known : CrossWork row before outer pair done todo) (after : machine.Reference) :
    CrossWork row { before with nodes := after.nodes, guards := after.guards, rows := after.rows }
      outer pair done todo :=
  ⟨known.top, known.leftBound, known.rightOrder, known.rightFrom, known.rightBound,
    known.outputBound, known.workDone, known.workTodo⟩

/-- Every real pair commit removes one logical pair from the cursor. The
final step transfers their ordered survivors onto the caller's saved stack. -/
theorem CrossWork.finite {row : machine.Reference → Usize → Span → Prop} {valid : machine.Reference → Prop}
    {before : machine.Reference} {outer : List machine.Frame} {pair : machine.Cross}
    {done : ProductList} {todo : List (Chain × Chain)}
    (known : CrossWork (row before) before outer pair done todo)
    (keepRow : ∀ {before after id span}, LeafHeapExtends before after → row before id span → row after id span)
    (checked : valid before)
    (keepFinish : ∀ {before after : machine.Reference},
      after = { before with frames := after.frames, values := after.values } → valid before → valid after)
    (phase : before.phase = .Normalize) (room : before.values.val.length < Usize.max)
    (perPair : ∀ {state : machine.Reference} {cursor : machine.Cross} {processed : ProductList}
        {p q : Chain} {rest : List (Chain × Chain)} {left right : machine.Product},
      (∃ elapsed, ReferenceRun before elapsed [] .Pending state) →
      CrossWork (row state) state outer cursor processed ((p,q) :: rest) →
      state.phase = .Normalize → PairAt state outer cursor left right →
      ProductAt (row state) left p → ProductAt (row state) right q →
      valid state → cursor.operation = pair.operation →
      ∃ after steps product, ReferenceRun state steps [] .Pending after ∧
        CommittedPair { state with nodes := after.nodes, guards := after.guards, rows := after.rows }
          outer cursor product after ∧
        LeafHeapExtends state after ∧ PairResultAt (row after) product (pairProduct cursor.operation p q) ∧
        valid after) :
    ∃ after steps, ReferenceRun before steps [] .Pending after ∧
      after.frames.val = outer ∧ after.values.val = before.values.val ++ [⟨pair.output, after.products.len⟩] ∧
      before.products.val <+: after.products.val ∧ after.input = before.input ∧ after.depth = before.depth ∧
      LeafHeapExtends before after ∧ after.phase = .Normalize ∧
      RangeAt (row after) after ⟨pair.output, after.products.len⟩
        (done ++ todo.filterMap fun p => pairProduct pair.operation p.1 p.2) ∧
      after.cached_leaves = before.cached_leaves ∧ valid after := by
  have service : ∀ (remaining : List (Chain × Chain)) {state : machine.Reference} {cursor : machine.Cross}
      {processed : ProductList}, (∃ elapsed, ReferenceRun before elapsed [] .Pending state) →
      CrossWork (row state) state outer cursor processed remaining →
      state.phase = .Normalize → state.values.val.length < Usize.max →
      valid state → cursor.operation = pair.operation →
      ∃ after steps, ReferenceRun state steps [] .Pending after ∧
        after.frames.val = outer ∧ after.values.val = state.values.val ++ [⟨cursor.output, after.products.len⟩] ∧
        state.products.val <+: after.products.val ∧ after.input = state.input ∧ after.depth = state.depth ∧
        LeafHeapExtends state after ∧ after.phase = .Normalize ∧
        RangeAt (row after) after ⟨cursor.output, after.products.len⟩
          (processed ++ remaining.filterMap fun p => pairProduct cursor.operation p.1 p.2) ∧
        after.cached_leaves = state.cached_leaves ∧ valid after := by
    intro remaining
    induction remaining with
    | nil =>
      intro state cursor processed reached active normalized space validAt _
      obtain ⟨⟨event, after⟩, ran, rfl, frames, values, same, meaning⟩ :=
        Gate.result_witness (step_cross_finish active normalized active.exhausted space)
      have retains : LeafHeapExtends state after := by
        refine ⟨⟨[], ?_⟩, ⟨[], ?_⟩, ⟨[], ?_⟩⟩ <;> rw [same, List.append_nil]
      exact ⟨after, 1, .pending ran (.pause after), frames, values,
        by rw [same], by rw [same], by rw [same], retains, by rw [same]; exact normalized,
        by simpa using meaning.mapRow (keepRow retains), by rw [same], keepFinish same validAt⟩
    | cons pair rest ih =>
      intro state cursor processed reached active normalized space validAt op
      obtain ⟨p,q⟩ := pair
      obtain ⟨left, right, inputs, a, b⟩ := active.current
      obtain ⟨middle, spent, product, real, commit, grew, meaning, validNext⟩ :=
        perPair reached active normalized inputs a b validAt op
      have updated := (active.with_buffers middle).mapRow (keepRow grew)
      obtain ⟨next, position, advanced⟩ := updated.advance commit meaning
      have nextPhase : middle.phase = .Normalize := by rw [commit.fields]; exact normalized
      have nextRoom : middle.values.val.length < Usize.max := by rw [commit.fields]; exact space
      obtain ⟨elapsed, prefixRun⟩ := reached
      have reachedNext : ∃ used, ReferenceRun before used [] .Pending middle :=
        ⟨elapsed + spent, prefixRun.append_pending real⟩
      obtain ⟨after, later, restRun, frames, values, products, input, depth,
        retained, finalized, output, cache, validAfter⟩ :=
        ih reachedNext advanced nextPhase nextRoom validNext (position.operation.trans op)
      have priorPool : state.products.val <+: middle.products.val := ⟨product.toList, commit.products.symm⟩
      have fixedValues : middle.values.val = state.values.val := by rw [commit.fields]
      have fixedInput : middle.input = state.input := by rw [commit.fields]
      have fixedDepth : middle.depth = state.depth := by rw [commit.fields]
      have fixedCache : middle.cached_leaves = state.cached_leaves := by rw [commit.fields]
      refine ⟨after, spent + later, real.append_pending restRun, frames,
        by simpa only [fixedValues, position.output] using values, priorPool.trans products,
        input.trans fixedInput, depth.trans fixedDepth, grew.trans retained, finalized, ?_,
        cache.trans fixedCache, validAfter⟩
      rw [position.output, position.operation] at output
      cases selected : pairProduct cursor.operation p q <;>
        simpa only [List.filterMap_cons, selected, Option.toList_none, Option.toList_some,
          List.append_nil, List.append_assoc, List.singleton_append] using output
  exact service todo ⟨0, .pause before⟩ known phase room checked rfl

end RwLogVerified.DirectReference
