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

/-- Readback may append to the row, node and guard arenas while the Cartesian
frame and its pending values are still suspended. -/
private theorem CrossRound.with_buffers {P tape row before outer pair done todo result}
    (known : CrossRound P tape row before outer pair done todo result) (after : machine.Reference) :
    CrossRound P tape row { before with nodes := after.nodes, guards := after.guards, rows := after.rows }
      outer pair done todo result := by
  obtain ⟨work, values, stack, remaining⟩ := known
  exact ⟨⟨work.top, work.leftBound, work.rightOrder, work.rightFrom, work.rightBound,
      work.outputBound, work.workDone, work.workTodo⟩, values,
    stack.imp (fun _ _ window => ⟨window.ordered, window.bounded, window.exact⟩), remaining⟩

/-- Each ordered pair contributes its checked result in the state holding
that row. Appending to the row, node and guard pools preserves the meaning
of earlier products, retained operands and saved values. -/
theorem CrossRound.finite_framed {P : Program} {tape : source.SourceTape}
    {row : machine.Reference → Usize → Span → Prop}
    {before : machine.Reference} {outer : List machine.Frame} {pair : machine.Cross}
    {done : ProductList} {todo : List (Chain × Chain)} {result : ProductList}
    (known : CrossRound P tape (row before) before outer pair done todo result)
    (keepRow : ∀ {before after id span}, LeafHeapExtends before after → row before id span → row after id span)
    (phase : before.phase = .Normalize) (room : before.values.val.length < Usize.max)
    (perPair : ∀ {state : machine.Reference} {cursor : machine.Cross} {processed : ProductList}
        {p q : Chain} {rest : List (Chain × Chain)} {left right : machine.Product},
      (∃ elapsed, ReferenceRun before elapsed [] .Pending state) →
      CrossRound P tape (row state) state outer cursor processed ((p,q) :: rest) result →
      state.phase = .Normalize → PairAt state outer cursor left right →
      ProductAt (row state) left p → ProductAt (row state) right q →
      ∃ after steps product, ReferenceRun state steps [] .Pending after ∧
        CommittedPair { state with nodes := after.nodes, guards := after.guards, rows := after.rows }
          outer cursor product after ∧
        LeafHeapExtends state after ∧ PairResultAt (row after) product (pairProduct cursor.operation p q)) :
    ∃ after steps, ReferenceRun before steps [] .Pending after ∧ Normalizing P tape (row after) after result ∧
      after.frames.val = outer ∧ after.values.val = before.values.val ++ [⟨pair.output, after.products.len⟩] ∧
      before.products.val <+: after.products.val ∧ after.input = before.input ∧ after.depth = before.depth ∧
      LeafHeapExtends before after ∧ after.phase = .Normalize ∧
      RangeAt (row after) after ⟨pair.output, after.products.len⟩
        (done ++ todo.filterMap fun p => pairProduct pair.operation p.1 p.2) := by
  have service : ∀ (remaining : List (Chain × Chain)) {state : machine.Reference} {cursor : machine.Cross}
      {processed : ProductList}, (∃ elapsed, ReferenceRun before elapsed [] .Pending state) →
      CrossRound P tape (row state) state outer cursor processed remaining result →
      state.phase = .Normalize → state.values.val.length < Usize.max →
      ∃ after steps, ReferenceRun state steps [] .Pending after ∧ Normalizing P tape (row after) after result ∧
        after.frames.val = outer ∧ after.values.val = state.values.val ++ [⟨cursor.output, after.products.len⟩] ∧
        state.products.val <+: after.products.val ∧ after.input = state.input ∧ after.depth = state.depth ∧
        LeafHeapExtends state after ∧ after.phase = .Normalize ∧
        RangeAt (row after) after ⟨cursor.output, after.products.len⟩
          (processed ++ remaining.filterMap fun p => pairProduct cursor.operation p.1 p.2) := by
    intro remaining
    induction remaining with
    | nil =>
      intro state cursor processed reached active normalized space
      obtain ⟨⟨event, after⟩, ran, rfl, returned, frames, values, same, meaning⟩ :=
        Gate.result_witness (step_cross_finish_framed active normalized active.work.exhausted space)
      have retains : LeafHeapExtends state after := by
        refine ⟨⟨[], ?_⟩, ⟨[], ?_⟩, ⟨[], ?_⟩⟩ <;> rw [same, List.append_nil]
      exact ⟨after, 1, .pending ran (.pause after), returned.mapRow (keepRow retains), frames, values,
        by rw [same], by rw [same], by rw [same], retains, by rw [same]; exact normalized,
        meaning.mapRow (keepRow retains)⟩
    | cons pair rest ih =>
      intro state cursor processed reached active normalized space
      obtain ⟨p,q⟩ := pair
      obtain ⟨left, right, inputs, a, b⟩ := active.work.current
      obtain ⟨middle, spent, product, real, commit, grew, meaning⟩ := perPair reached active normalized inputs a b
      have updated := (active.with_buffers middle).mapRow (keepRow grew)
      obtain ⟨next, position, advanced⟩ := updated.advance commit meaning
      have nextPhase : middle.phase = .Normalize := by rw [commit.fields]; exact normalized
      have nextRoom : middle.values.val.length < Usize.max := by rw [commit.fields]; exact space
      obtain ⟨elapsed, prefixRun⟩ := reached
      have reachedNext : ∃ used, ReferenceRun before used [] .Pending middle :=
        ⟨elapsed + spent, prefixRun.append_pending real⟩
      obtain ⟨after, later, restRun, returned, frames, values, products, input, depth,
        retained, finalized, output⟩ := ih reachedNext advanced nextPhase nextRoom
      have priorPool : state.products.val <+: middle.products.val := ⟨product.toList, commit.products.symm⟩
      have fixedValues : middle.values.val = state.values.val := by rw [commit.fields]
      have fixedInput : middle.input = state.input := by rw [commit.fields]
      have fixedDepth : middle.depth = state.depth := by rw [commit.fields]
      refine ⟨after, spent + later, real.append_pending restRun, returned, frames,
        by simpa only [fixedValues, position.output] using values, priorPool.trans products,
        input.trans fixedInput, depth.trans fixedDepth, grew.trans retained, finalized, ?_⟩
      rw [position.output, position.operation] at output
      cases selected : pairProduct cursor.operation p q <;>
        simpa only [List.filterMap_cons, selected, Option.toList_none, Option.toList_some,
          List.append_nil, List.append_assoc, List.singleton_append] using output
  exact service todo ⟨0, .pause before⟩ known phase room

theorem CrossRound.finite {P : Program} {tape : source.SourceTape} {row : Usize → Span → Prop}
    {before : machine.Reference} {outer : List machine.Frame} {pair : machine.Cross}
    {done : ProductList} {todo : List (Chain × Chain)} {result : ProductList}
    (known : CrossRound P tape row before outer pair done todo result)
    (phase : before.phase = .Normalize) (room : before.values.val.length < Usize.max)
    (perPair : ∀ {state : machine.Reference} {cursor : machine.Cross} {processed : ProductList}
        {p q : Chain} {rest : List (Chain × Chain)} {left right : machine.Product},
      (∃ elapsed, ReferenceRun before elapsed [] .Pending state) →
      CrossRound P tape row state outer cursor processed ((p,q) :: rest) result →
      state.phase = .Normalize → PairAt state outer cursor left right →
      ProductAt row left p → ProductAt row right q →
      ∃ after steps product, ReferenceRun state steps [] .Pending after ∧
        CommittedPair { state with nodes := after.nodes, guards := after.guards, rows := after.rows }
          outer cursor product after ∧
        LeafHeapExtends state after ∧ PairResultAt row product (pairProduct cursor.operation p q)) :
    ∃ after steps, ReferenceRun before steps [] .Pending after ∧ Normalizing P tape row after result := by
  obtain ⟨after, steps, run, interpreted, _⟩ :=
    CrossRound.finite_framed (row := fun _ => row) known (fun _ meaning => meaning) phase room perPair
  exact ⟨after, steps, run, interpreted⟩

end RwLogVerified.DirectReference
