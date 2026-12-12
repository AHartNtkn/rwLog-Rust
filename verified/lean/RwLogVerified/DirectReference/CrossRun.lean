import RwLogVerified.Gate
import RwLogVerified.DirectReference.CrossWork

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

/-- If each currently selected pair can finish by actual native steps, the
whole Cartesian cursor finishes by actual native steps. The pair proof
supplies the checked survivor and its physical commit. The induction uses
only the tail of the existing ordered pair list as its measure. -/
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
        PairResultAt row product (pairProduct cursor.operation p q)) :
    ∃ after steps, ReferenceRun before steps [] .Pending after ∧ Normalizing P tape row after result := by
  have service : ∀ (remaining : List (Chain × Chain)) {state : machine.Reference} {cursor : machine.Cross}
      {processed : ProductList}, (∃ elapsed, ReferenceRun before elapsed [] .Pending state) →
      CrossRound P tape row state outer cursor processed remaining result →
      state.phase = .Normalize → state.values.val.length < Usize.max →
      ∃ after steps, ReferenceRun state steps [] .Pending after ∧ Normalizing P tape row after result := by
    intro remaining
    induction remaining with
    | nil =>
      intro state cursor processed reached active normalized space
      obtain ⟨⟨event, after⟩, ran, pending, returned⟩ := Gate.result_witness
        (step_cross_finish_normalizing active normalized active.work.exhausted space)
      subst event
      exact ⟨after, 1, .pending ran (.pause after), returned⟩
    | cons pair rest ih =>
      intro state cursor processed reached active normalized space
      obtain ⟨p,q⟩ := pair
      obtain ⟨left, right, inputs, a, b⟩ := active.work.current
      obtain ⟨middle, spent, product, real, commit, meaning⟩ := perPair reached active normalized inputs a b
      obtain ⟨next, advanced⟩ := (active.with_buffers middle).advance commit meaning
      have nextPhase : middle.phase = .Normalize := by rw [commit.fields]; exact normalized
      have nextRoom : middle.values.val.length < Usize.max := by rw [commit.fields]; exact space
      obtain ⟨elapsed, prefixRun⟩ := reached
      have reachedNext : ∃ used, ReferenceRun before used [] .Pending middle :=
        ⟨elapsed + spent, prefixRun.append_pending real⟩
      obtain ⟨after, later, restRun, returned⟩ := ih reachedNext advanced nextPhase nextRoom
      exact ⟨after, spent + later, real.append_pending restRun, returned⟩
  exact service todo ⟨0, .pause before⟩ known phase room

end RwLogVerified.DirectReference
