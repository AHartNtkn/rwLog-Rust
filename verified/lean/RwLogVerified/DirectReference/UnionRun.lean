import RwLogVerified.Gate

/-! Finite union traversal through the real normalization step. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result rwlog_certificate

/-- The union frame consumes the finite unfilled part of its ordered output.
The actual cursor appends one product for each copy and publishes one value
range after the last copy. -/
theorem finish_union {before : machine.Reference} {outer : List machine.Frame} {left right : machine.Range}
    {output : Usize} {expected : List machine.Product}
    (work : UnionWork before left right output expected)
    (top : before.frames.val = outer ++ [.Union left right output])
    (phase : before.phase = .Normalize)
    (productRoom : output.val + expected.length < Usize.max)
    (valueRoom : before.values.val.length < Usize.max) :
    ∃ after steps range, Gate.ReferenceRun before steps [] .Pending after ∧
      after.frames.val = outer ∧ after.values.val = before.values.val ++ [range] ∧
      range.first = output ∧ range.end = after.products.len ∧
      rangeProducts after range = expected ∧
      (∃ appended, after.products.val = before.products.val ++ appended) ∧
      after = { before with frames := after.frames, values := after.values, products := after.products } := by
  generalize rankAt : expected.length - (before.products.val.length - output.val) = rank
  induction rank using Nat.strong_induction_on generalizing before left right with
  | h rank ih =>
    have assigned := congrArg List.length work.ordered
    simp only [List.length_append, List.length_drop] at assigned
    have used : before.products.val.length < Usize.max := by have := work.outputBound; omega
    have step : before.step ⦃ event after => event = .Pending ∧ UnionStep before outer output expected after ⦄ :=
      step_top_pending_spec before outer (.Union left right output) top phase
        (union_work_spec before outer left right output expected work top used valueRoom)
    obtain ⟨⟨event, after⟩, ran, pending, observed⟩ := Gate.result_witness step
    subst event
    cases observed with
    | finished frames values same result =>
      have kept : after.products = before.products := by
        have projection := congrArg machine.Reference.products same
        exact projection
      let range : machine.Range := ⟨output, before.products.len⟩
      refine ⟨after, 1, range, .pending ran (.pause after), frames, values, rfl, ?_, result, ?_, ?_⟩
      · rw [kept]
      · exact ⟨[], by simp [kept]⟩
      · rw [kept, same]
    | @copied nextLeft nextRight product frames appended same remaining =>
      have counts := congrArg List.length remaining.ordered
      simp only [List.length_append, List.length_drop] at counts
      have added : after.products.val.length = before.products.val.length + 1 := by simp [appended]
      have less : expected.length - (after.products.val.length - output.val) < rank := by
        have := work.outputBound
        have := remaining.outputBound
        omega
      have keptValues : after.values = before.values := by
        have projection := congrArg machine.Reference.values same
        exact projection
      have nextPhase : after.phase = .Normalize := by
        have projection := congrArg machine.Reference.phase same
        exact projection.trans phase
      obtain ⟨final, steps, range, run, finished, values, start, stop, result, ⟨tail, pool⟩, exactState⟩ :=
        ih _ less remaining frames nextPhase (by rwa [keptValues]) rfl
      refine ⟨final, steps + 1, range, .pending ran run, finished, ?_, start, stop, result,
        ⟨product :: tail, ?_⟩, ?_⟩
      · rwa [keptValues] at values
      · simp [pool, appended, List.append_assoc]
      · calc
          final = { after with frames := final.frames, values := final.values, products := final.products } :=
            exactState
          _ = _ := by rw [same]

end RwLogVerified.DirectReference
