import RwLogVerified.SpanAssignmentSearch
import RwLogVerified.SpanExistential

/-! A successful trial during the native assignment search witnesses all guards. -/
namespace RwLogVerified.SpanAlternativeGuards

open Aeneas Aeneas.Std Result ControlFlow RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open SpanGuards (Realizes WindowAt)
open alloc.vec (Vec)
open span_match (Binding)

private abbrev Cursor := Vec Binding × Usize × Vec Usize
private abbrev Answer := Option Unit × Vec Binding × Usize

private def StepAt (valid : Cursor → Prop) (meaning : Cursor → Answer → Prop)
    (before : Cursor) : ControlFlow Cursor Answer → Prop
  | .done answer => meaning before answer
  | .cont next =>
      next.2.1.val < before.2.1.val ∧ valid next ∧ ∀ answer, meaning next answer → meaning before answer

/-- Searching alternative assignments can only spend fuel and preserves the
endpoint environment. A successful search supplies one common guard valuation. -/
theorem sound {pattern tape scope nodes spell key S σ env handles window}
    {bindings after : Vec Binding} {fuel remaining : Usize} {result : Option Unit} {guards : List Pat}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : WindowAt pattern tape spell handles window guards)
    (bound : SpanBindings.At bindings env)
    (realizes : Realizes scope nodes spell key env σ)
    (ran : span_match.alternative_guards scope nodes pattern handles window bindings fuel =
      .ok (result, after, remaining)) :
    remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      (result = some () → ∃ valuation, Realizes scope nodes spell key env valuation ∧
        ∀ c ∈ guards, c.bind valuation ∈ S.interp) := by
  let witness : Prop := ∃ valuation, Realizes scope nodes spell key env valuation ∧
    ∀ c ∈ guards, c.bind valuation ∈ S.interp
  change remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧ (result = some () → witness)
  have unavailable {balance : Usize} (used : balance.val ≤ fuel.val)
      (returned : ok (none, bindings, balance) = .ok (result, after, remaining)) :
      remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧ (result = some () → witness) := by
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
    exact ⟨used, bound, by simp⟩
  unfold span_match.alternative_guards at ran
  obtain ⟨⟨collected, _⟩, gathered, setup⟩ := returnedBind ran
  have collectionBudget := SpanAssignmentSearch.collect_hidden_slots_budget gathered
  cases collected with
  | none => exact unavailable collectionBudget setup
  | some order =>
    obtain ⟨indices, slots⟩ := order
    obtain ⟨⟨initial, initialFuel⟩, initialized, started⟩ := returnedBind setup
    have initialBudget := SpanAssignmentSearch.initial_states_budget initialized
    have setupBudget := initialBudget.trans collectionBudget
    cases initial with
    | none => exact unavailable setupBudget started
    | some states =>
      let valid (before : Cursor) := SpanBindings.At before.1 env
      let meaning (before : Cursor) (answer : Answer) := answer.2.2.val ≤ before.2.1.val ∧
        SpanBindings.At answer.2.1 env ∧ (answer.1 = some () → witness)
      unfold span_match.alternative_guards_loop at started
      have loopSound : meaning (bindings, initialFuel, states) (result, after, remaining) := by
        refine SpanGuards.metered_loop (fuel := fun before : Cursor => before.2.1.val)
          (valid := valid) (meaning := meaning) ?_ bound started
        rintro ⟨buffer, budget, current⟩ atBuffer event stepped
        suffices progress : StepAt valid meaning (buffer, budget, current) event by
          cases event <;> exact progress
        have finish {out : Option Unit} {saved : Vec Binding} {left : Usize}
            (used : left.val ≤ budget.val) (kept : SpanBindings.At saved env)
            (denotes : out = some () → witness)
            (returned : ok (done (out, saved, left)) = .ok event) :
            StepAt valid meaning (buffer, budget, current) event := by
          obtain rfl := (Result.ok_injective returned).symm
          exact ⟨used, kept, denotes⟩
        change span_match.alternative_guards_loop.body scope.input scope.automaton nodes pattern handles
          window slots indices buffer budget current = .ok event at stepped
        unfold span_match.alternative_guards_loop.body at stepped
        obtain ⟨⟨paid, _⟩, charged, trial⟩ := returnedBind stepped
        have used := SpanGuards.spend_exact charged
        cases paid with
        | false => exact finish used.1 atBuffer (by simp) trial
        | true =>
          obtain ⟨⟨trialResult, afterTrial, _⟩, tested, continued⟩ := returnedBind trial
          obtain ⟨work, kept, checked⟩ := SpanExistential.existential_guards_sound
            (assignment := some ⟨indices, current⟩)
            known automaton typed atBuffer realizes tested
          have trialBudget := work.trans_lt (used.2 rfl)
          cases trialResult with
          | some accepted =>
            cases accepted
            exact finish trialBudget.le kept checked (by with_unfolding_all exact continued)
          | none =>
            simp [core.option.Option.is_some] at continued
            obtain ⟨⟨advanced, next, nextFuel⟩, moved, returned⟩ := returnedBind continued
            have nextBudget := (SpanAssignmentSearch.advance_states_budget moved).trans_lt trialBudget
            cases advanced with
            | false => exact finish (out := none) nextBudget.le kept (by simp) (by with_unfolding_all exact returned)
            | true =>
              have again : ok (cont (afterTrial, nextFuel, next)) = .ok event := by
                with_unfolding_all exact returned
              obtain rfl := (Result.ok_injective again).symm
              exact ⟨nextBudget, kept, fun _ ⟨spent, frame, verified⟩ =>
                ⟨spent.trans nextBudget.le, frame, verified⟩⟩
      exact ⟨loopSound.1.trans setupBudget, loopSound.2⟩

end RwLogVerified.SpanAlternativeGuards
