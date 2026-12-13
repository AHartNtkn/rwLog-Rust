import RwLogVerified.SpanGuards

/-! Interpretation of the native per-guard witness check under one valuation. -/
namespace RwLogVerified.SpanWitnessGuard

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open SpanEndpoints (PatternAt pattern_head)
open SpanGuards (HiddenAt Realizes state_exact)
open alloc.vec (Vec)
open span_match (Binding)

private theorem disequality_requirement_at {pattern tape scope spell key S guard pat left right}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (typed : PatternAt tape spell pattern guard pat)
    (ran : span_match.disequality_requirement scope.input pattern guard = .ok (some (left, right))) :
    ∃ lhs rhs, PatternAt tape spell pattern left lhs ∧ PatternAt tape spell pattern right rhs ∧
      pat = .app (.app (.sym neSym) lhs) rhs := by
  unfold span_match.disequality_requirement at ran
  cases builtin : scope.input.disequality with
  | none => simp [builtin] at ran
  | some builtinCode =>
    obtain ⟨_, root, shape⟩ := pattern_head known typed
    simp only [builtin, root, bind_ok] at ran
    cases shape with
    | var _ | sym _ => simp at ran
    | @app _ actualRight _ _ headAt rightAt =>
      obtain ⟨_, head, headShape⟩ := pattern_head known headAt
      simp only [head, bind_ok] at ran
      cases headShape with
      | var _ | sym _ => simp at ran
      | @app _ actualLeft _ _ operatorAt leftAt =>
        obtain ⟨_, operator, operatorShape⟩ := pattern_head known operatorAt
        simp only [operator, bind_ok] at ran
        cases operatorShape with
        | var _ | app _ _ => simp at ran
        | sym code =>
          by_cases same : code = builtinCode
          · have operands : actualLeft = left ∧ actualRight = right := by
              simpa [same] using ran
            obtain ⟨rfl, rfl⟩ := operands
            exact ⟨_, _, leftAt, rightAt, by
              rw [same, known.spells builtinCode neSym (known.disequality_name builtinCode builtin)]⟩
          · simp [same] at ran

/-- A successful native check proves the guard under the shared valuation.
An inconclusive check still preserves the bindings and the fuel bound. -/
theorem checked {pattern tape scope nodes spell key S σ env stateAt hidden guard pat}
    {bindings after : Vec Binding} {fuel remaining : Usize} {out : Option Unit}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (model : GroundAutomaton.ModelAt tape scope.automaton spell S stateAt)
    (typed : PatternAt tape spell pattern guard pat)
    (realizes : Realizes scope nodes spell key env σ)
    (bound : SpanBindings.At bindings env)
    (hiddenAt : HiddenAt scope.automaton pattern (some hidden) env σ stateAt)
    (ran : span_match.witness_guard scope nodes pattern guard hidden bindings fuel =
      .ok (out, after, remaining)) :
    remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
      (out = some () → pat.bind σ ∈ S.interp) := by
  have finish {verdict : Option Unit} {saved : Vec Binding} {balance : Usize}
      (used : balance.val ≤ fuel.val) (kept : SpanBindings.At saved env)
      (truth : verdict = some () → pat.bind σ ∈ S.interp)
      (returned : ok (verdict, saved, balance) = .ok (out, after, remaining)) :
      remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
        (out = some () → pat.bind σ ∈ S.interp) := by
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
    exact ⟨used, kept, truth⟩
  have stop {saved : Vec Binding} {balance : Usize}
      (used : balance.val ≤ fuel.val) (kept : SpanBindings.At saved env)
      (returned : ok (none, saved, balance) = .ok (out, after, remaining)) :
      remaining.val ≤ fuel.val ∧ SpanBindings.At after env ∧
        (out = some () → pat.bind σ ∈ S.interp) :=
    finish used kept (by simp) returned
  unfold span_match.witness_guard at ran
  obtain ⟨sort, recognized, branch⟩ := returnedBind ran
  cases sort with
  | some sort =>
    obtain ⟨argument, column⟩ := sort
    obtain ⟨code, label, arg, argumentAt, named, selected, shape⟩ :=
      SpanGuards.sort_requirement_at known model typed recognized
    obtain ⟨⟨chosen, _, _⟩, ranState, tested⟩ := returnedBind branch
    obtain ⟨used, kept, exactState⟩ :=
      state_exact (pattern := pattern) (hidden := some hidden) known model realizes bound hiddenAt (.pattern argumentAt) ranState
    cases chosen with
    | none => exact stop used kept tested
    | some chosen =>
      obtain ⟨member, found, returned⟩ := returnedBind tested
      cases member with
      | none => exact stop used kept returned
      | some member =>
        cases member with
        | false => exact stop used kept returned
        | true =>
          refine finish used kept (fun _ => ?_) returned
          rw [shape]
          simpa only [Term.bind, Sorts.sort_mem_interp] using
            (model.column named selected (exactState chosen rfl) found).mp rfl
  | none =>
    obtain ⟨operands, recognized, branch⟩ := returnedBind branch
    cases operands with
    | none => exact stop le_rfl bound branch
    | some pair =>
      obtain ⟨left, right⟩ := pair
      obtain ⟨lhs, rhs, leftAt, rightAt, shape⟩ := disequality_requirement_at known typed recognized
      obtain ⟨⟨leftState, _, _⟩, ranLeft, branch⟩ := returnedBind branch
      obtain ⟨leftUsed, leftKept, leftKnown⟩ :=
        state_exact (pattern := pattern) (hidden := some hidden) known model realizes bound hiddenAt (.pattern leftAt) ranLeft
      cases leftState with
      | none => exact stop leftUsed leftKept branch
      | some leftState =>
        obtain ⟨⟨rightState, _, _⟩, ranRight, returned⟩ := returnedBind branch
        obtain ⟨rightUsed, rightKept, rightKnown⟩ :=
          state_exact (pattern := pattern) (hidden := some hidden) known model realizes leftKept hiddenAt (.pattern rightAt) ranRight
        have used := rightUsed.trans leftUsed
        cases rightState with
        | none => exact stop used rightKept returned
        | some rightState =>
          by_cases same : leftState = rightState
          · exact stop used rightKept (by simpa [same] using returned)
          · have unequal : lhs.bind σ ≠ rhs.bind σ := by
              intro equal
              have rhsState := rightKnown rightState rfl
              rw [← equal] at rhsState
              exact same (model.functional (leftKnown leftState rfl) rhsState)
            have different : leftState.val ≠ rightState.val :=
              fun equal => same (UScalar.eq_of_val_eq equal)
            refine finish (verdict := some ()) used rightKept (fun _ => ?_)
              (by simpa [different] using returned)
            rw [shape]
            simpa [Term.bind, Sorts.interp, Sorts.Holds] using unequal

end RwLogVerified.SpanWitnessGuard
