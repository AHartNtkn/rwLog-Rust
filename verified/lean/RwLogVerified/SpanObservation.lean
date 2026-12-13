import RwLogVerified.SpanGuards
import RwLogVerified.DirectReference.ReadSpanFinish

/-! Budgeted ground observations of checked scoped rows. -/

namespace RwLogVerified.SpanObservation

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open Runtime.Term (Node deref_list)
open SourceCertificate (returnedBind)
open family_membership (Port)
open alloc.vec (Vec)

theorem generated_observation {nodes : Slice Node} {spell : Nat → Sym}
    {scope : ground.Scope} {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    {patterns : Vec Node} {guards : Vec Usize} {row : machine.Row} {span : Span}
    {left right : Port} {a b : GTerm} {fuel remaining : Usize} {result : Option Bool}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    (machineAt : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : DirectReference.RowSpanAt patterns.deref spell guards.val row span)
    (first : FamilyKeys.PortAt scope.input nodes spell key left a)
    (second : FamilyKeys.PortAt scope.input nodes spell key right b)
    (ran : span_match.contains_generated scope nodes patterns.deref guards.deref row left right fuel =
      .ok (result, remaining)) :
    remaining.val ≤ fuel.val ∧
      ∀ out, result = some out → (out = true ↔ (a, b) ∈ span.denAt S.interp) := by
  unfold span_match.contains_generated at ran
  obtain ⟨cell, empty, initialized⟩ := returnedBind ran
  obtain ⟨bindings, pushed, matched⟩ := returnedBind initialized
  obtain ⟨⟨answer, _, leftFuel⟩, calculated, rest⟩ := returnedBind matched
  have initial := SpanBindings.initial empty pushed
  have vacant : SpanEndpoints.BindingsGround scope.input nodes spell key (fun _ => none) := by
    intro slot port absent
    simp at absent
  obtain ⟨leftover, matching⟩ := SpanEndpoints.match_ports_exact groundAt
    (.generated typed.left) (.generated typed.right) first second initial vacant calculated
  cases answer with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
    exact ⟨leftover, by simp⟩
  | some answer =>
    cases answer with
    | false =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
      refine ⟨leftover, ?_⟩
      intro out decided
      obtain rfl := Option.some.inj decided
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨σ, l, r, _⟩
        exact (matching σ ⟨by intro _ _ h; simp at h, l.symm, r.symm⟩).elim
    | true =>
      obtain ⟨⟨accepted, _, _⟩, guarded, returned⟩ := returnedBind rest
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
      obtain ⟨environment, atEnv, groundEnv, exactEndpoints⟩ := matching
      obtain ⟨σ, valuation⟩ := SpanEndpoints.extends_exists groundEnv
      have windowAt : SpanGuards.WindowAt (.Generated patterns.deref) tape spell guards.deref
          ⟨row.first_guard, row.end_guard⟩ span.c := by
        refine ⟨typed.guardCount, by simpa only [deref_list] using typed.guardBound, ?_⟩
        intro i pat expected
        obtain ⟨id, stored, term⟩ := typed.guardAt i pat expected
        exact ⟨id, by simpa only [deref_list] using stored, .generated term⟩
      obtain ⟨budget, correct⟩ := SpanGuards.window_observation groundAt machineAt windowAt atEnv valuation guarded
      refine ⟨budget.trans leftover, fun out decided => ⟨?_, ?_⟩⟩
      · intro trueAt
        obtain ⟨_, l, r⟩ := (exactEndpoints σ).mp valuation
        exact ⟨σ, l.symm, r.symm, (correct out decided).mp trueAt⟩
      · rintro ⟨witness, l, r, holds⟩
        have extended := (exactEndpoints witness).mpr ⟨by intro _ _ h; simp at h, l.symm, r.symm⟩
        have observed := SpanGuards.window_observation groundAt machineAt windowAt atEnv extended guarded
        exact (observed.2 out decided).mpr holds

theorem generated_exact {nodes : Slice Node} {spell : Nat → Sym}
    {scope : ground.Scope} {tape : source.SourceTape} {key : Nat → GTerm} {S : Sorts}
    {patterns : Vec Node} {guards : Vec Usize} {row : machine.Row} {span : Span}
    {left right : Port} {a b : GTerm} {fuel remaining : Usize} {out : Bool}
    (groundAt : GroundCertificate.ScopeAt tape scope spell key S)
    (machineAt : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : DirectReference.RowSpanAt patterns.deref spell guards.val row span)
    (first : FamilyKeys.PortAt scope.input nodes spell key left a)
    (second : FamilyKeys.PortAt scope.input nodes spell key right b)
    (ran : span_match.contains_generated scope nodes patterns.deref guards.deref row left right fuel =
      .ok (some out, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = true ↔ (a, b) ∈ span.denAt S.interp) := by
  obtain ⟨budget, correct⟩ := generated_observation groundAt machineAt typed first second ran
  exact ⟨budget, correct out rfl⟩

end RwLogVerified.SpanObservation
