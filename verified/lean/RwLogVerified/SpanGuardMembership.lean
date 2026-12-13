import RwLogVerified.SpanAlternativeGuards

/-! Guard membership for endpoint bindings with existentially hidden variables. -/
namespace RwLogVerified.SpanGuardMembership

open Aeneas Aeneas.Std Result RwLog rwlog_certificate
open SourceCertificate (returnedBind)
open SpanGuards (Realizes WindowAt source_window_at)
open alloc.vec (Vec)
open span_match (Binding)

/-- Every membership decision agrees with existence of a satisfying valuation. -/
theorem window_observation {pattern tape scope nodes spell key S σ env handles}
    {bindings after : Vec Binding} {fuel remaining : Usize} {result : Option Bool}
    {guards : List Pat} {window : source.Window}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : WindowAt pattern tape spell handles window guards)
    (bound : SpanBindings.At bindings env)
    (realizes : Realizes scope nodes spell key env σ)
    (ran : span_match.membership_guards scope nodes pattern handles window bindings fuel =
      .ok (result, after, remaining)) :
    remaining.val ≤ fuel.val ∧ ∀ out, result = some out → (out = true ↔
      ∃ valuation, Realizes scope nodes spell key env valuation ∧
        ∀ c ∈ guards, c.bind valuation ∈ S.interp) := by
  unfold span_match.membership_guards at ran
  obtain ⟨⟨verdict, _, _⟩, observed, rest⟩ := returnedBind ran
  obtain ⟨budget, kept, exactAt⟩ := SpanGuards.window_observation known automaton typed bound realizes observed
  cases verdict with
  | some answer =>
    obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Result.ok_injective rest)
    refine ⟨budget, fun out decided => ⟨?_, ?_⟩⟩
    · intro yes
      exact ⟨σ, realizes, (exactAt out decided).mp yes⟩
    · rintro ⟨valuation, valid, held⟩
      have witnessed := SpanGuards.window_observation known automaton typed bound valid observed
      exact (witnessed.2.2 out decided).mpr held
  | none =>
    have accepts {saved : Vec Binding} {left : Usize}
        (room : left.val ≤ fuel.val)
        (witness : ∃ valuation, Realizes scope nodes spell key env valuation ∧
          ∀ c ∈ guards, c.bind valuation ∈ S.interp)
        (returned : ok (some true, saved, left) = .ok (result, after, remaining)) :
        remaining.val ≤ fuel.val ∧ ∀ out, result = some out → (out = true ↔
          ∃ valuation, Realizes scope nodes spell key env valuation ∧
            ∀ c ∈ guards, c.bind valuation ∈ S.interp) := by
      obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
      refine ⟨room, fun out decided => ?_⟩
      obtain rfl := (Option.some.inj decided).symm
      exact ⟨fun _ => witness, fun _ => rfl⟩
    obtain ⟨⟨witness, _, _⟩, checked, continued⟩ := returnedBind rest
    obtain ⟨spent, atNext, sound⟩ := SpanExistential.existential_guards_sound
      (assignment := none) known automaton typed kept realizes checked
    cases witness with
    | some witness =>
      cases witness
      exact accepts (spent.trans budget) (sound rfl) continued
    | none =>
      obtain ⟨⟨alternative, _, _⟩, searched, returned⟩ := returnedBind continued
      obtain ⟨cost, _, valid⟩ := SpanAlternativeGuards.sound known automaton typed atNext realizes searched
      have room := cost.trans (spent.trans budget)
      cases alternative with
      | none =>
        obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Result.ok_injective returned)
        exact ⟨room, by simp⟩
      | some witness =>
        cases witness
        exact accepts room (valid rfl) returned

theorem window_exact {pattern tape scope nodes spell key S σ env handles}
    {bindings after : Vec Binding} {fuel remaining : Usize} {out : Bool}
    {guards : List Pat} {window : source.Window}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : WindowAt pattern tape spell handles window guards)
    (bound : SpanBindings.At bindings env)
    (realizes : Realizes scope nodes spell key env σ)
    (ran : span_match.membership_guards scope nodes pattern handles window bindings fuel =
      .ok (some out, after, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = true ↔
      ∃ valuation, Realizes scope nodes spell key env valuation ∧
        ∀ c ∈ guards, c.bind valuation ∈ S.interp) := by
  obtain ⟨budget, decided⟩ := window_observation known automaton typed bound realizes ran
  exact ⟨budget, decided out rfl⟩

theorem guards_exact {tape scope nodes spell key S σ env}
    {bindings after : Vec Binding} {fuel remaining : Usize} {out : Bool}
    {span : SourceCertificate.RawSpan} {left right : Usize} {window : source.Window}
    (known : GroundCertificate.ScopeAt tape scope spell key S)
    (automaton : GroundAutomaton.AutomatonAt tape scope.automaton spell S)
    (typed : SourceCertificate.SpanAt tape span left right window)
    (bound : SpanBindings.At bindings env)
    (realizes : Realizes scope nodes spell key env σ)
    (ran : span_match.source_guards scope nodes window bindings fuel = .ok (some out, after, remaining)) :
    remaining.val ≤ fuel.val ∧ (out = true ↔
      ∃ valuation, Realizes scope nodes spell key env valuation ∧
        ∀ c ∈ (SourceCertificate.sourceSpan span).c, c.bind valuation ∈ S.interp) := by
  unfold span_match.source_guards at ran
  obtain ⟨prior, cached, resumed⟩ := returnedBind ran
  cases prior with
  | some verdict =>
    obtain ⟨same, _, rfl⟩ := Prod.mk.inj (Result.ok_injective resumed)
    cases Option.some.inj same
    refine ⟨Nat.le_refl _, ⟨?_, ?_⟩⟩
    · intro yes
      exact ⟨σ, realizes, (GroundCertificate.guards_correct known typed cached σ).mp yes⟩
    · rintro ⟨valuation, _, held⟩
      exact (GroundCertificate.guards_correct known typed cached valuation).mpr held
  | none =>
    exact window_exact known automaton (source_window_at known typed) bound realizes resumed

end RwLogVerified.SpanGuardMembership
