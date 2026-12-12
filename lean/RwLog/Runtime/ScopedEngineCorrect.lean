import RwLog.Runtime.DemandSemantics
import RwLog.Runtime.EngineCorrect
import RwLog.Runtime.DeliveryInvariant

/-!
A physical table ID names one immutable instruction and ground binding
key. The contracts below describe that table's row observations and its
recorded reader registrations. They apply to the live snapshot without
identifying every restricted producer at the same instruction.
-/

namespace RwLog.Runtime.ScopedEngineCorrect

open Optimized DemandSemantics DecodedPlan

structure Demand where
  pc : Nat
  key : Bindings

abbrev Observed := Nat → Demand → Assignment → Prop

variable (plan : DecodedPlan) (M : Interp)

def Allowed (demand : Demand) (depth : Nat) (σ : Assignment) : Prop :=
  Holds demand.key σ ∧ plan.DerivesWithin M depth demand.pc σ

/-- Activation may certify that the incoming key clashes with mandatory
facts. Such a table has no valid assignment at any source stage. -/
def EmptyDemand (demand : Demand) : Prop :=
  ∀ depth σ, ¬ Allowed plan M demand depth σ

/-- Exact emptiness of either closed restricted operand refutes the
parent conjunction at every source stage. The other producer may remain live. -/
theorem empty_both_of_closed_operand {demand : Demand} {left right : Nat}
    {leftFacts rightFacts leftKey rightKey : Bindings}
    (instruction : plan.nodes[demand.pc]? = some (.both left right))
    (leftNarrow : Narrowed demand.key rightFacts leftKey) (rightNarrow : Narrowed demand.key leftFacts rightKey)
    (mandatoryL : ∀ k σ, plan.DerivesWithin M k left σ → Holds leftFacts σ)
    (mandatoryR : ∀ k σ, plan.DerivesWithin M k right σ → Holds rightFacts σ)
    (empty : EmptyDemand plan M ⟨left, leftKey⟩ ∨ EmptyDemand plan M ⟨right, rightKey⟩) :
    EmptyDemand plan M demand := by
  rintro depth σ ⟨requested, derived⟩
  have premises : plan.DerivesWithin M depth left σ ∧ plan.DerivesWithin M depth right σ := by
    cases derived with
    | both other a b =>
      cases Option.some.inj (instruction.symm.trans other)
      exact ⟨a, b⟩
    | _ => simp_all
  have restricted := (both_restricted leftNarrow rightNarrow (mandatoryL depth) (mandatoryR depth) σ).mp
    ⟨requested, premises.1, premises.2⟩
  exact empty.elim (fun absent => absent depth σ restricted.1) (fun absent => absent depth σ restricted.2)

def Supported (obs : Observed) : Prop :=
  ∀ fuel demand σ, obs fuel demand σ → ∃ depth, Allowed plan M demand depth σ

/-- Successful registration and eventual delivery for each required
demanded operator. Optional facts come from checked mandatory summaries.
The service horizon is uniform over each captured row snapshot. -/
structure Progress (active : Demand → Prop) (obs : Observed)
    (available : Demand → Prop := active) : Prop where
  grows : ∀ {earlier later}, earlier ≤ later → ∀ {demand σ}, obs earlier demand σ → obs later demand σ
  unit : ∀ demand, active demand → plan.nodes[demand.pc]? = some .unit →
    ∃ later, ∀ σ, Holds demand.key σ → obs later demand σ
  equation : ∀ demand left right, active demand → plan.nodes[demand.pc]? = some (.equation left right) →
    ∃ later, ∀ σ, Holds demand.key σ → left.bind σ = right.bind σ → obs later demand σ
  domain : ∀ demand constraint, active demand → plan.nodes[demand.pc]? = some (.domain constraint) →
    ∃ later, ∀ σ, Holds demand.key σ → constraint.bind σ ∈ M → obs later demand σ
  choice : ∀ demand left right, active demand → plan.nodes[demand.pc]? = some (.choice left right) →
    EmptyDemand plan M demand ∨
      (available ⟨left, demand.key⟩ ∧ available ⟨right, demand.key⟩ ∧
        ∀ earlier, ∃ later, ∀ σ, obs earlier ⟨left, demand.key⟩ σ ∨ obs earlier ⟨right, demand.key⟩ σ →
          obs later demand σ)
  both : ∀ demand left right, active demand → plan.nodes[demand.pc]? = some (.both left right) →
    EmptyDemand plan M demand ∨
      ∃ leftFacts rightFacts leftKey rightKey,
        Narrowed demand.key rightFacts leftKey ∧ Narrowed demand.key leftFacts rightKey ∧
        (∀ k σ, plan.DerivesWithin M k left σ → Holds leftFacts σ) ∧
        (∀ k σ, plan.DerivesWithin M k right σ → Holds rightFacts σ) ∧
        available ⟨left, leftKey⟩ ∧ available ⟨right, rightKey⟩ ∧
        ∀ earlier, ∃ later, ∀ σ, obs earlier ⟨left, leftKey⟩ σ → obs earlier ⟨right, rightKey⟩ σ → obs later demand σ
  hide : ∀ demand count body, active demand → plan.nodes[demand.pc]? = some (.hide count body) →
    EmptyDemand plan M demand ∨
      ∃ bodyKey, Shifted count demand.key bodyKey ∧ available ⟨body, bodyKey⟩ ∧
        ∀ earlier, ∃ later, ∀ σ (locals : Fin count → GTerm),
          obs earlier ⟨body, bodyKey⟩ (σ.enter locals) → obs later demand σ
  call : ∀ demand target left right, active demand → plan.nodes[demand.pc]? = some (.call target left right) →
    EmptyDemand plan M demand ∨
      ∃ bodyKey, ProjectsCall demand.key bodyKey left right ∧ available ⟨target, bodyKey⟩ ∧
        ∀ earlier, ∃ later, ∀ σ τ, Holds demand.key σ → τ 0 = σ left → τ 1 = σ right →
          obs earlier ⟨target, bodyKey⟩ τ → obs later demand σ

variable {plan M} {active available : Demand → Prop} {obs : Observed}
variable {P : Program}

private theorem pruned_cover (bodies : ∀ name, plan.Encoded (plan.body name) (compileGraph (P.body name)))
    (depth : Nat) {demand : Demand} {graph : Graph} (encoded : plan.Encoded demand.pc graph)
    (pruned : EmptyDemand plan M demand) :
    ∃ fuel, ∀ σ, Holds demand.key σ → graph.holds M (Inference.callStage P M depth) σ → obs fuel demand σ := by
  refine ⟨0, fun σ key holds => ?_⟩
  exact (pruned depth σ ⟨key, (plan.derives_exact bodies M depth encoded σ).mpr holds⟩).elim

def Saved {plan : DecodedPlan} {M : Interp} (demand : Demand) (obs : Observed) : Prop :=
  ∃ fuel, ∀ depth σ, Allowed plan M demand depth σ → obs fuel demand σ

/-- Ready producers either belong to this execution scope or already hold
a complete retained answer family. The latter needs no further service. -/
def ReadyProducers {plan : DecodedPlan} {M : Interp} (active available : Demand → Prop) (obs : Observed) : Prop :=
  ∀ demand, available demand → active demand ∨ Saved (plan := plan) (M := M) demand obs

private theorem cover_available (routes : ReadyProducers (plan := plan) (M := M) active available obs)
    (bodies : ∀ name, plan.Encoded (plan.body name) (compileGraph (P.body name)))
    (depth : Nat) {pc : Nat} {g : Graph} (encoded : plan.Encoded pc g)
    (key : Bindings) (needed : available ⟨pc, key⟩)
    (localCover : active ⟨pc, key⟩ →
      ∃ fuel, ∀ σ, Holds key σ → g.holds M (Inference.callStage P M depth) σ → obs fuel ⟨pc, key⟩ σ) :
    ∃ fuel, ∀ σ, Holds key σ → g.holds M (Inference.callStage P M depth) σ → obs fuel ⟨pc, key⟩ σ := by
  rcases routes _ needed with current | ⟨fuel, saved⟩
  · exact localCover current
  · exact ⟨fuel, fun σ keyHolds stage => saved depth σ
      ⟨keyHolds, (plan.derives_exact bodies M depth encoded σ).mpr stage⟩⟩

private theorem encoded_covered_of_calls (progress : Progress plan M active obs available)
    (routes : ReadyProducers (plan := plan) (M := M) active available obs)
    (bodies : ∀ name, plan.Encoded (plan.body name) (compileGraph (P.body name)))
    (depth : Nat)
    (calls : ∀ demand name left right, active demand →
      plan.nodes[demand.pc]? = some (.call (plan.body name) left right) →
      ∃ fuel, ∀ σ, Holds demand.key σ →
        (σ left, σ right) ∈ Inference.callStage P M depth name → obs fuel demand σ)
    {pc : Nat} {g : Graph} (encoded : plan.Encoded pc g) (key : Bindings) (needed : available ⟨pc, key⟩) :
    ∃ fuel, ∀ σ, Holds key σ → g.holds M (Inference.callStage P M depth) σ → obs fuel ⟨pc, key⟩ σ := by
  induction encoded generalizing key with
  | empty _ => exact ⟨0, fun _ _ impossible => impossible.elim⟩
  | unit read =>
    apply cover_available routes bodies depth (.unit read) key needed
    intro current
    obtain ⟨fuel, service⟩ := progress.unit _ current read
    exact ⟨fuel, fun σ demand _ => service σ demand⟩
  | equation read =>
    exact cover_available routes bodies depth (.equation read) key needed
      (fun current => progress.equation _ _ _ current read)
  | domain read =>
    exact cover_available routes bodies depth (.domain read) key needed
      (fun current => progress.domain _ _ current read)
  | call read =>
    exact cover_available routes bodies depth (.call read) key needed (fun current => calls _ _ _ _ current read)
  | choice read left right ihl ihr =>
    apply cover_available routes bodies depth (.choice read left right) key needed
    intro current
    rcases progress.choice _ _ _ current read with pruned | ⟨leftActive, rightActive, service⟩
    · exact pruned_cover bodies depth (.choice read left right) pruned
    · obtain ⟨lClock, lCover⟩ := ihl key leftActive
      obtain ⟨rClock, rCover⟩ := ihr key rightActive
      obtain ⟨fuel, work⟩ := service (max lClock rClock)
      refine ⟨fuel, fun σ demand holds => ?_⟩
      rcases holds with first | second
      · exact work σ (Or.inl (progress.grows (Nat.le_max_left _ _) (lCover σ demand first)))
      · exact work σ (Or.inr (progress.grows (Nat.le_max_right _ _) (rCover σ demand second)))
  | both read left right ihl ihr =>
    apply cover_available routes bodies depth (.both read left right) key needed
    intro current
    rcases progress.both _ _ _ current read with pruned |
      ⟨_, _, leftKey, rightKey, ln, rn, mandatoryL, mandatoryR, leftActive, rightActive, service⟩
    · exact pruned_cover bodies depth (.both read left right) pruned
    · obtain ⟨lClock, lCover⟩ := ihl leftKey leftActive
      obtain ⟨rClock, rCover⟩ := ihr rightKey rightActive
      obtain ⟨fuel, work⟩ := service (max lClock rClock)
      refine ⟨fuel, fun σ demand holds => ?_⟩
      have leftFacts := mandatoryL depth σ ((plan.derives_exact bodies M depth left σ).mpr holds.1)
      have rightFacts := mandatoryR depth σ ((plan.derives_exact bodies M depth right σ).mpr holds.2)
      have leftDemand := narrowed_holds ln demand rightFacts
      have rightDemand := narrowed_holds rn demand leftFacts
      exact work σ (progress.grows (Nat.le_max_left _ _) (lCover σ leftDemand holds.1))
        (progress.grows (Nat.le_max_right _ _) (rCover σ rightDemand holds.2))
  | hide read body ih =>
    apply cover_available routes bodies depth (.hide read body) key needed
    intro current
    rcases progress.hide _ _ _ current read with pruned | ⟨bodyKey, shift, bodyActive, service⟩
    · exact pruned_cover bodies depth (.hide read body) pruned
    · obtain ⟨before, cover⟩ := ih bodyKey bodyActive
      obtain ⟨fuel, work⟩ := service before
      refine ⟨fuel, fun σ demand holds => ?_⟩
      obtain ⟨locals, bodyHolds⟩ := holds
      exact work σ locals (cover _ ((shifted_holds shift σ locals).mpr demand) bodyHolds)

/-- Each requested table covers all assignments satisfying its own key
and any one finite source stage. Recursive calls use a strictly earlier
stage, even when their physical table IDs form a cycle. -/
theorem encoded_stage_covered_of_ready (progress : Progress plan M active obs available)
    (routes : ReadyProducers (plan := plan) (M := M) active available obs)
    (bodies : ∀ name, plan.Encoded (plan.body name) (compileGraph (P.body name)))
    (depth : Nat) {pc : Nat} {g : Graph} (encoded : plan.Encoded pc g)
    (key : Bindings) (needed : available ⟨pc, key⟩) :
    ∃ fuel, ∀ σ, Holds key σ → g.holds M (Inference.callStage P M depth) σ → obs fuel ⟨pc, key⟩ σ := by
  induction depth generalizing pc g key with
  | zero =>
    apply encoded_covered_of_calls progress routes bodies 0 _ encoded key needed
    intro demand name left right _ _
    exact ⟨0, fun _ _ impossible => impossible.elim⟩
  | succ depth ih =>
    apply encoded_covered_of_calls progress routes bodies (depth + 1) _ encoded key needed
    intro demand name left right demanded read
    rcases progress.call demand (plan.body name) left right demanded read with pruned |
      ⟨bodyKey, projects, bodyActive, service⟩
    · exact pruned_cover bodies (depth + 1) (.call read) pruned
    · obtain ⟨before, cover⟩ := ih (bodies name) bodyKey bodyActive
      obtain ⟨after, work⟩ := service before
      refine ⟨after, fun σ keyHolds pair => ?_⟩
      change (σ left, σ right) ∈ denoteAt M (Inference.callStage P M depth) (P.body name) at pair
      rw [← compileGraph_paired M (Inference.callStage P M depth)] at pair
      have full := (call_restricted projects ((compileGraph (P.body name)).holds M
        (Inference.callStage P M depth)) σ).mp ⟨keyHolds, pair⟩
      obtain ⟨τ, leftPort, rightPort, restricted, bodyHolds, _⟩ := full
      exact work σ τ keyHolds leftPort rightPort (cover τ restricted bodyHolds)

theorem encoded_stage_covered (progress : Progress plan M active obs)
    (bodies : ∀ name, plan.Encoded (plan.body name) (compileGraph (P.body name)))
    (depth : Nat) {pc : Nat} {g : Graph} (encoded : plan.Encoded pc g)
    (key : Bindings) (needed : active ⟨pc, key⟩) :
    ∃ fuel, ∀ σ, Holds key σ → g.holds M (Inference.callStage P M depth) σ → obs fuel ⟨pc, key⟩ σ :=
  encoded_stage_covered_of_ready progress (fun _ h => .inl h) bodies depth encoded key needed

/-- At a settled snapshot, follow the given finite derivation at its
actual plan addresses. Previously sealed inputs supply their saved rows.
A cyclic dependency uses a strictly smaller derivation at each call. -/
theorem component_exact {rows : Demand → Assignment → Prop} (progress : Progress plan M active (fun _ => rows) available)
    (routes : ReadyProducers (plan := plan) (M := M) active available (fun _ => rows))
    (sound : Supported plan M (fun _ => rows))
    {demand : Demand} (needed : available demand) (σ : Assignment) :
    rows demand σ ↔ ∃ depth, Allowed plan M demand depth σ := by
  constructor
  · exact sound 0 demand σ
  · rintro ⟨depth, pins, derived⟩
    have ready {depth pc σ key} (proof : plan.DerivesWithin M depth pc σ) (pins : Holds key σ)
        (needed : available ⟨pc, key⟩) (localCover : active ⟨pc, key⟩ → rows ⟨pc, key⟩ σ) :
        rows ⟨pc, key⟩ σ := by
      rcases routes _ needed with activeDemand | ⟨_, saved⟩
      · exact localCover activeDemand
      · exact saved depth σ ⟨pins, proof⟩
    rcases demand with ⟨pc, key⟩
    change plan.DerivesWithin M depth pc σ at derived
    change Holds key σ at pins
    induction derived generalizing key with
    | unit read =>
      apply ready (depth := 0) (.unit read) pins needed
      intro active
      obtain ⟨_, covered⟩ := progress.unit _ active read
      exact covered _ pins
    | equation read same =>
      apply ready (depth := 0) (.equation read same) pins needed
      intro active
      obtain ⟨_, covered⟩ := progress.equation _ _ _ active read
      exact covered _ pins same
    | domain read holds =>
      apply ready (depth := 0) (.domain read holds) pins needed
      intro active
      obtain ⟨_, covered⟩ := progress.domain _ _ active read
      exact covered _ pins holds
    | choiceLeft read held ih =>
      apply ready (.choiceLeft read held) pins needed
      intro active
      rcases progress.choice _ _ _ active read with pruned | ⟨left, _, service⟩
      · exact (pruned _ _ ⟨pins, .choiceLeft read held⟩).elim
      · obtain ⟨_, covered⟩ := service 0
        exact covered _ (.inl (ih key left pins))
    | choiceRight read held ih =>
      apply ready (.choiceRight read held) pins needed
      intro active
      rcases progress.choice _ _ _ active read with pruned | ⟨_, right, service⟩
      · exact (pruned _ _ ⟨pins, .choiceRight read held⟩).elim
      · obtain ⟨_, covered⟩ := service 0
        exact covered _ (.inr (ih key right pins))
    | both read heldLeft heldRight ihLeft ihRight =>
      apply ready (.both read heldLeft heldRight) pins needed
      intro active
      rcases progress.both _ _ _ active read with pruned |
        ⟨_, _, _, _, narrowLeft, narrowRight, factsLeft, factsRight, left, right, service⟩
      · exact (pruned _ _ ⟨pins, .both read heldLeft heldRight⟩).elim
      · obtain ⟨_, covered⟩ := service 0
        exact covered _ (ihLeft _ left (narrowed_holds narrowLeft pins (factsRight _ _ heldRight)))
          (ihRight _ right (narrowed_holds narrowRight pins (factsLeft _ _ heldLeft)))
    | @hide _ _ _ _ σ locals read held ih =>
      apply ready (.hide read held) pins needed
      intro active
      rcases progress.hide _ _ _ active read with pruned | ⟨_, shift, body, service⟩
      · exact (pruned _ _ ⟨pins, .hide read held⟩).elim
      · obtain ⟨_, covered⟩ := service 0
        exact covered σ locals (ih _ body ((shifted_holds shift σ locals).mpr pins))
    | call read left right held ih =>
      apply ready (.call read left right held) pins needed
      intro active
      rcases progress.call _ _ _ _ active read with pruned | ⟨_, projects, body, service⟩
      · exact (pruned _ _ ⟨pins, .call read left right held⟩).elim
      · obtain ⟨_, covered⟩ := service 0
        exact covered _ _ pins left right (ih _ body (projects_holds projects pins left right))

/-- Public observation reads the root with the initial empty key. Other
tables, including other restrictions of the root PC, remain internal. -/
def rootReport (plan : DecodedPlan) (obs : Observed) (fuel : Nat) : PRel :=
  plan.rootReport (fun pc => obs fuel ⟨pc, []⟩)

theorem root_report_sound {q : Rel} (compiled : plan.SourceAt P q)
    (sound : Supported plan plan.sorts.interp obs) (fuel : Nat) :
    rootReport plan obs fuel ⊆ P.pairs q := by
  apply DecodedPlan.root_report_sound plan compiled
  intro pc σ present
  obtain ⟨depth, _, derivation⟩ := sound fuel ⟨pc, []⟩ σ present
  exact ⟨depth, derivation⟩

theorem root_covers_stages {q : Rel} (compiled : plan.SourceAt P q)
    (progress : Progress plan plan.sorts.interp active obs) (rootActive : active ⟨plan.root, []⟩) :
    Inference.CoversStages P q (rootReport plan obs) := by
  intro depth
  have source : Progress plan P.sorts.interp active obs := compiled.sorts_eq ▸ progress
  obtain ⟨fuel, cover⟩ := encoded_stage_covered source compiled.bodies depth compiled.root [] rootActive
  refine ⟨fuel, ?_⟩
  rintro pair ⟨σ, left, right, holds⟩
  exact ⟨σ, left, right, cover σ (by simp [Holds]) holds⟩

theorem root_symbolic_coverage {q : Rel} (compiled : plan.SourceAt P q)
    (progress : Progress plan plan.sorts.interp active obs) (rootActive : active ⟨plan.root, []⟩)
    {span : Span} (derived : Derives P q span) :
    ∃ fuel, span.denAt P.sorts.interp ⊆ rootReport plan obs fuel :=
  Inference.source_span_covered (root_covers_stages compiled progress rootActive) derived

theorem root_matches_epoch_reference {q : Rel} (compiled : plan.SourceAt P q)
    (wellFormed : P.WellFormed q) (progress : Progress plan plan.sorts.interp active obs)
    (rootActive : active ⟨plan.root, []⟩) (sound : Supported plan plan.sorts.interp obs) :
    (⋃ fuel, rootReport plan obs fuel) = EpochTrace.runtime.allEmittedPairs P q :=
  Inference.emitted_union_eq_epoch_reference wellFormed
    (fun fuel => root_report_sound compiled sound fuel) (root_covers_stages compiled progress rootActive)

theorem completed_report_exact {q : Rel} (compiled : plan.SourceAt P q) (rows : Demand → Assignment → Prop)
    (sound : Supported plan plan.sorts.interp (fun _ => rows))
    (settled : Progress plan plan.sorts.interp active (fun _ => rows)) (rootActive : active ⟨plan.root, []⟩) :
    rootReport plan (fun _ => rows) 0 = P.pairs q := by
  have trace := Inference.emitted_union_eq_pairs (fun fuel => root_report_sound compiled sound fuel)
    (root_covers_stages compiled settled rootActive)
  simpa only [rootReport, Set.iUnion_const] using trace

end RwLog.Runtime.ScopedEngineCorrect
