import RwLog.Runtime.GroundSummary
import RwLog.Runtime.ScopedEngineCorrect

/-! Checked readout contracts for the Rust demand registry and its activation
branches. Every row handle remains attached to the original table key. -/

namespace RwLog.Runtime.SpecializedRoutes

open Optimized DemandSemantics ScopedEngineCorrect GroundSummary DecodedPlan

/-- An immutable table descriptor maps to one stable table ID. This law
covers both positive lookup and absence in the Rust demand registry. -/
structure Registry where
  descriptor : Nat → Option Demand
  lookup : Demand → Option Nat
  exact_lookup : ∀ demand id, lookup demand = some id ↔ descriptor id = some demand

theorem Registry.unique_id (registry : Registry) {left right : Nat} {demand : Demand}
    (first : registry.descriptor left = some demand) (second : registry.descriptor right = some demand) :
    left = right :=
  Option.some.inj (((registry.exact_lookup demand left).mpr first).symm.trans
    ((registry.exact_lookup demand right).mpr second))

/-- The observed rows come only from the ID registered for precisely this
instruction and key, rather than every table sharing its instruction. -/
def Registry.observed (registry : Registry) (rowsAt : Nat → Assignment → Prop) (demand : Demand)
    (σ : Assignment) : Prop :=
  ∃ id, registry.descriptor id = some demand ∧ rowsAt id σ

theorem Registry.observed_exact (registry : Registry) (rowsAt : Nat → Assignment → Prop)
    {demand : Demand} {id : Nat} (read : registry.lookup demand = some id) {σ : Assignment} :
    registry.observed rowsAt demand σ ↔ rowsAt id σ := by
  have chosen := (registry.exact_lookup demand id).mp read
  constructor
  · rintro ⟨actual, descriptor, row⟩
    have equal := registry.unique_id descriptor chosen
    exact equal ▸ row
  · exact fun row => ⟨id, chosen, row⟩

variable {plan : DecodedPlan} {M : Interp}

theorem empty_of_mandatory_none {demand : Demand}
    (mandatory : Certified plan demand.pc none) : EmptyDemand plan M demand := by
  rintro depth σ ⟨_, derived⟩
  exact certified_sound plan mandatory derived

theorem empty_of_mandatory_clash {demand : Demand} {facts : Bindings}
    (mandatory : Certified plan demand.pc (some facts)) (clash : Clash demand.key facts) :
    EmptyDemand plan M demand := by
  rintro depth σ ⟨key, derived⟩
  exact clash_impossible clash key (certified_sound plan mandatory derived)

private theorem both_children {pc left right depth : Nat} {σ : Assignment}
    (read : plan.nodes[pc]? = some (.both left right)) (derived : plan.DerivesWithin M depth pc σ) :
    plan.DerivesWithin M depth left σ ∧ plan.DerivesWithin M depth right σ := by
  cases derived with
  | both actual first second =>
    cases Option.some.inj (read.symm.trans actual)
    exact ⟨first, second⟩
  | _ => simp_all

/-- Failure to narrow either child against a proved opposite summary
excludes the whole conjunction at the incoming key. -/
theorem empty_of_both_route_clash {demand : Demand} {left right : Nat} {facts kept : Bindings}
    (read : plan.nodes[demand.pc]? = some (.both left right)) (discard : kept ⊆ facts)
    (mandatory : Certified plan right (some facts)) (clash : Clash demand.key kept) :
    EmptyDemand plan M demand := by
  rintro depth σ ⟨key, derived⟩
  have rightFact := (both_children read derived).2
  exact clash_impossible clash key (holds_subset discard (certified_sound plan mandatory rightFact))

/-- Two checked registrations refine the same conjunction. The
opposite-side summaries justify every binding added by narrowing. -/
theorem both_routes_exact {demand : Demand} {left right depth : Nat}
    {factsL factsR keptL keptR keyL keyR : Bindings}
    (read : plan.nodes[demand.pc]? = some (.both left right))
    (leftSummary : Certified plan left (some factsL)) (rightSummary : Certified plan right (some factsR))
    (keepL : keptL ⊆ factsL) (keepR : keptR ⊆ factsR)
    (routeL : Narrowed demand.key keptR keyL) (routeR : Narrowed demand.key keptL keyR) (σ : Assignment) :
    Allowed plan M demand depth σ ↔ Allowed plan M ⟨left, keyL⟩ depth σ ∧ Allowed plan M ⟨right, keyR⟩ depth σ := by
  have routes := both_restricted
    (first := plan.DerivesWithin M depth left) (second := plan.DerivesWithin M depth right) routeL routeR
    (fun _ premise => holds_subset keepL (certified_sound plan leftSummary premise))
    (fun _ premise => holds_subset keepR (certified_sound plan rightSummary premise)) σ
  constructor
  · rintro ⟨key, derived⟩
    obtain ⟨l, r⟩ := both_children read derived
    exact routes.mp ⟨key, l, r⟩
  · intro accepted
    obtain ⟨key, l, r⟩ := routes.mpr accepted
    exact ⟨key, .both read l r⟩

end RwLog.Runtime.SpecializedRoutes
