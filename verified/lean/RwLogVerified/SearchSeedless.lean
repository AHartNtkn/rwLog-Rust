import RwLogVerified.DemandSccSource
import RwLogVerified.Search

/-!
# Early empty observations from reachable demand groups

The observer reads only the immutable definition table. Refusals return
the original cursor, ready for the usual search policy.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified.SearchSeedless

open rwlog_core RwLog
open DemandSccSource (DecisionAt TraversalAt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

private theorem charged_bound {defs : List eval.Expr} {query : eval.Expr} {capacity fuel : Nat}
    {out : demand_scc.Observation} (h : DecisionAt defs query capacity fuel out) :
    out.inspected.val ≤ fuel := by
  cases query with
  | Zero | Span _ | Or _ _ | Seq _ _ | And _ _ | Conv _ =>
    have eq : out = ⟨.Refused .Unsupported, 0#usize⟩ := h
    rw [eq]
    exact Nat.zero_le _
  | Call start =>
    by_cases hcap : defs.length > capacity
    · have eq : out = ⟨.CapacityLimit, 0#usize⟩ := by
        simpa only [DecisionAt, hcap, ite_true] using h
      rw [eq]
      exact Nat.zero_le _
    by_cases hkey : start.val ≥ defs.length
    · have eq : out = ⟨.Refused .InvalidName, 0#usize⟩ := by
        simpa only [DecisionAt, hcap, hkey, ite_false, ite_true] using h
      rw [eq]
      exact Nat.zero_le _
    have traversal : TraversalAt defs start fuel out := by
      simpa only [DecisionAt, hcap, hkey, ite_false] using h
    exact traversal.1

def ObservationAt (P : Program) (q : Rel) (before : search.Search) (capacity fuel : Nat)
    (result : search.SeedlessObservation) (charged : Usize) : Prop :=
  ∃ raw : demand_scc.Observation,
    DecisionAt before.unfolding.definitions.val before.query capacity fuel raw ∧
    charged = raw.inspected ∧ charged.val ≤ fuel ∧
    match result with
    | .Complete depth keys session =>
      raw.outcome = .Empty keys ∧ depth = before.depth ∧ session = before.unfolding ∧ P.pairs q = ∅
    | .Refused reason cursor => raw.outcome = .Refused reason ∧ cursor = before
    | .CapacityLimit cursor => raw.outcome = .CapacityLimit ∧ cursor = before

private theorem unfolding_check_demand_scc_spec {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr) (capacity fuel : Usize)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q) :
    eval.Unfolding.check_demand_scc session query capacity fuel ⦃ out =>
      DecisionAt session.definitions.val query capacity.val fuel.val out ∧
      match out.outcome with
      | .Empty _ => P.pairs q = ∅
      | .Refused _ | .CapacityLimit => True ⦄ := by
  unfold eval.Unfolding.check_demand_scc
  dsimp only
  refine WP.spec_mono
    (DemandSccSource.try_close_source_spec session.definitions.deref query capacity fuel P q
      hs.definitions hq) ?_
  rintro out ⟨hbranch, hempty⟩
  refine ⟨?_, hempty⟩
  have hval : session.definitions.deref.val = session.definitions.val := by simp [alloc.vec.Vec.deref]
  rw [hval] at hbranch
  exact hbranch

/-- A complete native report is exact. Either refusal leaves the physical
search cursor unchanged and exposes the charged scan work. -/
theorem observe_seedless_spec {P : Program} {q : Rel} (before : search.Search)
    (capacity fuel : Usize) (hs : SearchAt nm names P q before) :
    before.observe_seedless capacity fuel ⦃ result charged =>
      ObservationAt P q before capacity.val fuel.val result charged ⦄ := by
  unfold search.Search.observe_seedless
  step with unfolding_check_demand_scc_spec before.unfolding before.query capacity fuel
    hs.unfolding hs.query as ⟨raw, hout, hempty⟩
  have hbound := charged_bound hout
  cases ho : raw.outcome with
  | Empty keys =>
    rw [WP.spec_ok]
    rw [ho] at hempty
    exact ⟨raw, hout, rfl, hbound, ho, rfl, rfl, hempty⟩
  | Refused reason =>
    rw [WP.spec_ok]
    exact ⟨raw, hout, rfl, hbound, ho, rfl⟩
  | CapacityLimit =>
    rw [WP.spec_ok]
    exact ⟨raw, hout, rfl, hbound, ho, rfl⟩

end RwLogVerified.SearchSeedless
