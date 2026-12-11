import RwLogVerified.NonlinearClosure
import RwLogVerified.SearchInit
import RwLogVerified.SearchPinned

/-!
# Exact nonlinear search observations

A positive report emits the entire checked finite relation. An inconclusive
observation keeps the original search depth, query, and unfolding cache.
-/

open Aeneas Aeneas.Std Result

namespace rwlog_core.search.NonlinearObservation

def unfolding : search.NonlinearObservation → eval.Unfolding
  | .Complete _ _ session => session
  | .Unsupported cursor | .CapacityLimit cursor | .InvalidSource cursor => cursor.unfolding

end rwlog_core.search.NonlinearObservation

namespace RwLogVerified.SearchNonlinear

open rwlog_core RwLog RwLog.Optimized
open SourceValidation (DenseProgramAt checkBudget)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def budget (P : Program) (q : Rel) (arena : store.Store) : Nat :=
  checkBudget P q + NonlinearClosure.closeBudget arena P q

theorem budget_unchanged (P : Program) (q : Rel) {before after : store.Store}
    (h : after.nodes.val = before.nodes.val) :
    NonlinearClosure.closeBudget after P q = NonlinearClosure.closeBudget before P q := by
  cases q <;> unfold NonlinearClosure.closeBudget
  all_goals try rfl
  split <;> simp [h]

/-- The retained cursor can take its normal next search step. -/
structure Retains (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (before after : search.Search) : Prop where
  state : SearchAt nm names P q after
  query : after.query = before.query
  depth : after.depth = before.depth
  flags : after.flags = before.flags

private theorem retains {P : Program} {q : Rel} (before : search.Search) (session : eval.Unfolding)
    (hs : SearchAt nm names P q before) (hu : UnfoldingAt nm names P session)
    (hd : session.definitions = before.unfolding.definitions)
    (he : Extends before.unfolding.arena session.arena) :
    Retains nm names P q before {before with unfolding := session} :=
  ⟨⟨hu, hs.query.extends he, hs.flagsUpper, by simpa only [hd] using hs.flagsLength⟩, rfl, rfl, rfl⟩

/-- A decline can resume the pinned source computation at its original depth. -/
theorem Retains.advance_pinned_spec {P : Program} {q : Rel} {before after : search.Search}
    (h : Retains nm names P q before after) (hnm : Function.Injective nm)
    (hnames : Function.Injective names) (hroom : Room after.unfolding.arena
      ((pinnedPolicy (nm none) P q).budget before.depth.val)) :
    after.advance_pinned ⦃ PolicyStep nm names (pinnedPolicy (nm none) P q) after ⦄ := by
  apply search_advance_pinned_spec hnm hnames after h.state
  simpa only [h.depth] using hroom

structure ObservationAt (nm : Option Nat → Sym) (names : Nat → Name) (P : Program) (q : Rel)
    (before : search.Search) (result : search.NonlinearObservation) : Prop where
  unfolding : UnfoldingAt nm names P result.unfolding
  definitions : result.unfolding.definitions = before.unfolding.definitions
  memo : result.unfolding.memo = before.unfolding.memo
  arenaExtends : Extends before.unfolding.arena result.unfolding.arena
  ticks : result.unfolding.arena.ticks.val ≤ before.unfolding.arena.ticks.val +
    budget P q before.unfolding.arena
  report : match result with
    | .Complete depth answers session =>
      Validation.structural P q = true ∧ depth = before.depth ∧
        rustAnswerPairs nm session.arena P.sorts.interp answers = P.pairs q
    | .Unsupported cursor | .CapacityLimit cursor =>
      Validation.structural P q = true ∧ Retains nm names P q before cursor
    | .InvalidSource cursor =>
      Validation.structural P q = false ∧ Retains nm names P q before cursor

theorem unfolding_try_nonlinear_plan_spec (hnm : Function.Injective nm)
    (session : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr) (capacity : Usize)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hroom : Room session.arena (NonlinearClosure.closeBudget session.arena P q)) :
    eval.Unfolding.try_nonlinear_plan session query capacity ⦃ result next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧
      next.memo = session.memo ∧ Extends session.arena next.arena ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + NonlinearClosure.closeBudget session.arena P q ∧
      match result with
      | .Complete answers => rustAnswerPairs nm next.arena P.sorts.interp answers = P.pairs q
      | .Unsupported | .CapacityLimit => next.arena.nodes.val = session.arena.nodes.val ⦄ := by
  rw [eval.Unfolding.try_nonlinear_plan]
  step with NonlinearClosure.try_close_retains_spec hnm session.arena session.definitions.deref P q query capacity
    hs.arena hs.definitions hq hroom as ⟨result, arena, hi, he, ht, ha⟩
  exact ⟨⟨hi, hs.definitions.extends he, hs.memo.extends he⟩, he, ht, ha⟩

/-- The extracted observer validates its immutable source, renders an exact
complete relation, or leaves the same cursor available for a normal step. -/
theorem observe_nonlinear_spec (hnm : Function.Injective nm) {P : Program} {q : Rel}
    (before : search.Search) (capacity : Usize) (hs : SearchAt nm names P q before)
    (hd : DenseProgramAt nm names before.unfolding.arena before.unfolding.definitions.deref P)
    (hroom : Room before.unfolding.arena (budget P q before.unfolding.arena)) :
    before.observe_nonlinear capacity ⦃ ObservationAt nm names P q before ⦄ := by
  unfold search.Search.observe_nonlinear
  unfold budget at hroom
  step with unfolding_validate_source_spec hnm before.unfolding P q before.query hs.unfolding hd hs.query
    (hroom.mono (Nat.le_add_right _ _)) as ⟨valid, checked, hv, hvalid⟩
  have he := Extends.of_eq hv.nodes
  cases valid with
  | false =>
    rw [ite_eq_right (by decide : (false : Bool) ≠ true), WP.spec_ok]
    have hbad : Validation.structural P q = false := by
      apply Bool.eq_false_iff.mpr
      intro hout
      exact Bool.false_ne_true (hvalid.mpr hout)
    have ht : checked.arena.ticks.val ≤ before.unfolding.arena.ticks.val +
        budget P q before.unfolding.arena :=
      hv.ticks.trans (by unfold budget; omega)
    exact ⟨hv.unfolding, hv.definitions, hv.memo, he, ht,
      hbad, retains before checked hs hv.unfolding hv.definitions he⟩
  | true =>
    rw [ite_eq_left (rfl : (true : Bool) = true)]
    have hgood := hvalid.mp rfl
    have hcost := budget_unchanged P q hv.nodes
    have hr : Room checked.arena (NonlinearClosure.closeBudget checked.arena P q) := by
      rw [hcost]
      simpa only [Nat.add_sub_cancel_left] using hroom.next hv.ticks (Nat.le_add_right _ _)
    step with unfolding_try_nonlinear_plan_spec hnm checked P q before.query capacity
      hv.unfolding hv.query hr as ⟨decision, session, hu, hd', hm', he', ht', ha⟩
    have hdefs := hd'.trans hv.definitions
    have hmemo := hm'.trans hv.memo
    have hExtend := he.trans he'
    have hTicks : session.arena.ticks.val ≤ before.unfolding.arena.ticks.val +
        budget P q before.unfolding.arena := by
      unfold budget
      rw [hcost] at ht'
      have hValTicks := hv.ticks
      omega
    have hrCursor := retains before session hs hu hdefs hExtend
    cases decision with
    | Complete answers =>
      rw [WP.spec_ok]
      exact ⟨hu, hdefs, hmemo, hExtend, hTicks,
        hgood, rfl, ha⟩
    | Unsupported =>
      rw [WP.spec_ok]
      exact ⟨hu, hdefs, hmemo, hExtend, hTicks,
        hgood, hrCursor⟩
    | CapacityLimit =>
      rw [WP.spec_ok]
      exact ⟨hu, hdefs, hmemo, hExtend, hTicks,
        hgood, hrCursor⟩

end RwLogVerified.SearchNonlinear
