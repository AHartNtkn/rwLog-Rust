import RwLogVerified.SearchPlanned

/-!
# Search with a finite triangle attempt

The initial step can render the exact projected relation of a recognized
ground triangle. A declined attempt resumes the existing planned search
with the same source, definitions, and memo.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core rwlog_core.search RwLog RwLog.Optimized

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The triangle policy uses the planned reference observations and adds
arena work only for the initial triangle attempt. -/
def trianglePolicy (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (pairCapacity : Usize) : SearchPolicy P q :=
  let base := plannedPolicy nil P q arena pairCapacity
  { base with
    advance := fun state => search.Search.advance_triangle state pairCapacity
    budget := fun depth => (if depth = 0 then FinitePlan.triangleBudget arena q else 0) +
      base.budget depth }

theorem unfolding_try_triangle_plan_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (q : Rel) (expr : eval.Expr) (pairCapacity : Usize)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena expr q)
    (hroom : Room session.arena (FinitePlan.triangleBudget session.arena q)) :
    eval.Unfolding.try_triangle_plan session expr pairCapacity ⦃ result next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      Extends session.arena next.arena ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + FinitePlan.triangleBudget session.arena q ∧
      match result with
      | .Complete answers => rustAnswerPairs nm next.arena P.sorts.interp answers = P.pairs q
      | .Unsupported | .CapacityLimit => next.arena.nodes.val = session.arena.nodes.val ⦄ := by
  rw [eval.Unfolding.try_triangle_plan]
  step with FinitePlan.try_triangle_spec hnm session.arena P q expr pairCapacity hs.arena hq hroom
    as ⟨result, arena, hi, he, ht, ha⟩
  exact ⟨⟨hi, hs.definitions.extends he, hs.memo.extends he⟩, he, ht, ha⟩

private theorem plannedPolicy_of_nodes_eq (nil : Sym) (P : Program) (q : Rel)
    (pairCapacity : Usize) {old next : store.Store} (hn : next.nodes.val = old.nodes.val) :
    plannedPolicy nil P q next pairCapacity = plannedPolicy nil P q old pairCapacity := by
  have hcost : FinitePlan.closeBudget next P q = FinitePlan.closeBudget old P q := by
    cases q <;> simp only [FinitePlan.closeBudget]
    split <;> simp [hn]
  simp only [plannedPolicy, hcost]

/-- At positive source depths the Rust cursor calls the planned step. -/
theorem advance_triangle_eq_planned {state : search.Search} (pairCapacity : Usize)
    (hdepth : state.depth.val ≠ 0) :
    search.Search.advance_triangle state pairCapacity = search.Search.advance_planned state pairCapacity := by
  rw [search.Search.advance_triangle]
  split
  · rfl
  · exfalso
    apply hdepth
    scalar_tac

/-- A refusal at the initial depth invokes the exact planned continuation
on the returned snapshot, preserving the original query and its depth. -/
theorem advance_triangle_decline_eq_planned {state : search.Search} {next : eval.Unfolding}
    {result : finite_plan.PlanResult} (pairCapacity : Usize)
    (hdepth : state.depth.val = 0)
    (htry : eval.Unfolding.try_triangle_plan state.unfolding state.query pairCapacity = ok (result, next))
    (hdecline : result = .Unsupported ∨ result = .CapacityLimit) :
    search.Search.advance_triangle state pairCapacity =
      search.Search.advance_planned {state with unfolding := next} pairCapacity := by
  rw [search.Search.advance_triangle]
  split
  · rename_i h
    exfalso
    scalar_tac
  · rw [htry]
    rcases hdecline with rfl | rfl <;> simp only [bind_ok, uncurry_apply_pair]

/-- Every native triangle step emits sound pairs, reports the whole source
relation on completion, and covers the planned reference at that depth. -/
theorem search_advance_triangle_spec (hnm : Function.Injective nm)
    (hnames : Function.Injective names) {P : Program} {q : Rel} (state : search.Search)
    (pairCapacity : Usize) (hs : SearchAt nm names P q state)
    (hroom : Room state.unfolding.arena
      ((trianglePolicy (nm none) P q state.unfolding.arena pairCapacity).budget state.depth.val)) :
    search.Search.advance_triangle state pairCapacity ⦃
      PolicyStep nm names (trianglePolicy (nm none) P q state.unfolding.arena pairCapacity) state ⦄ := by
  let base := plannedPolicy (nm none) P q state.unfolding.arena pairCapacity
  let policy := trianglePolicy (nm none) P q state.unfolding.arena pairCapacity
  change Room state.unfolding.arena (policy.budget state.depth.val) at hroom
  change search.Search.advance_triangle state pairCapacity ⦃ PolicyStep nm names policy state ⦄
  rw [search.Search.advance_triangle]
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hbudget : policy.budget state.depth.val = base.budget state.depth.val := by
      simp only [policy, trianglePolicy, hz, ite_false, Nat.zero_add, base]
    have hr : Room state.unfolding.arena (base.budget state.depth.val) := hbudget ▸ hroom
    exact fallback_planned_spec base policy state state.unfolding 0 rfl rfl (by simp)
      (by simp [hbudget]) (search_advance_planned_spec hnm hnames state pairCapacity hs hr)
  · have hz : state.depth.val = 0 := by scalar_tac
    let cost := FinitePlan.triangleBudget state.unfolding.arena q
    have hbudget : policy.budget state.depth.val = cost + base.budget state.depth.val := by
      simp only [policy, trianglePolicy, hz, ite_true, cost, base]
    have hroomSum : Room state.unfolding.arena (cost + base.budget state.depth.val) := hbudget ▸ hroom
    step with unfolding_try_triangle_plan_spec hnm state.unfolding P q state.query pairCapacity
      hs.unfolding hs.query (hroomSum.mono (Nat.le_add_right _ _))
      as ⟨result, session, hsession, hdefs, _, he, ht, ha⟩
    change session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + cost at ht
    let next := {state with unfolding := session}
    have hs' : SearchAt nm names P q next :=
      ⟨hsession, hs.query.extends he, hs.flagsUpper, by simpa only [next, hdefs] using hs.flagsLength⟩
    have hr : Room session.arena (base.budget state.depth.val) := by
      simpa only [Nat.add_sub_cancel_left] using hroomSum.next ht (Nat.le_add_right _ _)
    have hf (hn : session.arena.nodes.val = state.unfolding.arena.nodes.val) :
        base.advance next ⦃ PolicyStep nm names policy state ⦄ := by
      have hb := plannedPolicy_of_nodes_eq (nm none) P q pairCapacity hn
      have hr' : Room session.arena
          ((plannedPolicy (nm none) P q next.unfolding.arena pairCapacity).budget next.depth.val) := by
        rw [show next.unfolding.arena = session.arena from rfl, hb]
        exact hr
      have hbase := search_advance_planned_spec hnm hnames next pairCapacity hs' hr'
      rw [show next.unfolding.arena = session.arena from rfl, hb] at hbase
      exact fallback_planned_spec base policy state session cost rfl rfl ht hbudget.ge hbase
    cases result with
    | Complete answers =>
      refine finish_planned_spec policy state session answers hs hsession hdefs he ?_ ha
      rw [hbudget]
      exact ht.trans (Nat.add_le_add_left (Nat.le_add_right cost _) _)
    | Unsupported | CapacityLimit => exact hf ha

end RwLogVerified
