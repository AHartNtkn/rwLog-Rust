import RwLogVerified.BooleanUnionSolver
import RwLogVerified.SearchEntry

/-!
# Checked search with legal Boolean refutation

A depth-zero attempt may prove the entire query empty. Other observations
leave the source available to the pinned search. Each event carries the
finite solver work associated with this attempt.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core rwlog_core.search RwLog RwLog.Optimized

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The scheduler charges an arena budget for the depth-zero finite attempt. -/
def booleanUnionPolicy (nil : Sym) (P : Program) (q : Rel) (config : search.BooleanConfig) :
    SearchPolicy P q :=
  let pinned := pinnedPolicy nil P q
  { pinned with
    advance := fun state => do
      let (event, _) ← search.Search.advance_boolean_union state config
      ok event
    budget := fun depth =>
      (if depth = 0 then BooleanUnionSolver.compileBudget config.inputs.val q else 0) + pinned.budget depth }

private theorem unfolding_try_boolean_union_spec (session : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (symbols : finite_source.Symbols) (inputs capacity : Usize)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hsy : FiniteSource.SymbolsAt nm symbols) (hr : Room session.arena (BooleanUnionSolver.compileBudget inputs.val q)) :
    eval.Unfolding.try_boolean_union session query symbols inputs capacity ⦃ report next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      Extends session.arena next.arena ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + BooleanUnionSolver.compileBudget inputs.val q ∧
      BooleanUnionSolver.Observed P q inputs.val capacity.val report.1 report.2 ⦄ := by
  unfold eval.Unfolding.try_boolean_union
  step with BooleanUnionSolver.try_decide_spec session.arena query symbols inputs capacity P hsy hq hs.arena hr
    as ⟨report, next, hpost, hdecision⟩
  have he := Extends.of_eq hpost.nodes
  exact ⟨⟨hpost.inv, hs.definitions.extends he, hs.memo.extends he⟩, he, hpost.cost, hdecision⟩

/-- The public step preserves pinned soundness, coverage, and completion.
The additional solver work has the finite Boolean visit bound. -/
theorem search_advance_boolean_union_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (config : search.BooleanConfig)
    (hs : SearchAt nm names P q state) (hsy : FiniteSource.SymbolsAt nm config.symbols)
    (hr : Room state.unfolding.arena ((booleanUnionPolicy (nm none) P q config).budget state.depth.val)) :
    search.Search.advance_boolean_union state config ⦃ event work =>
      PolicyStep nm names (booleanUnionPolicy (nm none) P q config) state event ∧
      work.gate_rows.val ≤ config.gate_capacity.val ∧
      work.visits.val ≤ 2 ^ (config.inputs.val + 1) - 1 ⦄ := by
  let pinned := pinnedPolicy (nm none) P q
  let policy := booleanUnionPolicy (nm none) P q config
  change Room state.unfolding.arena (policy.budget state.depth.val) at hr
  change search.Search.advance_boolean_union state config ⦃ event work =>
    PolicyStep nm names policy state event ∧ _ ∧ _ ⦄
  unfold search.Search.advance_boolean_union
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hb : policy.budget state.depth.val = pinned.budget state.depth.val := by
      simp only [policy, booleanUnionPolicy, hz, ite_false, Nat.zero_add, pinned]
    have hstep : state.advance_pinned ⦃ PolicyStep nm names policy state ⦄ :=
      fallback_planned_spec pinned policy state state.unfolding 0 rfl rfl (by simp)
        (by simp [hb]) (search_advance_pinned_spec hnm hnames state hs (hb ▸ hr))
    step with hstep as ⟨event, hevent⟩
    exact ⟨hevent, by simp [boolean_union_solver.NO_WORK]⟩
  · let cost := BooleanUnionSolver.compileBudget config.inputs.val q
    have hz : state.depth.val = 0 := by scalar_tac
    have hb : policy.budget state.depth.val = cost + pinned.budget state.depth.val := by
      simp only [policy, booleanUnionPolicy, hz, ite_true, pinned, cost]
    have hsum : Room state.unfolding.arena (cost + pinned.budget state.depth.val) := hb ▸ hr
    step with unfolding_try_boolean_union_spec state.unfolding P q state.query config.symbols
      config.inputs config.gate_capacity hs.unfolding hs.query hsy (hsum.mono (Nat.le_add_right _ _))
      as ⟨result, work, session, hu, hd, _, he, ht, hdecision⟩
    change session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + cost at ht
    have hs' : SearchAt nm names P q {state with unfolding := session} :=
      ⟨hu, hs.query.extends he, hs.flagsUpper, by simpa only [hd] using hs.flagsLength⟩
    have hnext : Room session.arena (pinned.budget state.depth.val) := by
      simpa only [Nat.add_sub_cancel_left] using hsum.next ht (Nat.le_add_right _ _)
    have hf : search.Search.advance_pinned {state with unfolding := session} ⦃
        PolicyStep nm names policy state ⦄ :=
      fallback_planned_spec pinned policy state session cost rfl rfl ht hb.ge
        (search_advance_pinned_spec hnm hnames {state with unfolding := session} hs' hnext)
    cases result with
    | Unsupported | CapacityLimit | Witness _ =>
      step with hf as ⟨event, hevent⟩
      exact ⟨hevent, hdecision.1, hdecision.2.1⟩
    | Refuted =>
      have hEmpty : P.pairs q = ∅ := hdecision.2.2
      have hanswers : rustAnswerPairs nm session.arena P.sorts.interp eval.Answers.Nil = P.pairs q := by
        rw [hEmpty, AnswersAt.nil.pairs_eq]
        simp [Answer.pairs]
      have hcost : session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + policy.budget state.depth.val := by
        rw [hb]
        omega
      step with finish_planned_spec policy state session .Nil hs hu hd he hcost hanswers as ⟨event, hevent⟩
      exact ⟨hevent, hdecision.1, hdecision.2.1⟩

end RwLogVerified
