import RwLogVerified.DemandAlias
import RwLogVerified.SearchOptimized

/-! Checked alias completion on the initial optimized search action. -/

open Aeneas Aeneas.Std Result
open rwlog_core rwlog_core.search RwLog

namespace RwLogVerified

variable {nm : Option Nat → Sym} {names : Nat → Name}

theorem DemandAlias.ObservationAt.empty {P : Program} {size capacity fuel : Nat}
    {q : Rel} {out : demand_alias.Observation} {closed : demand_alias.Closed}
    (h : DemandAlias.ObservationAt P names size capacity fuel q out)
    (hc : out.outcome = .Empty closed) : P.pairs q = ∅ := by
  cases q <;> simp only [DemandAlias.ObservationAt] at h
  all_goals try cases (hc.symm.trans h.1)
  obtain ⟨start, hname, h⟩ := h
  split at h
  · rw [hname]
    simp only [DemandAlias.CallResultAt, hc] at h
    exact h.2.2
  · cases (hc.symm.trans h.1)

theorem unfolding_check_demand_alias_spec (session : eval.Unfolding)
    (P : Program) (q : Rel) (query : eval.Expr) (capacity fuel : Usize)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q) :
    eval.Unfolding.check_demand_alias session query capacity fuel ⦃ empty =>
      empty = true → P.pairs q = ∅ ⦄ := by
  unfold eval.Unfolding.check_demand_alias
  step with DemandAlias.try_close_spec session.arena session.definitions.deref P hs.definitions
    query q hq capacity fuel as ⟨out, hobs⟩
  cases he : out.outcome with
  | Empty closed =>
    rw [WP.spec_ok]
    exact fun _ => hobs.empty he
  | Unsupported | InvalidName | CapacityLimit | WorkLimit => simp

/-- Alias inspection leaves the arena untouched. The underlying source-round
contract and its entire arena allowance are the optimized policy's. -/
def aliasPolicy (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config) : SearchPolicy P q :=
  { OptimizationPlan.policy nil P q arena sorts config with
    advance := fun state => state.advance_alias sorts config }

theorem aliasPolicy_budget (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config) :
    (aliasPolicy nil P q arena sorts config).budget =
      (OptimizationPlan.policy nil P q arena sorts config).budget := rfl

theorem advance_alias_positive_eq_optimized {state : search.Search}
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config)
    (hz : state.depth.val ≠ 0) :
    state.advance_alias sorts config = state.advance_optimized sorts config := by
  unfold search.Search.advance_alias
  split
  · rfl
  · scalar_tac

theorem advance_alias_decline_eq_optimized {state : search.Search}
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config)
    (hdecline : eval.Unfolding.check_demand_alias state.unfolding state.query
      config.pair_capacity config.root_fuel = ok false) :
    state.advance_alias sorts config = state.advance_optimized sorts config := by
  unfold search.Search.advance_alias
  split
  · rfl
  · simp only [hdecline, bind_ok, Bool.false_eq_true, ite_false]

theorem advance_alias_accept_eq_complete {state : search.Search}
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config)
    (hz : state.depth.val = 0)
    (haccept : eval.Unfolding.check_demand_alias state.unfolding state.query
      config.pair_capacity config.root_fuel = ok true) :
    state.advance_alias sorts config = ok (.Complete state.depth .Nil state.unfolding) := by
  unfold search.Search.advance_alias
  split
  · scalar_tac
  · simp only [haccept, bind_ok, ite_true, search.finish_round]

theorem search_advance_alias_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (hs : SearchAt nm names P q state)
    (hb : OptimizationPlan.BooleanAt nm P sorts config.boolean)
    (hw : OptimizationPlan.WordsAt nm config.word)
    (hr : Room state.unfolding.arena
      ((aliasPolicy (nm none) P q state.unfolding.arena sorts config).budget state.depth.val)) :
    state.advance_alias sorts config ⦃
      PolicyStep nm names (aliasPolicy (nm none) P q state.unfolding.arena sorts config) state ⦄ := by
  let chosen := aliasPolicy (nm none) P q state.unfolding.arena sorts config
  have fallback : state.advance_optimized sorts config ⦃ PolicyStep nm names chosen state ⦄ := by
    refine WP.spec_mono
      (OptimizationPlan.search_advance_optimized_spec hnm hnames state sorts config hs hb hw hr) ?_
    exact fun _ h => ⟨h.sound, h.covered, h.exact_report, h.completes, h.ticks, h.status⟩
  change state.advance_alias sorts config ⦃ PolicyStep nm names chosen state ⦄
  unfold search.Search.advance_alias
  split
  · exact fallback
  · step with unfolding_check_demand_alias_spec state.unfolding P q state.query
      config.pair_capacity config.root_fuel hs.unfolding hs.query as ⟨empty, hexact⟩
    cases empty with
    | false => exact fallback
    | true =>
      have hreport : rustAnswerPairs nm state.unfolding.arena P.sorts.interp eval.Answers.Nil =
          P.pairs q := by
        rw [hexact rfl, AnswersAt.nil.pairs_eq]
        simp [Answer.pairs]
      exact finish_planned_spec chosen state state.unfolding .Nil hs hs.unfolding rfl
        (Extends.refl _) (Nat.le_add_right _ _) hreport

end RwLogVerified
