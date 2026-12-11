import RwLogVerified.SearchPlanned
import RwLogVerified.WordPreimagePlan

/-!
# Search with checked deterministic preimage refutation

The initial Rust step can complete an empty canonical preimage. Whenever
the check declines or finds a witness, the step still runs the pinned
reference with its full allowance.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core rwlog_core.search RwLog

variable {nm : Option Nat → Sym} {names : Nat → Name}

def preimagePolicy (nil : Sym) (P : Program) (q : Rel)
    (config : word_preimage_plan.Config) : SearchPolicy P q :=
  let pinned := pinnedPolicy nil P q
  { pinned with
    advance := fun state => search.Search.advance_preimage state config
    budget := fun depth => (if depth = 0 then WordPreimagePlan.planBudget config else 0) +
      pinned.budget depth }

theorem unfolding_try_preimage_plan_spec (hnames : Function.Injective names)
    (session : eval.Unfolding) (P : Program) (q : Rel) (query : eval.Expr)
    (config : word_preimage_plan.Config)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hsym : WordPlan.SymbolsAt nm config.symbols)
    (hroom : Room session.arena (WordPreimagePlan.planBudget config)) :
    eval.Unfolding.try_preimage_plan session query config ⦃ result next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧
      next.memo = session.memo ∧
      WordPlan.Reads session.arena next.arena (WordPreimagePlan.planBudget config) ∧
      WordPreimagePlan.Decides P q result ⦄ := by
  unfold eval.Unfolding.try_preimage_plan
  step with WordPreimagePlan.try_empty_spec session.arena session.definitions.deref P query q config
    hs.arena hs.definitions hnames hq hsym hroom as ⟨result, arena, hread, hexact⟩
  exact ⟨⟨hread.inv, hs.definitions.extends hread.extends, hs.memo.extends hread.extends⟩,
    hread, hexact⟩

theorem advance_preimage_eq_pinned {state : search.Search}
    (config : word_preimage_plan.Config) (hdepth : state.depth.val ≠ 0) :
    search.Search.advance_preimage state config = search.Search.advance_pinned state := by
  unfold search.Search.advance_preimage
  split
  · rfl
  · exfalso
    apply hdepth
    scalar_tac

theorem advance_preimage_decline_eq_pinned {state : search.Search} {next : eval.Unfolding}
    {result : word_preimage_plan.Decision} (config : word_preimage_plan.Config)
    (hdepth : state.depth.val = 0)
    (htry : eval.Unfolding.try_preimage_plan state.unfolding state.query config = ok (result, next))
    (hdecline : result ≠ .DecidedEmpty true) :
    search.Search.advance_preimage state config =
      search.Search.advance_pinned {state with unfolding := next} := by
  unfold search.Search.advance_preimage
  split
  · exfalso
    scalar_tac
  · rw [htry]
    cases result with
    | Unsupported | RowLimit | Capacity | WorkLimit =>
      simp only [bind_ok, uncurry_apply_pair]
    | DecidedEmpty empty =>
      cases empty
      · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ite_false]
      · exact (hdecline rfl).elim

/-- A checked empty result is exact. Otherwise the initial scan leaves
enough allowance for the same pinned round on the same program and query. -/
theorem search_advance_preimage_spec (hnm : Function.Injective nm)
    (hnames : Function.Injective names) {P : Program} {q : Rel} (state : search.Search)
    (config : word_preimage_plan.Config) (hs : SearchAt nm names P q state)
    (hsym : WordPlan.SymbolsAt nm config.symbols)
    (hroom : Room state.unfolding.arena
      ((preimagePolicy (nm none) P q config).budget state.depth.val)) :
    search.Search.advance_preimage state config ⦃
      PolicyStep nm names (preimagePolicy (nm none) P q config) state ⦄ := by
  let pinned := pinnedPolicy (nm none) P q
  let policy := preimagePolicy (nm none) P q config
  let cost := WordPreimagePlan.planBudget config
  change Room state.unfolding.arena (policy.budget state.depth.val) at hroom
  change search.Search.advance_preimage state config ⦃ PolicyStep nm names policy state ⦄
  unfold search.Search.advance_preimage
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hbudget : policy.budget state.depth.val = pinned.budget state.depth.val := by
      simp only [policy, preimagePolicy, hz, ite_false, Nat.zero_add, pinned]
    have hr : Room state.unfolding.arena (pinned.budget state.depth.val) := hbudget ▸ hroom
    exact fallback_planned_spec pinned policy state state.unfolding 0 rfl rfl (by simp)
      (by simp [hbudget]) (search_advance_pinned_spec hnm hnames state hs hr)
  · have hz : state.depth.val = 0 := by scalar_tac
    have hbudget : policy.budget state.depth.val = cost + pinned.budget state.depth.val := by
      simp only [policy, preimagePolicy, hz, ite_true, cost, pinned]
    have hr : Room state.unfolding.arena (cost + pinned.budget state.depth.val) := hbudget ▸ hroom
    step with unfolding_try_preimage_plan_spec hnames state.unfolding P q state.query config
      hs.unfolding hs.query hsym (hr.mono (Nat.le_add_right _ _))
      as ⟨result, session, hsession, hdefs, _, hread, hdecision⟩
    have hs' : SearchAt nm names P q {state with unfolding := session} :=
      ⟨hsession, hs.query.extends hread.extends, hs.flagsUpper, by simpa only [hdefs] using hs.flagsLength⟩
    have hrAfter : Room session.arena (pinned.budget state.depth.val) := hread.room hr
    have hf := fallback_planned_spec pinned policy state session cost rfl rfl hread.ticks
      hbudget.ge (search_advance_pinned_spec hnm hnames {state with unfolding := session} hs' hrAfter)
    cases result with
    | Unsupported | RowLimit | Capacity | WorkLimit => exact hf
    | DecidedEmpty empty =>
      cases empty
      · exact hf
      · have hEmpty : P.pairs q = ∅ := hdecision.mp rfl
        have hanswers : rustAnswerPairs nm session.arena P.sorts.interp eval.Answers.Nil = P.pairs q := by
          rw [hEmpty, AnswersAt.nil.pairs_eq]
          simp [Answer.pairs]
        refine finish_planned_spec policy state session .Nil hs hsession hdefs hread.extends ?_ hanswers
        have ht := hread.ticks
        rw [hbudget]
        omega

theorem run_preimage_search_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (config : word_preimage_plan.Config)
    (fuel : Nat) (hs : SearchAt nm names P q state) (hsym : WordPlan.SymbolsAt nm config.symbols)
    (hdepth : state.depth.val + fuel ≤ Usize.max + 1)
    (hroom : Room state.unfolding.arena
      ((preimagePolicy (nm none) P q config).prefixBudget state.depth.val fuel)) :
    runPolicy (preimagePolicy (nm none) P q config) state fuel ⦃
      PolicyPrefixCorrect nm (pinnedPolicy (nm none) P q) state.depth.val fuel ⦄ := by
  let policy := preimagePolicy (nm none) P q config
  refine WP.spec_mono (runPolicy_spec policy
    (fun next hnext hr => search_advance_preimage_spec hnm hnames next config hnext hsym hr)
    state fuel hs hdepth hroom) ?_
  intro events h
  exact ⟨h.sound, h.final_exact, h.covers, h.completes⟩

end RwLogVerified
