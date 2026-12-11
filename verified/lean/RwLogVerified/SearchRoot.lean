import RwLogVerified.RootBoundary
import RwLogVerified.SearchWord

/-!
# Native boundary filtering before planned search

The first search step can use a bounded refutation of the shared join
endpoint. The fallback calls the existing checked word-planned step.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core rwlog_core.search RwLog RwLog.Optimized

variable {nm : Option Nat → Sym} {names : Nat → Name}

def rootPolicy (nil : Sym) (P : Program) (q : Rel) (initial : store.Store)
    (fuel : Usize) (symbols : word_plan.WordSymbols) (pairCapacity : Usize) : SearchPolicy P q :=
  let word := wordPolicy nil P q initial symbols pairCapacity
  { word with
    advance := fun state => state.advance_root fuel symbols pairCapacity
    budget := fun depth => (if depth = 0 then fuel.val else 0) + word.budget depth }

theorem unfolding_try_root_boundary_spec (hnm : Function.Injective nm) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr) (fuel : Usize)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hroom : Room session.arena fuel.val) :
    eval.Unfolding.try_root_boundary session query fuel ⦃ result next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
        WordPlan.Reads session.arena next.arena fuel.val ∧ (result = true → P.pairs q = ∅) ⦄ := by
  unfold eval.Unfolding.try_root_boundary
  step with RootBoundary.refutes_spec hnm (P := P) session.arena query fuel hs.arena hq hroom
    as ⟨result, arena, hread, hexact⟩
  exact ⟨⟨hread.inv, hs.definitions.extends hread.extends, hs.memo.extends hread.extends⟩,
    hread, hexact⟩

private theorem wordBudget_of_nodes {before after : store.Store}
    (h : after.nodes.val = before.nodes.val) (nil : Sym) (P : Program) (q : Rel)
    (symbols : word_plan.WordSymbols) (pairCapacity : Usize) (depth : Nat) :
    (wordPolicy nil P q after symbols pairCapacity).budget depth =
      (wordPolicy nil P q before symbols pairCapacity).budget depth := by
  cases q <;> simp [wordPolicy, plannedPolicy, FinitePlan.closeBudget, h]

theorem search_advance_root_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (fuel : Usize)
    (symbols : word_plan.WordSymbols) (pairCapacity : Usize)
    (hs : SearchAt nm names P q state) (hsym : WordPlan.SymbolsAt nm symbols)
    (hroom : Room state.unfolding.arena
      ((rootPolicy (nm none) P q state.unfolding.arena fuel symbols pairCapacity).budget state.depth.val)) :
    search.Search.advance_root state fuel symbols pairCapacity ⦃
      PolicyStep nm names (rootPolicy (nm none) P q state.unfolding.arena fuel symbols pairCapacity) state ⦄ := by
  let before := wordPolicy (nm none) P q state.unfolding.arena symbols pairCapacity
  let policy := rootPolicy (nm none) P q state.unfolding.arena fuel symbols pairCapacity
  change Room state.unfolding.arena (policy.budget state.depth.val) at hroom
  change search.Search.advance_root state fuel symbols pairCapacity ⦃ PolicyStep nm names policy state ⦄
  unfold search.Search.advance_root
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hb : policy.budget state.depth.val = before.budget state.depth.val := by
      simp only [policy, rootPolicy, hz, ite_false, Nat.zero_add, before]
    have hr : Room state.unfolding.arena (before.budget state.depth.val) := hb ▸ hroom
    exact fallback_planned_spec before policy state state.unfolding 0 rfl rfl (by simp)
      (by simp [hb]) (search_advance_word_spec hnm hnames state symbols pairCapacity hs hsym hr)
  · have hz : state.depth.val = 0 := by scalar_tac
    have hb : policy.budget state.depth.val = fuel.val + before.budget state.depth.val := by
      simp only [policy, rootPolicy, hz, ite_true, before]
    have hr : Room state.unfolding.arena (fuel.val + before.budget state.depth.val) := hb ▸ hroom
    step with unfolding_try_root_boundary_spec hnm state.unfolding state.query fuel
      hs.unfolding hs.query (hr.mono (Nat.le_add_right _ _))
      as ⟨rejected, session, hsession, hdefs, _, hread, hexact⟩
    cases rejected with
    | true =>
      have hpairs : rustAnswerPairs nm session.arena P.sorts.interp eval.Answers.Nil = P.pairs q := by
        rw [hexact rfl, AnswersAt.nil.pairs_eq]
        simp [Answer.pairs]
      refine finish_planned_spec policy state session .Nil hs hsession hdefs hread.extends ?_ hpairs
      rw [hb]
      exact hread.ticks.trans (by omega)
    | false =>
      have hs' : SearchAt nm names P q {state with unfolding := session} :=
        ⟨hsession, hs.query.extends hread.extends, hs.flagsUpper, by simpa only [hdefs] using hs.flagsLength⟩
      let after := wordPolicy (nm none) P q session.arena symbols pairCapacity
      have hsameBudget : after.budget state.depth.val = before.budget state.depth.val :=
        wordBudget_of_nodes hread.nodes _ _ _ _ _ _
      have hrAfter : Room session.arena (after.budget state.depth.val) := by
        rw [hsameBudget]
        exact hread.room hr
      exact fallback_planned_spec after policy state session fuel.val rfl rfl hread.ticks
        (by rw [hb, hsameBudget])
        (search_advance_word_spec hnm hnames {state with unfolding := session} symbols
          pairCapacity hs' hsym hrAfter)

end RwLogVerified
