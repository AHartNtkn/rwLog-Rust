import RwLogVerified.BooleanUnionSolver
import RwLogVerified.SearchBoolean
import RwLogVerified.SearchRoot
import RwLogVerified.SearchTriangle
import RwLogVerified.WordGrammarNative

/-!
# Composing native search plans

Checked empty-result plans retain the represented program and query.
An inconclusive result uses the triangle and finite closure planner, then
the required pinned search.
-/

open Aeneas Aeneas.Std Result
open rwlog_core rwlog_core.search RwLog RwLog.Optimized

namespace RwLogVerified.OptimizationPlan

variable {nm : Option Nat → Sym} {names : Nat → Name}

def wordBudget : Option optimization_plan.WordConfig → Nat
  | none => 0
  | some (.TwoState _) => 26
  | some (.Grammar _ states _) => 13 * states.val.length

def booleanBudget (q : Rel) : Option search.BooleanConfig → Nat
  | none => 0
  | some config => BooleanUnionSolver.compileBudget config.inputs.val q +
      FiniteSource.compileBudget config.inputs.val q

def emptyBudget (q : Rel) (config : optimization_plan.Config) : Nat :=
  config.root_fuel.val + (booleanBudget q config.boolean + wordBudget config.word)

def WordsAt (nm : Option Nat → Sym) : Option optimization_plan.WordConfig → Prop
  | none => True
  | some (.TwoState symbols) | some (.Grammar symbols _ _) => WordPlan.SymbolsAt nm symbols

def BooleanAt (nm : Option Nat → Sym) (P : Program) (sorts : Slice sort_decision.Declaration) :
    Option search.BooleanConfig → Prop
  | none => True
  | some config => FiniteSource.SymbolsAt nm config.symbols ∧ SortDecision.SortsAt nm sorts P.sorts

structure Kept (before after : store.Store) (budget : Nat) : Prop where
  inv : Inv after
  nodes : after.nodes.val = before.nodes.val
  ticks : after.ticks.val ≤ before.ticks.val + budget

theorem Kept.refl (arena : store.Store) (hi : Inv arena) (budget : Nat) :
    Kept arena arena budget := ⟨hi, rfl, Nat.le_add_right _ _⟩

theorem Kept.trans {a b c : store.Store} {m n : Nat} (h : Kept a b m) (g : Kept b c n) :
    Kept a c (m + n) := ⟨g.inv, g.nodes.trans h.nodes, by have := h.ticks; have := g.ticks; omega⟩

theorem Kept.mono {a b : store.Store} {m n : Nat} (h : Kept a b m) (hn : m ≤ n) :
    Kept a b n := ⟨h.inv, h.nodes, by have := h.ticks; omega⟩

theorem Kept.extends {a b : store.Store} {n : Nat} (h : Kept a b n) : Extends a b :=
  Extends.of_eq h.nodes

theorem Kept.room {a b : store.Store} {m n : Nat} (h : Kept a b m)
    (hr : Room a (m + n)) : Room b n := by
  simpa using hr.next h.ticks (Nat.le_add_right _ _)

theorem Kept.ofReads {a b : store.Store} {n : Nat} (h : WordPlan.Reads a b n) :
    Kept a b n := ⟨h.inv, h.nodes, h.ticks⟩

private theorem word_empty_spec (hnames : Function.Injective names) (arena : store.Store)
    (defs : Slice eval.Expr) (expr : eval.Expr) (P : Program) (q : Rel)
    (word : Option optimization_plan.WordConfig) (cap : Usize) (hi : Inv arena)
    (hp : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena expr q) (hw : WordsAt nm word)
    (hr : Room arena (wordBudget word)) :
    optimization_plan.word_empty arena defs expr word cap ⦃ empty next =>
      Kept arena next (wordBudget word) ∧ (empty = true → P.pairs q = ∅) ⦄ := by
  unfold optimization_plan.word_empty
  cases word with
  | none => exact (WP.spec_ok _).mpr ⟨Kept.refl arena hi _, Bool.noConfusion⟩
  | some word =>
    cases word with
    | TwoState symbols =>
      step with WordPlan.try_empty_spec arena defs P expr q symbols cap hnames hi hp hq hw hr
        as ⟨result, next, hread, hdecision⟩
      cases result with
      | DecidedEmpty empty => exact (WP.spec_ok _).mpr ⟨Kept.ofReads hread, hdecision.mp⟩
      | Unsupported | CapacityLimit =>
        exact (WP.spec_ok _).mpr ⟨Kept.ofReads hread, Bool.noConfusion⟩
    | Grammar symbols states rowCap =>
      step with WordGrammarNative.try_empty_spec arena defs P expr q states symbols rowCap cap
        hnames hi hp hq hw hr as ⟨result, next, hread, hdecision⟩
      cases result with
      | DecidedEmpty empty => exact (WP.spec_ok _).mpr ⟨Kept.ofReads hread, hdecision.mp⟩
      | Unsupported | StateLimit | ProductLimit =>
        exact (WP.spec_ok _).mpr ⟨Kept.ofReads hread, Bool.noConfusion⟩

private theorem boolean_empty_spec (hnm : Function.Injective nm)
    (arena : store.Store) (sorts : Slice sort_decision.Declaration) (expr : eval.Expr)
    (P : Program) (q : Rel) (config : search.BooleanConfig) (hi : Inv arena)
    (hq : ExprAt nm names arena expr q) (hconfig : BooleanAt nm P sorts (some config))
    (hr : Room arena (booleanBudget q (some config))) :
    optimization_plan.boolean_empty arena sorts expr config ⦃ empty next =>
      Kept arena next (booleanBudget q (some config)) ∧ (empty = true → P.pairs q = ∅) ⦄ := by
  unfold optimization_plan.boolean_empty
  step with BooleanUnionSolver.try_decide_spec arena expr config.symbols config.inputs config.gate_capacity P
    hconfig.1 hq hi (hr.mono (Nat.le_add_right _ _)) as ⟨decision, work, current, hpost, hdecision⟩
  have hk : Kept arena current (BooleanUnionSolver.compileBudget config.inputs.val q) :=
    ⟨hpost.inv, hpost.nodes, hpost.cost⟩
  have fallback : (do
      let (outcome, next) ← finite_source.try_decide current sorts expr config.symbols config.inputs config.gate_capacity
      match outcome with
      | .Unsupported => ok (false, next)
      | .CapacityLimit => ok (false, next)
      | .Refuted => ok (true, next)
      | .Witness _ => ok (false, next)) ⦃ empty next =>
        Kept arena next (booleanBudget q (some config)) ∧ (empty = true → P.pairs q = ∅) ⦄ := by
    step with FiniteSource.try_decide_spec current sorts expr config.symbols config.inputs config.gate_capacity
      hnm hconfig.1 hconfig.2 (hq.extends hk.extends) hk.inv (hk.room hr)
      as ⟨outcome, next, hinv, hnodes, hticks, hresult⟩
    have hnext := hk.trans (show Kept current next _ from ⟨hinv, hnodes, hticks⟩)
    cases outcome with
    | Refuted => exact (WP.spec_ok _).mpr ⟨hnext, fun _ => hresult⟩
    | Unsupported | CapacityLimit | Witness _ => exact (WP.spec_ok _).mpr ⟨hnext, Bool.noConfusion⟩
  cases decision with
  | Refuted => exact (WP.spec_ok _).mpr ⟨hk.mono (Nat.le_add_right _ _), fun _ => hdecision.2.2⟩
  | Unsupported | CapacityLimit | Witness _ => exact fallback

theorem try_empty_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    (arena : store.Store) (defs : Slice eval.Expr) (expr : eval.Expr) (P : Program) (q : Rel)
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config)
    (hi : Inv arena) (hp : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena expr q)
    (hb : BooleanAt nm P sorts config.boolean) (hw : WordsAt nm config.word)
    (hr : Room arena (emptyBudget q config)) :
    optimization_plan.try_empty arena defs expr sorts config ⦃ empty next =>
      Kept arena next (emptyBudget q config) ∧ (empty = true → P.pairs q = ∅) ⦄ := by
  unfold optimization_plan.try_empty
  have hr0 : Room arena config.root_fuel.val := hr.mono (Nat.le_add_right _ _)
  step with RootBoundary.refutes_spec hnm (P := P) arena expr config.root_fuel hi hq hr0
    as ⟨empty, afterRoot, hread, hroot⟩
  have hk := Kept.ofReads hread
  have finish (current : store.Store)
      (kept : Kept arena current (config.root_fuel.val + booleanBudget q config.boolean)) :
      optimization_plan.word_empty current defs expr config.word config.pair_capacity ⦃ flag next =>
        Kept arena next (emptyBudget q config) ∧ (flag = true → P.pairs q = ∅) ⦄ := by
    have hroom : Room current (wordBudget config.word) :=
      kept.room (by simpa only [emptyBudget, Nat.add_assoc] using hr)
    step with word_empty_spec hnames current defs expr P q config.word config.pair_capacity
      kept.inv (hp.extends kept.extends) (hq.extends kept.extends) hw hroom
      as ⟨result, next, hword, hresult⟩
    exact ⟨by simpa only [emptyBudget, Nat.add_assoc] using kept.trans hword, hresult⟩
  cases empty with
  | true =>
    exact (WP.spec_ok _).mpr ⟨hk.mono (Nat.le_add_right _ _), hroot⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases hopt : config.boolean with
    | none =>
      exact finish afterRoot (by simpa only [hopt, booleanBudget, Nat.add_zero] using hk)
    | some configB =>
      have hrB : Room afterRoot (booleanBudget q (some configB)) :=
        (hk.room hr).mono (by rw [hopt]; exact Nat.le_add_right _ _)
      have hwB : BooleanAt nm P sorts (some configB) := hopt ▸ hb
      step with boolean_empty_spec hnm afterRoot sorts expr P q configB hk.inv (hq.extends hk.extends) hwB hrB
        as ⟨refuted, current, hpost, hanswer⟩
      have htotal : Kept arena current (config.root_fuel.val + booleanBudget q config.boolean) := by
        simpa only [hopt] using hk.trans hpost
      cases refuted with
      | true =>
        exact (WP.spec_ok _).mpr ⟨htotal.mono (by unfold emptyBudget; omega), hanswer⟩
      | false => exact finish current htotal

theorem unfolding_try_optimized_empty_spec (hnm : Function.Injective nm)
    (hnames : Function.Injective names) (session : eval.Unfolding) (P : Program) (q : Rel)
    (expr : eval.Expr) (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena expr q)
    (hb : BooleanAt nm P sorts config.boolean) (hw : WordsAt nm config.word)
    (hr : Room session.arena (emptyBudget q config)) :
    eval.Unfolding.try_optimized_empty session expr sorts config ⦃ empty next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      Kept session.arena next.arena (emptyBudget q config) ∧ (empty = true → P.pairs q = ∅) ⦄ := by
  unfold eval.Unfolding.try_optimized_empty
  step with try_empty_spec hnm hnames session.arena session.definitions.deref expr P q sorts
    config hs.arena hs.definitions hq hb hw hr as ⟨empty, arena, hkeep, hempty⟩
  exact ⟨⟨hkeep.inv, hs.definitions.extends hkeep.extends, hs.memo.extends hkeep.extends⟩, hkeep,
    hempty⟩

def policy (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config) : SearchPolicy P q :=
  let base := trianglePolicy nil P q arena config.pair_capacity
  { base with
    advance := fun state => state.advance_optimized sorts config
    budget := fun depth => (if depth = 0 then emptyBudget q config else 0) + base.budget depth }

theorem triangleBudget_of_nodes {old next : store.Store} (hn : next.nodes.val = old.nodes.val)
    (nil : Sym) (P : Program) (q : Rel) (cap : Usize) (depth : Nat) :
    (trianglePolicy nil P q next cap).budget depth = (trianglePolicy nil P q old cap).budget depth := by
  have hc : FinitePlan.closeBudget next P q = FinitePlan.closeBudget old P q := by
    cases q <;> simp only [FinitePlan.closeBudget]
    split <;> simp [hn]
  have ht : FinitePlan.triangleBudget next q = FinitePlan.triangleBudget old q := by
    cases q <;> simp only [FinitePlan.triangleBudget]
    split <;> simp [hn]
  simp only [trianglePolicy, plannedPolicy, hc, ht]

/-- Every native optimized step covers the required policy's pairs at the
same depth, and can close early only with the full source relation. -/
theorem search_advance_optimized_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (hs : SearchAt nm names P q state)
    (hB : BooleanAt nm P sorts config.boolean) (hW : WordsAt nm config.word)
    (hr : Room state.unfolding.arena
      ((policy (nm none) P q state.unfolding.arena sorts config).budget state.depth.val)) :
    search.Search.advance_optimized state sorts config ⦃
      PolicyStep nm names (policy (nm none) P q state.unfolding.arena sorts config) state ⦄ := by
  let base := trianglePolicy (nm none) P q state.unfolding.arena config.pair_capacity
  let selected := policy (nm none) P q state.unfolding.arena sorts config
  change Room state.unfolding.arena (selected.budget state.depth.val) at hr
  change search.Search.advance_optimized state sorts config ⦃ PolicyStep nm names selected state ⦄
  unfold search.Search.advance_optimized
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hb : selected.budget state.depth.val = base.budget state.depth.val := by
      simp only [selected, policy, hz, ite_false, Nat.zero_add, base]
    exact fallback_planned_spec base selected state state.unfolding 0 rfl rfl (by simp)
      (by simp [hb]) (search_advance_triangle_spec hnm hnames state config.pair_capacity hs (hb ▸ hr))
  · have hz : state.depth.val = 0 := by scalar_tac
    have hb : selected.budget state.depth.val = emptyBudget q config + base.budget state.depth.val := by
      simp only [selected, policy, hz, ite_true, base]
    have hroom : Room state.unfolding.arena (emptyBudget q config + base.budget state.depth.val) :=
      hb ▸ hr
    step with unfolding_try_optimized_empty_spec hnm hnames state.unfolding P q state.query sorts
      config hs.unfolding hs.query hB hW (hroom.mono (Nat.le_add_right _ _))
      as ⟨empty, session, hus, hdefs, _, hkeep, hempty⟩
    cases empty with
    | true =>
      have hreport : rustAnswerPairs nm session.arena P.sorts.interp eval.Answers.Nil = P.pairs q := by
        rw [hempty rfl, AnswersAt.nil.pairs_eq]
        simp [Answer.pairs]
      refine finish_planned_spec selected state session .Nil hs hus hdefs hkeep.extends ?_ hreport
      rw [hb]
      exact hkeep.ticks.trans (by omega)
    | false =>
      have hs' : SearchAt nm names P q {state with unfolding := session} :=
        ⟨hus, hs.query.extends hkeep.extends, hs.flagsUpper, by simpa only [hdefs] using hs.flagsLength⟩
      let after := trianglePolicy (nm none) P q session.arena config.pair_capacity
      have hsame : after.budget state.depth.val = base.budget state.depth.val :=
        triangleBudget_of_nodes hkeep.nodes _ _ _ _ _
      have hra : Room session.arena (after.budget state.depth.val) := by
        rw [hsame]
        exact hkeep.room hroom
      exact fallback_planned_spec after selected state session (emptyBudget q config)
        rfl rfl hkeep.ticks (by rw [hb, hsame])
        (search_advance_triangle_spec hnm hnames {state with unfolding := session}
          config.pair_capacity hs' hra)

end RwLogVerified.OptimizationPlan
