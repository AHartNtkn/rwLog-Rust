import RwLogVerified.WordPairSource
import RwLogVerified.SearchEntry

/-! # Exact word-pair refutation in resumable search -/

open Aeneas Aeneas.Std Result
open rwlog_core rwlog_core.search RwLog RwLog.Optimized

namespace RwLogVerified

open SourceValidation (DenseProgramAt checkBudget)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The finite source attempt spends arena ticks at depth zero. Its state
accounting is returned alongside the event by the native step. -/
def wordPairPolicy (nil : Sym) (P : Program) (q : Rel) (states : Slice Usize)
    (symbols : word_plan.WordSymbols) (rowLimit pairLimit : Usize) : SearchPolicy P q :=
  let pinned := pinnedPolicy nil P q
  { pinned with
    advance := fun state => do
      let (event, _) ← search.Search.advance_word_pair state states symbols rowLimit pairLimit
      ok event
    budget := fun depth =>
      (if depth = 0 then WordPairSource.compileBudget states.val.length else 0) + pinned.budget depth }

private theorem unfolding_try_word_pair_spec (session : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (states : Slice Usize) (symbols : word_plan.WordSymbols) (rowLimit pairLimit : Usize)
    (hnames : Function.Injective names) (hs : UnfoldingAt nm names P session)
    (hq : ExprAt nm names session.arena query q) (hsy : WordPlan.SymbolsAt nm symbols)
    (hr : Room session.arena (WordPairSource.compileBudget states.val.length)) :
    eval.Unfolding.try_word_pair session query states symbols rowLimit pairLimit ⦃ result next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      Extends session.arena next.arena ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + WordPairSource.compileBudget states.val.length ∧
      WordPairSource.AttemptAt nm P q result ⦄ := by
  unfold eval.Unfolding.try_word_pair
  step with WordPairSource.try_empty_spec session.arena session.definitions.deref query states symbols rowLimit
    pairLimit P q hs.arena hs.definitions hq hnames hsy hr as ⟨result, out, hpost, hdecision⟩
  exact ⟨⟨hpost.inv, hs.definitions.extends hpost.extends, hs.memo.extends hpost.extends⟩,
    hpost.extends, hpost.ticks, hdecision⟩

/-- The native step respects the pinned search obligations and exposes the
checked finite observation that determined its early completion. -/
theorem search_advance_word_pair_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (states : Slice Usize)
    (symbols : word_plan.WordSymbols) (rowLimit pairLimit : Usize)
    (hs : SearchAt nm names P q state) (hsy : WordPlan.SymbolsAt nm symbols)
    (hr : Room state.unfolding.arena ((wordPairPolicy (nm none) P q states symbols rowLimit pairLimit).budget state.depth.val)) :
    search.Search.advance_word_pair state states symbols rowLimit pairLimit ⦃ event attempt =>
      PolicyStep nm names (wordPairPolicy (nm none) P q states symbols rowLimit pairLimit) state event ∧
      WordPairSource.AttemptAt nm P q attempt ⦄ := by
  let pinned := pinnedPolicy (nm none) P q
  let policy := wordPairPolicy (nm none) P q states symbols rowLimit pairLimit
  change Room state.unfolding.arena (policy.budget state.depth.val) at hr
  change search.Search.advance_word_pair state states symbols rowLimit pairLimit ⦃ event attempt =>
    PolicyStep nm names policy state event ∧ WordPairSource.AttemptAt nm P q attempt ⦄
  unfold search.Search.advance_word_pair
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hb : policy.budget state.depth.val = pinned.budget state.depth.val := by
      simp only [policy, wordPairPolicy, hz, ite_false, Nat.zero_add, pinned]
    have hstep : state.advance_pinned ⦃ PolicyStep nm names policy state ⦄ :=
      fallback_planned_spec pinned policy state state.unfolding 0 rfl rfl (by simp)
        (by simp [hb]) (search_advance_pinned_spec hnm hnames state hs (hb ▸ hr))
    step with hstep as ⟨event, h⟩
    exact ⟨h, trivial⟩
  · let cost := WordPairSource.compileBudget states.val.length
    have hz : state.depth.val = 0 := by scalar_tac
    have hb : policy.budget state.depth.val = cost + pinned.budget state.depth.val := by
      simp only [policy, wordPairPolicy, hz, ite_true, pinned, cost]
    have hsum : Room state.unfolding.arena (cost + pinned.budget state.depth.val) := hb ▸ hr
    step with unfolding_try_word_pair_spec state.unfolding P q state.query states symbols rowLimit pairLimit hnames
      hs.unfolding hs.query hsy (hsum.mono (Nat.le_add_right _ _))
      as ⟨result, session, hu, hd, _, he, ht, hdecision⟩
    change session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + cost at ht
    have hs' : SearchAt nm names P q {state with unfolding := session} :=
      ⟨hu, hs.query.extends he, hs.flagsUpper, by simpa only [hd] using hs.flagsLength⟩
    have hnext : Room session.arena (pinned.budget state.depth.val) := by
      simpa only [Nat.add_sub_cancel_left] using hsum.next ht (Nat.le_add_right _ _)
    have fallback : search.Search.advance_pinned {state with unfolding := session} ⦃
        PolicyStep nm names policy state ⦄ :=
      fallback_planned_spec pinned policy state session cost rfl rfl ht hb.ge
        (search_advance_pinned_spec hnm hnames {state with unfolding := session} hs' hnext)
    cases result with
    | NotAttempted | Unsupported | StateLimit | ProductLimit =>
      simp only [bind_ok]
      change (do
        let event ← search.Search.advance_pinned {state with unfolding := session}
        ok (event, (_ : word_pair_source.Attempt))) ⦃ _ ⦄
      step with fallback as ⟨event, hevent⟩
      exact ⟨hevent, hdecision⟩
    | Checked check =>
      simp only [bind_ok]
      change (if check.empty = true then do
          let event ← search.finish_round session state.query state.depth state.flags .Nil true
          ok (event, word_pair_source.Attempt.Checked check)
        else do
          let event ← search.Search.advance_pinned {state with unfolding := session}
          ok (event, word_pair_source.Attempt.Checked check)) ⦃ _ ⦄
      split
      · rename_i hempty
        have hEmpty := hdecision.1.mp hempty
        have hanswers : rustAnswerPairs nm session.arena P.sorts.interp eval.Answers.Nil = P.pairs q := by
          rw [hEmpty, AnswersAt.nil.pairs_eq]
          simp [Answer.pairs]
        have hcost : session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + policy.budget state.depth.val := by
          rw [hb]
          omega
        step with finish_planned_spec policy state session .Nil hs hu hd he hcost hanswers as ⟨event, hevent⟩
        exact ⟨hevent, hdecision⟩
      · step with fallback as ⟨event, hevent⟩
        exact ⟨hevent, hdecision⟩

/-- Structural source validation followed by the native word-pair policy. -/
def checkedWordPairSearch (nil : Sym) (P : Program) (q : Rel) (session : eval.Unfolding)
    (query : eval.Expr) (states : Slice Usize) (symbols : word_plan.WordSymbols)
    (rowLimit pairLimit : Usize) (fuel : Nat) : Result CheckedPrefix := do
  let initialized ← search.Search.new_checked session query
  match initialized with
  | .Invalid session => ok (.invalid session)
  | .Ready state => do
    let events ← runPolicy (wordPairPolicy nil P q states symbols rowLimit pairLimit) state fuel
    ok (.events events)

def checkedWordPairBudget (nil : Sym) (P : Program) (q : Rel) (states : Slice Usize)
    (symbols : word_plan.WordSymbols) (rowLimit pairLimit : Usize) (fuel : Nat) : Nat :=
  checkBudget P q + (wordPairPolicy nil P q states symbols rowLimit pairLimit).prefixBudget 0 fuel

/-- The checked entry preserves soundness, exact final reports, and every
pinned coverage and completion obligation within the word-pair budget. -/
theorem checkedWordPairSearch_spec (hnm : Function.Injective nm) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr) (states : Slice Usize) (symbols : word_plan.WordSymbols)
    (rowLimit pairLimit : Usize) (fuel : Nat) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hw : P.sorts.WellFormed) (hsy : WordPlan.SymbolsAt nm symbols)
    (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room session.arena (checkedWordPairBudget (nm none) P q states symbols rowLimit pairLimit fuel)) :
    checkedWordPairSearch (nm none) P q session query states symbols rowLimit pairLimit fuel
      ⦃ CheckedPrefixCorrect nm names P q query session fuel ⦄ := by
  unfold checkedWordPairSearch
  step with search_new_checked_wellFormed_spec hnm session P q query hs hd hq hw
    (hr.mono (Nat.le_add_right _ _)) as ⟨initialized, hinit⟩
  cases initialized with
  | Invalid rejected =>
    rw [WP.spec_ok]
    exact ⟨fun hw => hinit.ready.mpr hw, hinit.snapshot⟩
  | Ready state =>
    obtain ⟨hstate, _, hzero⟩ := hinit.start
    have hw : P.WellFormed q := hinit.ready.mp trivial
    let policy := wordPairPolicy (nm none) P q states symbols rowLimit pairLimit
    have hroom : Room state.unfolding.arena (policy.prefixBudget state.depth.val fuel) := by
      rw [hzero]
      have hticks : state.unfolding.arena.ticks.val ≤ session.arena.ticks.val + checkBudget P q :=
        hinit.snapshot.ticks
      have hremaining := hr.next hticks (Nat.le_add_right _ _)
      simpa only [checkedWordPairBudget, Nat.add_sub_cancel_left, policy] using hremaining
    have stepCorrect (state : search.Search) (stateAt : SearchAt nm names P q state)
        (hroom : Room state.unfolding.arena (policy.budget state.depth.val)) :
        policy.advance state ⦃ PolicyStep nm names policy state ⦄ := by
      change (do
        let (event, _) ← search.Search.advance_word_pair state states symbols rowLimit pairLimit
        ok event) ⦃ PolicyStep nm names policy state ⦄
      step with search_advance_word_pair_spec hnm hd.injective state states symbols rowLimit pairLimit stateAt hsy hroom
        as ⟨event, _, hevent, _⟩
      exact hevent
    step with runPolicy_spec policy stepCorrect state fuel hstate (by omega) hroom as ⟨events, h⟩
    refine ⟨hw, h.sound, h.final_exact, ?_, ?_⟩
    · intro k hk
      simpa only [hzero, policy, wordPairPolicy] using h.covers k hk
    · intro k hk hc
      apply h.completes k hk
      simpa only [hzero, policy, wordPairPolicy] using hc

end RwLogVerified
