import RwLogVerified.FiniteSource
import RwLogVerified.SearchEntry

/-!
# Guarded Boolean refutation in resumable search

A cursor attempts the finite source solver at depth zero. A certified empty
relation can complete immediately. The existing pinned policy services all
other outcomes and every later depth.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core rwlog_core.search RwLog RwLog.Optimized
open SourceValidation (DenseProgramAt checkBudget)

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- The finite attempt has an explicit arena budget at the first depth. -/
def booleanPolicy (nil : Sym) (P : Program) (q : Rel) (sorts : Slice sort_decision.Declaration)
    (config : search.BooleanConfig) : SearchPolicy P q :=
  let pinned := pinnedPolicy nil P q
  { pinned with
    advance := fun state => search.Search.advance_boolean state sorts config
    budget := fun depth =>
      (if depth = 0 then FiniteSource.compileBudget config.inputs.val q else 0) + pinned.budget depth }

private def BooleanResult (P : Program) (q : Rel) (inputs : Nat) : finite_source.Decision → Prop
  | .Unsupported | .CapacityLimit => True
  | .Refuted => P.pairs q = ∅
  | .Witness bits => bits.val.length = inputs ∧ RwLog.Optimized.FiniteSource.decode inputs bits.val ∈ P.pairs q

private theorem unfolding_try_boolean_plan_spec (session : eval.Unfolding) (P : Program) (q : Rel)
    (query : eval.Expr) (sorts : Slice sort_decision.Declaration) (symbols : finite_source.Symbols)
    (inputs capacity : Usize) (hnm : Function.Injective nm) (hs : UnfoldingAt nm names P session)
    (hq : ExprAt nm names session.arena query q) (hsort : SortDecision.SortsAt nm sorts P.sorts)
    (hsy : FiniteSource.SymbolsAt nm symbols) (hr : Room session.arena (FiniteSource.compileBudget inputs.val q)) :
    eval.Unfolding.try_boolean_plan session query sorts symbols inputs capacity ⦃ result next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧ next.memo = session.memo ∧
      Extends session.arena next.arena ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + FiniteSource.compileBudget inputs.val q ∧
      BooleanResult P q inputs.val result ⦄ := by
  unfold eval.Unfolding.try_boolean_plan
  step with FiniteSource.try_decide_spec session.arena sorts query symbols inputs capacity hnm hsy hsort
    hq hs.arena hr as ⟨result, next, hi, hn, ht, hd⟩
  have he := Extends.of_eq hn
  exact ⟨⟨hi, hs.definitions.extends he, hs.memo.extends he⟩, he, ht, hd⟩

/-- The public Boolean step preserves pinned coverage and completion. Its
only added completion event represents a certified empty source relation. -/
theorem search_advance_boolean_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (sorts : Slice sort_decision.Declaration)
    (config : search.BooleanConfig) (hs : SearchAt nm names P q state)
    (hsort : SortDecision.SortsAt nm sorts P.sorts) (hsy : FiniteSource.SymbolsAt nm config.symbols)
    (hr : Room state.unfolding.arena ((booleanPolicy (nm none) P q sorts config).budget state.depth.val)) :
    search.Search.advance_boolean state sorts config ⦃
      PolicyStep nm names (booleanPolicy (nm none) P q sorts config) state ⦄ := by
  let pinned := pinnedPolicy (nm none) P q
  let policy := booleanPolicy (nm none) P q sorts config
  change Room state.unfolding.arena (policy.budget state.depth.val) at hr
  change search.Search.advance_boolean state sorts config ⦃ PolicyStep nm names policy state ⦄
  unfold search.Search.advance_boolean
  split
  · have hz : state.depth.val ≠ 0 := by scalar_tac
    have hb : policy.budget state.depth.val = pinned.budget state.depth.val := by
      simp only [policy, booleanPolicy, hz, ite_false, Nat.zero_add, pinned]
    exact fallback_planned_spec pinned policy state state.unfolding 0 rfl rfl (by simp)
      (by simp [hb]) (search_advance_pinned_spec hnm hnames state hs (hb ▸ hr))
  · let cost := FiniteSource.compileBudget config.inputs.val q
    have hz : state.depth.val = 0 := by scalar_tac
    have hb : policy.budget state.depth.val = cost + pinned.budget state.depth.val := by
      simp only [policy, booleanPolicy, hz, ite_true, pinned, cost]
    have hsum : Room state.unfolding.arena (cost + pinned.budget state.depth.val) := hb ▸ hr
    step with unfolding_try_boolean_plan_spec state.unfolding P q state.query sorts config.symbols
      config.inputs config.gate_capacity hnm hs.unfolding hs.query hsort hsy (hsum.mono (Nat.le_add_right _ _))
      as ⟨result, session, hu, hd, _, he, ht, hdecision⟩
    change session.arena.ticks.val ≤ state.unfolding.arena.ticks.val + cost at ht
    have hs' : SearchAt nm names P q {state with unfolding := session} :=
      ⟨hu, hs.query.extends he, hs.flagsUpper, by simpa only [hd] using hs.flagsLength⟩
    have hnext : Room session.arena (pinned.budget state.depth.val) := by
      simpa only [Nat.add_sub_cancel_left] using hsum.next ht (Nat.le_add_right _ _)
    have hf := fallback_planned_spec pinned policy state session cost rfl rfl ht hb.ge
      (search_advance_pinned_spec hnm hnames {state with unfolding := session} hs' hnext)
    cases result with
    | Unsupported | CapacityLimit | Witness _ => exact hf
    | Refuted =>
      have hEmpty : P.pairs q = ∅ := hdecision
      have hanswers : rustAnswerPairs nm session.arena P.sorts.interp eval.Answers.Nil = P.pairs q := by
        rw [hEmpty, AnswersAt.nil.pairs_eq]
        simp [Answer.pairs]
      refine finish_planned_spec policy state session .Nil hs hu hd he ?_ hanswers
      rw [hb]
      omega

/-- Compose native structural validation and the publicly callable Boolean step. -/
def checkedBooleanSearch (nil : Sym) (P : Program) (q : Rel) (session : eval.Unfolding)
    (query : eval.Expr) (sorts : Slice sort_decision.Declaration) (config : search.BooleanConfig)
    (fuel : Nat) : Result CheckedPrefix := do
  let initialized ← search.Search.new_checked session query
  match initialized with
  | .Invalid session => ok (.invalid session)
  | .Ready state => do
    let events ← runPolicy (booleanPolicy nil P q sorts config) state fuel
    ok (.events events)

def checkedBooleanBudget (nil : Sym) (P : Program) (q : Rel) (sorts : Slice sort_decision.Declaration)
    (config : search.BooleanConfig) (fuel : Nat) : Nat :=
  checkBudget P q + (booleanPolicy nil P q sorts config).prefixBudget 0 fuel

/-- Structural rejection remains explicit. The checked finite step preserves
pinned coverage and exact final reports for represented well-formed input. -/
theorem checkedBooleanSearch_spec (hnm : Function.Injective nm) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr) (sorts : Slice sort_decision.Declaration)
    (config : search.BooleanConfig) (fuel : Nat) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hw : P.sorts.WellFormed)
    (hso : SortDecision.SortsAt nm sorts P.sorts) (hsy : FiniteSource.SymbolsAt nm config.symbols)
    (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room session.arena (checkedBooleanBudget (nm none) P q sorts config fuel)) :
    checkedBooleanSearch (nm none) P q session query sorts config fuel
      ⦃ CheckedPrefixCorrect nm names P q query session fuel ⦄ := by
  rw [checkedBooleanSearch]
  step with search_new_checked_wellFormed_spec hnm session P q query hs hd hq hw
    (hr.mono (Nat.le_add_right _ _)) as ⟨initialized, hinit⟩
  cases initialized with
  | Invalid rejected =>
    rw [WP.spec_ok]
    exact ⟨fun hw => hinit.ready.mpr hw, hinit.snapshot⟩
  | Ready state =>
    obtain ⟨hstate, _, hzero⟩ := hinit.start
    have hw : P.WellFormed q := hinit.ready.mp trivial
    let policy := booleanPolicy (nm none) P q sorts config
    have hroom : Room state.unfolding.arena (policy.prefixBudget state.depth.val fuel) := by
      rw [hzero]
      have hticks : state.unfolding.arena.ticks.val ≤ session.arena.ticks.val + checkBudget P q :=
        hinit.snapshot.ticks
      have hremaining := hr.next hticks (Nat.le_add_right _ _)
      simpa only [checkedBooleanBudget, Nat.add_sub_cancel_left, policy] using hremaining
    step with runPolicy_spec policy (fun state stateAt room =>
      search_advance_boolean_spec hnm hd.injective state sorts config stateAt hso hsy room)
      state fuel hstate (by omega) hroom as ⟨events, h⟩
    refine ⟨hw, h.sound, h.final_exact, ?_, ?_⟩
    · intro k hk
      simpa only [hzero, policy, booleanPolicy] using h.covers k hk
    · intro k hk hc
      apply h.completes k hk
      simpa only [hzero, policy, booleanPolicy] using hc

/-- A finite pinned completion witness also closes the checked Boolean prefix. -/
theorem checkedBooleanSearch_preserves_reference_completion (hnm : Function.Injective nm)
    {P : Program} {q : Rel} (session : eval.Unfolding) (query : eval.Expr)
    (sorts : Slice sort_decision.Declaration) (config : search.BooleanConfig)
    (hs : UnfoldingAt nm names P session) (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hw : P.WellFormed q)
    (hso : SortDecision.SortsAt nm sorts P.sorts) (hsy : FiniteSource.SymbolsAt nm config.symbols)
    (hn : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ fuel, fuel ≤ Usize.max + 1 → Room session.arena (checkedBooleanBudget (nm none) P q sorts config fuel) →
      checkedBooleanSearch (nm none) P q session query sorts config fuel ⦃ result =>
        ∃ events, result = .events events ∧ SearchCompleted events ⦄ := by
  obtain ⟨depth, hclose⟩ := EpochTrace.terminates_iff_finalRound.mp ((EpochTrace.terminates_iff_reference P q).mp hn)
  refine ⟨depth + 1, fun hdepth hroom => WP.spec_mono (checkedBooleanSearch_spec hnm session query sorts config
    (depth + 1) hs hd hq hw.2.2.1 hso hsy hdepth hroom) ?_⟩
  intro result h
  cases result with
  | invalid rejected => exact (h.1 hw).elim
  | events events =>
    exact ⟨events, rfl, h.2.completes depth (Nat.lt_succ_self _) (by simpa only [Nat.zero_add, pinnedPolicy] using Or.inr hclose)⟩

end RwLogVerified
