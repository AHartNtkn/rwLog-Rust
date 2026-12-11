import RwLogVerified.OptimizationPlan
import RwLogVerified.SearchEntryObservation

/-!
# Checked optimized search from an immutable snapshot

The first call can execute enabled domain-specific plans. The actual Rust
continuation then takes the pinned path. Structural validation failure is
a separate result from an exact empty query.
-/

open Aeneas Aeneas.Std Result
open rwlog_core rwlog_core.search RwLog RwLog.Optimized

namespace RwLogVerified

open SourceValidation (DenseProgramAt checkBudget)
open OptimizationPlan (BooleanAt WordsAt emptyBudget policy search_advance_optimized_spec)

variable {nm : Option Nat → Sym} {names : Nat → Name}

theorem advance_optimized_eq_pinned {state : search.Search} (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (hz : state.depth.val ≠ 0) :
    state.advance_optimized sorts config = state.advance_pinned := by
  rw [search.Search.advance_optimized]
  split
  · rw [advance_triangle_eq_planned _ hz, search.Search.advance_planned]
    split
    · rfl
    · scalar_tac
  · scalar_tac

def optimizedBudget (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config) : Nat → Nat
  | 0 => 0
  | fuel + 1 => (policy nil P q arena sorts config).budget 0 +
      (pinnedPolicy nil P q).prefixBudget 1 fuel

def runOptimizedSearch (nil : Sym) (P : Program) (q : Rel) (state : search.Search)
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config)
    (fuel : Nat) : Result (List SearchStep) := do
  match fuel with
  | 0 => ok []
  | fuel + 1 => do
    let event ← state.advance_optimized sorts config
    match event.next with
    | none => ok [event]
    | some next => do
      let tail ← runPolicy (pinnedPolicy nil P q) next fuel
      ok (event :: tail)

theorem runOptimizedSearch_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (fuel : Nat) (hs : SearchAt nm names P q state)
    (hz : state.depth.val = 0) (hb : BooleanAt nm P sorts config.boolean)
    (hw : WordsAt nm config.word) (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room state.unfolding.arena
      (optimizedBudget (nm none) P q state.unfolding.arena sorts config fuel)) :
    runOptimizedSearch (nm none) P q state sorts config fuel ⦃ PinnedPrefixCorrect nm P q fuel ⦄ := by
  unfold runOptimizedSearch
  cases fuel with
  | zero =>
    rw [WP.spec_ok]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [searchPairs]
    · simp
    · intro k hk; omega
    · intro k hk; omega
  | succ fuel =>
    let selected := policy (nm none) P q state.unfolding.arena sorts config
    let pinned := pinnedPolicy (nm none) P q
    have hroom : Room state.unfolding.arena
        (selected.budget state.depth.val + pinned.prefixBudget 1 fuel) := by
      rw [hz]
      exact hr
    step with search_advance_optimized_spec hnm hnames state sorts config hs hb hw
      (hroom.mono (Nat.le_add_right _ _)) as ⟨event, hstep⟩
    cases hnext : event.next with
    | none =>
      rw [WP.spec_ok]
      have hdone : event.isComplete := by
        by_contra hopen
        have hmax := hstep.exhausted_depth hnext hopen
        have hpos : 0 < Usize.max := by scalar_tac
        omega
      have hsingle : searchPairs nm P [event] = event.pairs nm P := by
        rw [searchPairs_cons]
        simp [searchPairs]
      refine ⟨hsingle ▸ hstep.sound, ?_, ?_, fun _ _ _ => ⟨event, by simp, hdone⟩⟩
      · intro other hm hc
        obtain rfl := List.mem_singleton.mp hm
        exact hstep.exact_report hc
      · intro k _
        rw [hsingle, hstep.exact_report hdone]
        exact pinned.pairs_sound _
    | some next =>
      obtain ⟨hn, hsucc, hticks⟩ := hstep.next_state hnext
      have hnextDepth : next.depth.val = 1 := by omega
      change next.unfolding.arena.ticks.val ≤
        state.unfolding.arena.ticks.val + selected.budget state.depth.val at hticks
      have hroom' : Room next.unfolding.arena (pinned.prefixBudget next.depth.val fuel) := by
        rw [hnextDepth]
        simpa only [Nat.add_sub_cancel_left] using hroom.next hticks (Nat.le_add_right _ _)
      step with runPolicy_spec pinned (search_advance_pinned_spec hnm hnames)
        next fuel hn (by omega) hroom' as ⟨tail, htail⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [searchPairs_cons]
        exact Set.union_subset hstep.sound htail.sound
      · intro other hm hc
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hstep.exact_report hc
        · exact htail.final_exact other hm hc
      · intro k hk
        rw [searchPairs_cons]
        cases k with
        | zero =>
          have hcovered : pinned.pairs state.depth.val ⊆ event.pairs nm P := hstep.covered
          rw [hz] at hcovered
          exact hcovered.trans Set.subset_union_left
        | succ k =>
          have ht := htail.covers k (Nat.lt_of_succ_lt_succ hk)
          have heq : next.depth.val + k = 0 + (k + 1) := by omega
          rw [heq] at ht
          exact ht.trans Set.subset_union_right
      · intro k hk hc
        cases k with
        | zero =>
          have hdone : pinned.closes state.depth.val := by rwa [hz]
          exact ⟨event, List.mem_cons_self, hstep.completes hdone⟩
        | succ k =>
          have heq : next.depth.val + k = 0 + (k + 1) := by omega
          obtain ⟨e, hm, he⟩ := htail.completes k (Nat.lt_of_succ_lt_succ hk) (heq.symm ▸ hc)
          exact ⟨e, List.mem_cons_of_mem _ hm, he⟩

def checkedOptimizedSearch (nil : Sym) (P : Program) (q : Rel) (session : eval.Unfolding)
    (query : eval.Expr) (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config)
    (fuel : Nat) : Result CheckedPrefix := do
  let initialized ← search.Search.new_checked session query
  match initialized with
  | .Invalid session => ok (.invalid session)
  | .Ready state => do
    let events ← runOptimizedSearch nil P q state sorts config fuel
    ok (.events events)

def checkedOptimizedBudget (nil : Sym) (P : Program) (q : Rel) (arena : store.Store)
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config) (fuel : Nat) : Nat :=
  checkBudget P q + optimizedBudget nil P q arena sorts config fuel

private theorem optimizedBudget_of_nodes {arena next : store.Store} (h : next.nodes.val = arena.nodes.val)
    (nil : Sym) (P : Program) (q : Rel) (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (fuel : Nat) :
    optimizedBudget nil P q next sorts config fuel = optimizedBudget nil P q arena sorts config fuel := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [optimizedBudget, policy]
    rw [OptimizationPlan.triangleBudget_of_nodes h]

theorem checkedOptimizedSearch_spec (hnm : Function.Injective nm) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr) (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (fuel : Nat) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hsorts : P.sorts.WellFormed)
    (hb : BooleanAt nm P sorts config.boolean) (hw : WordsAt nm config.word)
    (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room session.arena (checkedOptimizedBudget (nm none) P q session.arena sorts config fuel)) :
    checkedOptimizedSearch (nm none) P q session query sorts config fuel
      ⦃ CheckedPrefixCorrect nm names P q query session fuel ⦄ := by
  unfold checkedOptimizedSearch
  step with search_new_checked_wellFormed_spec hnm session P q query hs hd hq hsorts
    (hr.mono (Nat.le_add_right _ _)) as ⟨initialized, hinit⟩
  cases initialized with
  | Invalid rejected =>
    rw [WP.spec_ok]
    exact ⟨fun hw => hinit.ready.mpr hw, hinit.snapshot⟩
  | Ready state =>
    obtain ⟨hstate, _, hz⟩ := hinit.start
    have hwell : P.WellFormed q := hinit.ready.mp trivial
    have hroom : Room state.unfolding.arena
        (optimizedBudget (nm none) P q state.unfolding.arena sorts config fuel) := by
      have hnodes : state.unfolding.arena.nodes.val = session.arena.nodes.val := hinit.snapshot.nodes
      have hticks : state.unfolding.arena.ticks.val ≤ session.arena.ticks.val + checkBudget P q :=
        hinit.snapshot.ticks
      rw [optimizedBudget_of_nodes hnodes]
      have hremaining := hr.next hticks (Nat.le_add_right _ _)
      simpa only [checkedOptimizedBudget, Nat.add_sub_cancel_left] using hremaining
    step with runOptimizedSearch_spec hnm hd.injective state sorts config fuel hstate hz hb hw hdepth
      hroom as ⟨events, h⟩
    exact ⟨hwell, h⟩

theorem checkedOptimizedSearch_wellFormed_spec (hnm : Function.Injective nm) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr) (sorts : Slice sort_decision.Declaration)
    (config : optimization_plan.Config) (fuel : Nat) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hwell : P.WellFormed q)
    (hb : BooleanAt nm P sorts config.boolean) (hw : WordsAt nm config.word)
    (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room session.arena (checkedOptimizedBudget (nm none) P q session.arena sorts config fuel)) :
    checkedOptimizedSearch (nm none) P q session query sorts config fuel ⦃ result =>
      ∃ events, result = .events events ∧ PinnedPrefixCorrect nm P q fuel events ⦄ := by
  refine WP.spec_mono (checkedOptimizedSearch_spec hnm session query sorts config fuel
    hs hd hq hwell.2.2.1 hb hw hdepth hr) ?_
  intro result h
  cases result with
  | invalid after => exact (h.1 hwell).elim
  | events events => exact ⟨events, rfl, h.2⟩

theorem checkedOptimizedSearch_covers_derivation (hnm : Function.Injective nm)
    {P : Program} {q : Rel} {span : Span} (session : eval.Unfolding) (query : eval.Expr)
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config)
    (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hwell : P.WellFormed q)
    (hb : BooleanAt nm P sorts config.boolean) (hw : WordsAt nm config.word)
    (hspan : Derives P q span) :
    ∃ fuel, fuel ≤ Usize.max + 1 →
      Room session.arena (checkedOptimizedBudget (nm none) P q session.arena sorts config fuel) →
      checkedOptimizedSearch (nm none) P q session query sorts config fuel ⦃ result =>
        ∃ events, result = .events events ∧ span.denAt P.sorts.interp ⊆ searchPairs nm P events ⦄ := by
  obtain ⟨fuel, hcover⟩ := pinned_covers_derivable (nm := nm) hspan
  refine ⟨fuel, fun hdepth hroom => WP.spec_mono (checkedOptimizedSearch_wellFormed_spec hnm
    session query sorts config fuel hs hd hq hwell hb hw hdepth hroom) ?_⟩
  rintro result ⟨events, hresult, hspec⟩
  exact ⟨events, hresult, hcover hspec⟩

/-- Every finite reference completion gives an exact native final report,
with representability and combined arena work checked at its finite prefix. -/
theorem checkedOptimizedSearch_preserves_reference_completion (hnm : Function.Injective nm)
    {P : Program} {q : Rel} (session : eval.Unfolding) (query : eval.Expr)
    (sorts : Slice sort_decision.Declaration) (config : optimization_plan.Config)
    (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hwell : P.WellFormed q)
    (hb : BooleanAt nm P sorts config.boolean) (hw : WordsAt nm config.word)
    (hreference : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ fuel, fuel ≤ Usize.max + 1 →
      Room session.arena (checkedOptimizedBudget (nm none) P q session.arena sorts config fuel) →
      checkedOptimizedSearch (nm none) P q session query sorts config fuel ⦃ result =>
        ∃ events, result = .events events ∧
          ∃ report ∈ events, report.isComplete ∧
            report.pairs nm P = searchPairs nm P events ∧
            searchPairs nm P events = EpochTrace.runtime.allEmittedPairs P q ⦄ := by
  obtain ⟨depth, hclosed⟩ := EpochTrace.terminates_iff_finalRound.mp
    ((EpochTrace.terminates_iff_reference P q).mp hreference)
  refine ⟨depth + 1, fun hdepth hroom => WP.spec_mono (checkedOptimizedSearch_wellFormed_spec hnm
    session query sorts config (depth + 1) hs hd hq hwell hb hw hdepth hroom) ?_⟩
  rintro result ⟨events, hresult, hspec⟩
  obtain ⟨report, hm, hc⟩ := hspec.completes depth (Nat.lt_succ_self _)
    (by simpa only [Nat.zero_add, pinnedPolicy] using Or.inr hclosed)
  have he := hspec.final_eq_emitted hm hc
  exact ⟨events, hresult, report, hm, hc, he,
    he.symm.trans ((hspec.final_exact report hm hc).trans
      (EpochTrace.allEmittedPairs_eq_pairs hwell).symm)⟩

end RwLogVerified
