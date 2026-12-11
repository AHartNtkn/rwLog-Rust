import RwLogVerified.SearchInit
import RwLogVerified.SearchWord

/-!
# Validation, optimization dispatch, and observable search

This observer composes the extracted Rust checked constructor with the
word-planned search. Structural rejection remains visible and cannot
publish an empty completion.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core rwlog_core.search RwLog RwLog.Optimized
open SourceValidation (DenseProgramAt checkBudget)

variable {nm : Option Nat → Sym} {names : Nat → Name}

inductive CheckedPrefix where
  | invalid (session : eval.Unfolding)
  | events (observed : List SearchStep)

def checkedWordSearch (nil : Sym) (P : Program) (q : Rel) (session : eval.Unfolding)
    (query : eval.Expr) (symbols : word_plan.WordSymbols) (pairCapacity : Usize)
    (fuel : Nat) : Result CheckedPrefix := do
  let initialized ← search.Search.new_checked session query
  match initialized with
  | .Invalid session => ok (.invalid session)
  | .Ready state => do
    let events ← runWordSearch nil P q state symbols pairCapacity fuel
    ok (.events events)

def checkedWordBudget (nil : Sym) (P : Program) (q : Rel) (arena : store.Store) (fuel : Nat) : Nat :=
  checkBudget P q + wordSearchBudget nil P q arena fuel

def CheckedPrefixCorrect (nm : Option Nat → Sym) (names : Nat → Name)
    (P : Program) (q : Rel) (query : eval.Expr) (session : eval.Unfolding)
    (fuel : Nat) : CheckedPrefix → Prop
  | .invalid after => ¬ P.WellFormed q ∧ ValidationSnapshot nm names P q query session after
  | .events events => P.WellFormed q ∧ PinnedPrefixCorrect nm P q fuel events

private theorem wordSearchBudget_of_nodes {arena next : store.Store}
    (h : next.nodes.val = arena.nodes.val) (nil : Sym) (P : Program) (q : Rel) (fuel : Nat) :
    wordSearchBudget nil P q next fuel = wordSearchBudget nil P q arena fuel := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [wordSearchBudget, plannedSearchBudget, FinitePlan.closeBudget]
    split <;> simp_all

theorem checkedWordSearch_spec (hnm : Function.Injective nm) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr) (symbols : word_plan.WordSymbols)
    (pairCapacity : Usize) (fuel : Nat) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hsorts : P.sorts.WellFormed)
    (hsym : WordPlan.SymbolsAt nm symbols) (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room session.arena (checkedWordBudget (nm none) P q session.arena fuel)) :
    checkedWordSearch (nm none) P q session query symbols pairCapacity fuel
      ⦃ CheckedPrefixCorrect nm names P q query session fuel ⦄ := by
  rw [checkedWordSearch]
  step with search_new_checked_wellFormed_spec hnm session P q query hs hd hq hsorts
    (hr.mono (Nat.le_add_right _ _)) as ⟨initialized, hinit⟩
  cases initialized with
  | Invalid rejected =>
    rw [WP.spec_ok]
    exact ⟨fun hw => hinit.ready.mpr hw, hinit.snapshot⟩
  | Ready state =>
    obtain ⟨hstate, _, hzero⟩ := hinit.start
    have hw : P.WellFormed q := hinit.ready.mp trivial
    have hroom : Room state.unfolding.arena
        (wordSearchBudget (nm none) P q state.unfolding.arena fuel) := by
      have hnodes : state.unfolding.arena.nodes.val = session.arena.nodes.val := hinit.snapshot.nodes
      have hticks : state.unfolding.arena.ticks.val ≤ session.arena.ticks.val + checkBudget P q :=
        hinit.snapshot.ticks
      rw [wordSearchBudget_of_nodes hnodes]
      have hremaining := hr.next hticks (Nat.le_add_right _ _)
      simpa only [checkedWordBudget, Nat.add_sub_cancel_left] using hremaining
    step with runWordSearch_spec hnm hd.injective state symbols pairCapacity fuel hstate hzero
      hsym hdepth hroom as ⟨events, h⟩
    exact ⟨hw, h⟩

theorem checkedWordSearch_wellFormed_spec (hnm : Function.Injective nm) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr) (symbols : word_plan.WordSymbols)
    (pairCapacity : Usize) (fuel : Nat) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hw : P.WellFormed q)
    (hsym : WordPlan.SymbolsAt nm symbols) (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room session.arena (checkedWordBudget (nm none) P q session.arena fuel)) :
    checkedWordSearch (nm none) P q session query symbols pairCapacity fuel ⦃ result =>
      ∃ events, result = .events events ∧ PinnedPrefixCorrect nm P q fuel events ⦄ := by
  refine WP.spec_mono (checkedWordSearch_spec hnm session query symbols pairCapacity fuel
    hs hd hq hw.2.2.1 hsym hdepth hr) ?_
  intro result h
  cases result with
  | invalid after => exact (h.1 hw).elim
  | events events => exact ⟨events, rfl, h.2⟩

theorem checkedWordSearch_covers_derivation (hnm : Function.Injective nm)
    {P : Program} {q : Rel} {a : Span} (session : eval.Unfolding) (query : eval.Expr)
    (symbols : word_plan.WordSymbols) (pairCapacity : Usize) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hw : P.WellFormed q)
    (hsym : WordPlan.SymbolsAt nm symbols) (ha : Derives P q a) :
    ∃ fuel, fuel ≤ Usize.max + 1 → Room session.arena (checkedWordBudget (nm none) P q session.arena fuel) →
      checkedWordSearch (nm none) P q session query symbols pairCapacity fuel ⦃ result =>
        ∃ events, result = .events events ∧ a.denAt P.sorts.interp ⊆ searchPairs nm P events ⦄ := by
  obtain ⟨fuel, hcover⟩ := pinned_covers_derivable (nm := nm) ha
  refine ⟨fuel, fun hdepth hroom => WP.spec_mono (checkedWordSearch_wellFormed_spec
    hnm session query symbols pairCapacity fuel hs hd hq hw hsym hdepth hroom) ?_⟩
  rintro result ⟨events, he, hc⟩
  exact ⟨events, he, hcover hc⟩

theorem checkedWordSearch_covers_reference_emission (hnm : Function.Injective nm)
    {P : Program} {q : Rel} {a : Span} {n : Nat} (session : eval.Unfolding) (query : eval.Expr)
    (symbols : word_plan.WordSymbols) (pairCapacity : Usize) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hw : P.WellFormed q)
    (hsym : WordPlan.SymbolsAt nm symbols)
    (ha : a ∈ EpochTrace.runtime.emitted (EpochTrace.runtime.init P q) n) :
    ∃ fuel, fuel ≤ Usize.max + 1 → Room session.arena (checkedWordBudget (nm none) P q session.arena fuel) →
      checkedWordSearch (nm none) P q session query symbols pairCapacity fuel ⦃ result =>
        ∃ events, result = .events events ∧ a.denAt P.sorts.interp ⊆ searchPairs nm P events ⦄ := by
  obtain ⟨fuel, hcover⟩ := pinned_covers_reference_emission (nm := nm) ha
  refine ⟨fuel, fun hdepth hroom => WP.spec_mono (checkedWordSearch_wellFormed_spec
    hnm session query symbols pairCapacity fuel hs hd hq hw hsym hdepth hroom) ?_⟩
  rintro result ⟨events, he, hc⟩
  exact ⟨events, he, hcover hc⟩

/-- Finite pinned completion is preserved through source checking and
word/finite dispatch, with the budget for both initialization and search. -/
theorem checkedWordSearch_preserves_reference_completion (hnm : Function.Injective nm)
    {P : Program} {q : Rel} (session : eval.Unfolding) (query : eval.Expr)
    (symbols : word_plan.WordSymbols) (pairCapacity : Usize)
    (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hw : P.WellFormed q)
    (hsym : WordPlan.SymbolsAt nm symbols)
    (hn : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ fuel, fuel ≤ Usize.max + 1 → Room session.arena (checkedWordBudget (nm none) P q session.arena fuel) →
      checkedWordSearch (nm none) P q session query symbols pairCapacity fuel ⦃ result =>
        ∃ events, result = .events events ∧ SearchCompleted events ⦄ := by
  obtain ⟨depth, hc⟩ := EpochTrace.terminates_iff_finalRound.mp ((EpochTrace.terminates_iff_reference P q).mp hn)
  refine ⟨depth + 1, fun hdepth hroom => WP.spec_mono
    (checkedWordSearch_wellFormed_spec hnm session query symbols pairCapacity (depth + 1) hs hd hq hw hsym
      hdepth hroom) ?_⟩
  rintro result ⟨events, he, h⟩
  exact ⟨events, he, h.completes depth (Nat.lt_succ_self _) (by simpa only [Nat.zero_add, pinnedPolicy] using Or.inr hc)⟩

end RwLogVerified
