import RwLogVerified.SearchPolicy
import RwLog.Optimized.EpochTrace

/-!
# Observing the resumable Rust driver

A prefix makes up to a fixed number of calls to the extracted `advance`.
Every returned step contributes an emission, including the final report
and a partial report at the representable depth limit.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core rwlog_core.search RwLog

variable {nm : Option Nat → Sym} {names : Nat → Name}

def unfoldingPolicy (nil : Sym) (P : Program) (q : Rel) : SearchPolicy P q where
  advance := search.Search.advance
  pairs depth := Answer.pairs P.sorts.interp (Naive.round P depth q).1
  closes depth := (Naive.round P depth q).2 = true
  budget depth := roundBudget nil P depth q
  pairs_sound := Naive.round_pairs_subset P q

/-- A finite observation of repeated Rust `advance` calls. -/
abbrev runSearch (P : Program) (q : Rel) (nil : Sym) :=
  runPolicy (unfoldingPolicy nil P q)

abbrev searchBudget (nil : Sym) (P : Program) (q : Rel) :=
  (unfoldingPolicy nil P q).prefixBudget

abbrev SearchPrefixCorrect (nm : Option Nat → Sym) (P : Program) (q : Rel) :=
  PolicyPrefixCorrect nm (unfoldingPolicy (nm none) P q)

theorem SearchPrefixCorrect.final_eq_emitted {P : Program} {q : Rel} {depth fuel : Nat}
    {events : List search.SearchStep} (h : SearchPrefixCorrect nm P q depth fuel events)
    {event : search.SearchStep} (hm : event ∈ events) (hc : event.isComplete) :
    event.pairs nm P = searchPairs nm P events :=
  PolicyPrefixCorrect.final_eq_emitted h hm hc

theorem runSearch_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (fuel : Nat)
    (hs : SearchAt nm names P q state)
    (hdepth : state.depth.val + fuel ≤ Usize.max + 1)
    (hroom : Room state.unfolding.arena (searchBudget (nm none) P q state.depth.val fuel)) :
    runSearch P q (nm none) state fuel
      ⦃ events => SearchPrefixCorrect nm P q state.depth.val fuel events ⦄ := by
  refine runPolicy_spec (unfoldingPolicy (nm none) P q) ?_ state fuel hs hdepth hroom
  intro cursor hat hr
  apply WP.spec_mono (search_advance_spec hnm hnames cursor P q hat hr)
  intro event he
  exact ⟨he.sound, he.pairs_eq.ge, he.final_eq, he.closes, he.ticks, he.status⟩

/-- Each current source derivation has a sufficient finite prefix. Empty
spans are covered even at prefix zero. Resource bounds are explicit in
`runSearch_spec`. -/
theorem SearchPrefixCorrect.covers_derivation {P : Program} {q : Rel} {fuel : Nat}
    {events : List search.SearchStep} (h : SearchPrefixCorrect nm P q 0 fuel events)
    {depth : Nat} (hdepth : depth < fuel) {a : Span} (ha : DerivesN P depth q a) :
    a.denAt P.sorts.interp ⊆ searchPairs nm P events := by
  apply (show a.denAt P.sorts.interp ⊆ Answer.pairs P.sorts.interp (Naive.round P depth q).1 from ?_).trans
    (by simpa only [Nat.zero_add, unfoldingPolicy] using h.covers depth hdepth)
  intro p hp
  simp only [Answer.pairs, Set.mem_iUnion]
  exact ⟨a, (Naive.mem_round P depth q a).2 ha, hp⟩

/-- Starting a fresh Rust driver and observing its finite prefix is checked
as one operation. An externally stopped prefix need not have completed. -/
theorem startSearch_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (session : eval.Unfolding) (query : eval.Expr) (fuel : Nat)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hdepth : fuel ≤ Usize.max + 1)
    (hroom : Room session.arena (searchBudget (nm none) P q 0 fuel)) :
    (do let state ← search.Search.new session query; runSearch P q (nm none) state fuel)
      ⦃ events => SearchPrefixCorrect nm P q 0 fuel events ⦄ := by
  step with search_new_spec hnames session P q query hs hq as ⟨state, hstate, hunfolding, _, hzero⟩
  have hr := runSearch_spec hnm hnames state fuel hstate (by simpa [hzero] using hdepth)
    (by simpa [hunfolding, hzero] using hroom)
  simpa only [hzero] using hr

/-- Any finite completion witness for the current Lean naive evaluator
supplies a sufficient finite prefix, subject to representability and arena
room. A Rust prefix may complete before that witness. -/
theorem search_preserves_naive_completion {P : Program} {q : Rel}
    (hn : Naive.runtime.Terminates P q) :
    ∃ fuel, ∀ {events}, SearchPrefixCorrect nm P q 0 fuel events → SearchCompleted events := by
  obtain ⟨depth, hclosed⟩ := Naive.terminates_iff_closedRound.mp hn
  exact ⟨depth + 1, fun h => h.completes depth (Nat.lt_succ_self _)
    (by simpa only [Nat.zero_add, unfoldingPolicy] using hclosed)⟩

/-- Each finite current-source derivation gives a prefix that covers its
entire span, using no rounds for an empty span. -/
theorem search_covers_derivable {P : Program} {q : Rel} {a : Span} (h : Derives P q a) :
    ∃ fuel, ∀ {events}, SearchPrefixCorrect nm P q 0 fuel events →
      a.denAt P.sorts.interp ⊆ searchPairs nm P events := by
  by_cases he : a.denAt P.sorts.interp = ∅
  · exact ⟨0, fun _ => he.symm ▸ Set.empty_subset _⟩
  · obtain ⟨depth, hdepth⟩ := h.derivesN
    exact ⟨depth + 1, fun hp => hp.covers_derivation (Nat.lt_succ_self _) hdepth⟩

theorem search_covers_naive_emission {P : Program} {q : Rel} {a : Span} {n : Nat}
    (h : a ∈ Naive.runtime.emitted (Naive.runtime.init P q) n) :
    ∃ fuel, ∀ {events}, SearchPrefixCorrect nm P q 0 fuel events →
      a.denAt P.sorts.interp ⊆ searchPairs nm P events :=
  search_covers_derivable (Naive.derives_of_runtime_emitted h)

/-- Start and run the extracted driver to a completed emission for a
terminating current reference query, within the stated resources. -/
theorem startSearch_preserves_naive_completion (hnm : Function.Injective nm)
    (hnames : Function.Injective names) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hn : Naive.runtime.Terminates P q) :
    ∃ fuel, fuel ≤ Usize.max + 1 → Room session.arena (searchBudget (nm none) P q 0 fuel) →
      (do let state ← search.Search.new session query; runSearch P q (nm none) state fuel) ⦃ SearchCompleted ⦄ := by
  obtain ⟨fuel, hcomplete⟩ := search_preserves_naive_completion (nm := nm) hn
  refine ⟨fuel, fun hdepth hroom => WP.spec_mono
    (startSearch_spec hnm hnames session query fuel hs hq hdepth hroom) ?_⟩
  intro events h
  exact hcomplete h

/-- Extraction-level source coverage uses a finite prefix from a fresh
driver. The witness for an empty span is allowed to use zero fuel. -/
theorem startSearch_covers_derivable (hnm : Function.Injective nm)
    (hnames : Function.Injective names) {P : Program} {q : Rel} {a : Span}
    (session : eval.Unfolding) (query : eval.Expr)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (ha : Derives P q a) :
    ∃ fuel, fuel ≤ Usize.max + 1 → Room session.arena (searchBudget (nm none) P q 0 fuel) →
      (do let state ← search.Search.new session query; runSearch P q (nm none) state fuel)
        ⦃ events => a.denAt P.sorts.interp ⊆ searchPairs nm P events ⦄ := by
  obtain ⟨fuel, hcover⟩ := search_covers_derivable (nm := nm) ha
  refine ⟨fuel, fun hdepth hroom => WP.spec_mono
    (startSearch_spec hnm hnames session query fuel hs hq hdepth hroom) ?_⟩
  intro events h
  exact hcover h

/-- When resources permit every required finite prefix, the union of Rust
emissions equals the source denotation. Each witness uses a finite prefix. -/
theorem allSearchPairs_eq {P : Program} {q : Rel} (prefixes : Nat → List search.SearchStep)
    (h : ∀ fuel, SearchPrefixCorrect nm P q 0 fuel (prefixes fuel)) :
    (⋃ fuel, searchPairs nm P (prefixes fuel)) = P.pairs q := by
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨fuel, hp⟩
    exact (h fuel).sound hp
  · intro hp
    obtain ⟨a, hd, ha⟩ := mem_pairs_iff_derives.mp hp
    obtain ⟨fuel, hc⟩ := search_covers_derivable (nm := nm) hd
    exact ⟨fuel, hc (h fuel) ha⟩

theorem allSearchPairs_eq_naive {P : Program} {q : Rel} (hw : P.WellFormed q)
    (prefixes : Nat → List search.SearchStep)
    (h : ∀ fuel, SearchPrefixCorrect nm P q 0 fuel (prefixes fuel)) :
    (⋃ fuel, searchPairs nm P (prefixes fuel)) = Naive.runtime.allEmittedPairs P q :=
  (allSearchPairs_eq prefixes h).trans (Naive.allEmittedPairs_eq_pairs hw).symm

/-- Exact denotational agreement with the pinned evaluator's transported
trace in the current program's fixed sort interpretation. -/
theorem allSearchPairs_eq_epoch {P : Program} {q : Rel} (hw : P.WellFormed q)
    (prefixes : Nat → List search.SearchStep)
    (h : ∀ fuel, SearchPrefixCorrect nm P q 0 fuel (prefixes fuel)) :
    (⋃ fuel, searchPairs nm P (prefixes fuel)) = Optimized.EpochTrace.runtime.allEmittedPairs P q :=
  (allSearchPairs_eq prefixes h).trans (Optimized.EpochTrace.allEmittedPairs_eq_pairs hw).symm

end RwLogVerified
