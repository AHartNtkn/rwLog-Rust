import RwLogVerified.Search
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

/-- Iterate the extracted Rust operation until the fuel or continuation is
exhausted. An execution failure is retained by `Result`. -/
def runSearch (state : search.Search) : Nat → Result (List search.SearchStep)
  | 0 => ok []
  | fuel + 1 => do
    let event ← search.Search.advance state
    match SearchStep.next event with
    | none => ok [event]
    | some next => do
      let tail ← runSearch next fuel
      ok (event :: tail)

/-- Each event keeps the arena in which its answer identifiers are read. -/
def searchPairs (nm : Option Nat → Sym) (P : Program) (events : List search.SearchStep) : PRel :=
  ⋃ event ∈ events, SearchStep.pairs nm P event

def SearchCompleted (events : List search.SearchStep) : Prop :=
  ∃ event ∈ events, SearchStep.isComplete event

theorem searchPairs_cons (nm : Option Nat → Sym) (P : Program) (event : search.SearchStep)
    (events : List search.SearchStep) :
    searchPairs nm P (event :: events) = SearchStep.pairs nm P event ∪ searchPairs nm P events := by
  ext p
  simp only [searchPairs, Set.mem_iUnion, List.mem_cons, Set.mem_union]
  constructor
  · rintro ⟨other, rfl | h, hp⟩
    · exact Or.inl hp
    · exact Or.inr ⟨other, h, hp⟩
  · exact fun h => h.elim (fun hp => ⟨event, Or.inl rfl, hp⟩)
      (fun ⟨other, hm, hp⟩ => ⟨other, Or.inr hm, hp⟩)

theorem event_pairs_subset {P : Program} {events : List search.SearchStep} {event : search.SearchStep}
    (h : event ∈ events) : SearchStep.pairs nm P event ⊆ searchPairs nm P events := by
  intro p hp
  simp only [searchPairs, Set.mem_iUnion]
  exact ⟨event, h, hp⟩

/-- A sufficient arena tick allowance for all rounds in a finite prefix.
This allowance is valid even when no cached result is reused. -/
def searchBudget (nil : Sym) (P : Program) (q : Rel) (depth : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => roundBudget nil P depth q + searchBudget nil P q (depth + 1) fuel

structure SearchPrefixCorrect (nm : Option Nat → Sym) (P : Program) (q : Rel)
    (depth fuel : Nat) (events : List search.SearchStep) : Prop where
  sound : searchPairs nm P events ⊆ P.pairs q
  final_exact : ∀ event ∈ events, SearchStep.isComplete event → SearchStep.pairs nm P event = P.pairs q
  covers : ∀ k < fuel, Answer.pairs P.sorts.interp (Naive.round P (depth + k) q).1 ⊆
    searchPairs nm P events
  completes : ∀ k < fuel, (Naive.round P (depth + k) q).2 = true → SearchCompleted events

theorem SearchPrefixCorrect.final_eq_emitted {P : Program} {q : Rel} {depth fuel : Nat}
    {events : List search.SearchStep} (h : SearchPrefixCorrect nm P q depth fuel events)
    {event : search.SearchStep} (hm : event ∈ events) (hc : SearchStep.isComplete event) :
    SearchStep.pairs nm P event = searchPairs nm P events := by
  apply Set.Subset.antisymm (event_pairs_subset hm)
  rw [h.final_exact event hm hc]
  exact h.sound

theorem runSearch_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (fuel : Nat)
    (hs : SearchAt nm names P q state)
    (hdepth : state.depth.val + fuel ≤ Usize.max + 1)
    (hroom : Room state.unfolding.arena (searchBudget (nm none) P q state.depth.val fuel)) :
    runSearch state fuel ⦃ events => SearchPrefixCorrect nm P q state.depth.val fuel events ⦄ := by
  induction fuel generalizing state with
  | zero =>
    rw [runSearch, WP.spec_ok]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [searchPairs]
    · simp
    · intro k hk
      omega
    · intro k hk
      omega
  | succ fuel ih =>
    rw [runSearch]
    have hallow : Room state.unfolding.arena (roundBudget (nm none) P state.depth.val q) :=
      hroom.mono (by simp [searchBudget])
    step with search_advance_spec hnm hnames state P q hs hallow as ⟨event, hevent⟩
    cases hnext : SearchStep.next event with
    | none =>
      rw [WP.spec_ok]
      have hsingle : searchPairs nm P [event] = SearchStep.pairs nm P event := by
        rw [searchPairs_cons]
        simp [searchPairs]
      refine ⟨hsingle ▸ hevent.sound, ?_, ?_, ?_⟩
      · intro e hm hc
        obtain rfl := List.mem_singleton.mp hm
        exact hevent.final_eq hc
      · intro k hk
        rw [hsingle]
        by_cases hc : SearchStep.isComplete event
        · rw [hevent.final_eq hc]
          exact Naive.round_pairs_subset P q (state.depth.val + k)
        · have hmax := hevent.depth_limit_of_next_none hnext hc
          have hk0 : k = 0 := by omega
          simp [hk0, hevent.pairs_eq]
      · intro k hk hclosed
        refine ⟨event, by simp, ?_⟩
        by_contra hc
        have hmax := hevent.depth_limit_of_next_none hnext hc
        have hk0 : k = 0 := by omega
        exact hc (hevent.closes (by simpa [hk0] using hclosed))
    | some next =>
      have hstep := hevent.next_depth hnext
      have hticks : next.unfolding.arena.ticks.val ≤ state.unfolding.arena.ticks.val +
          roundBudget (nm none) P state.depth.val q := by
        cases event with
        | Emitted d a continuation =>
          simp only [SearchStep.next, Option.some.injEq] at hnext
          subst next
          exact hevent.ticks
        | Complete d a session | DepthLimit d a session =>
          simp [SearchStep.next] at hnext
      have hremain : Room next.unfolding.arena (searchBudget (nm none) P q next.depth.val fuel) := by
        rw [hstep]
        rw [searchBudget] at hroom
        have h := hroom.next hticks (Nat.le_add_right _ _)
        simpa only [Nat.add_sub_cancel_left] using h
      step with ih next (hevent.next_at hnext) (by omega) hremain as ⟨tail, htail⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [searchPairs_cons]
        exact Set.union_subset hevent.sound htail.sound
      · intro e hm hc
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hevent.final_eq hc
        · exact htail.final_exact _ hm hc
      · intro k hk
        rw [searchPairs_cons]
        cases k with
        | zero =>
          simp only [Nat.add_zero, ← hevent.pairs_eq]
          exact Set.subset_union_left
        | succ k =>
          rw [show state.depth.val + (k + 1) = next.depth.val + k by omega]
          exact (htail.covers k (by omega)).trans Set.subset_union_right
      · intro k hk hclosed
        cases k with
        | zero => exact ⟨event, List.mem_cons_self, hevent.closes (by simpa using hclosed)⟩
        | succ k =>
          rw [show state.depth.val + (k + 1) = next.depth.val + k by omega] at hclosed
          obtain ⟨e, hm, hc⟩ := htail.completes k (by omega) hclosed
          exact ⟨e, List.mem_cons_of_mem _ hm, hc⟩

/-- Each current source derivation has a sufficient finite prefix. Empty
spans are covered even at prefix zero. Resource bounds are explicit in
`runSearch_spec`. -/
theorem SearchPrefixCorrect.covers_derivation {P : Program} {q : Rel} {fuel : Nat}
    {events : List search.SearchStep} (h : SearchPrefixCorrect nm P q 0 fuel events)
    {depth : Nat} (hdepth : depth < fuel) {a : Span} (ha : DerivesN P depth q a) :
    a.denAt P.sorts.interp ⊆ searchPairs nm P events := by
  apply (show a.denAt P.sorts.interp ⊆ Answer.pairs P.sorts.interp (Naive.round P depth q).1 from ?_).trans
    (by simpa using h.covers depth hdepth)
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
    (do let state ← search.Search.new session query; runSearch state fuel)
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
  exact ⟨depth + 1, fun h => h.completes depth (Nat.lt_succ_self _) (by simpa using hclosed)⟩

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
      (do let state ← search.Search.new session query; runSearch state fuel) ⦃ SearchCompleted ⦄ := by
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
      (do let state ← search.Search.new session query; runSearch state fuel)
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
