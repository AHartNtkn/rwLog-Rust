import RwLogVerified.Search

/-!
# A common contract for depth-bounded search policies

Each policy connects the concrete step to the same immutable source query.
The reference rounds it promises to cover can differ between policies.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core rwlog_core.search RwLog

variable {nm : Option Nat → Sym} {names : Nat → Name}

structure SearchPolicy (P : Program) (q : Rel) where
  advance : search.Search → Result SearchStep
  pairs : Nat → PRel
  closes : Nat → Prop
  budget : Nat → Nat
  pairs_sound : ∀ depth, pairs depth ⊆ P.pairs q

structure PolicyStep (nm : Option Nat → Sym) (names : Nat → Name) {P : Program} {q : Rel}
    (policy : SearchPolicy P q) (state : search.Search) (event : SearchStep) : Prop where
  sound : event.pairs nm P ⊆ P.pairs q
  covered : policy.pairs state.depth.val ⊆ event.pairs nm P
  exact_report : event.isComplete → event.pairs nm P = P.pairs q
  completes : policy.closes state.depth.val → event.isComplete
  ticks : event.unfolding.arena.ticks.val ≤ state.unfolding.arena.ticks.val + policy.budget state.depth.val
  status : SearchStepStatus nm names P q state event

theorem PolicyStep.next_state {P : Program} {q : Rel} {policy : SearchPolicy P q}
    {state next : search.Search} {event : SearchStep} (h : PolicyStep nm names policy state event)
    (hnext : event.next = some next) :
    SearchAt nm names P q next ∧ next.depth.val = state.depth.val + 1 ∧
      next.unfolding.arena.ticks.val ≤ state.unfolding.arena.ticks.val + policy.budget state.depth.val := by
  cases event with
  | Emitted depth answers continuation =>
    simp only [SearchStep.next, Option.some.injEq] at hnext
    subst next
    exact ⟨h.status.1, h.status.2.2.2.1, h.ticks⟩
  | Complete depth answers session | DepthLimit depth answers session =>
    simp [SearchStep.next] at hnext

theorem PolicyStep.exhausted_depth {P : Program} {q : Rel} {policy : SearchPolicy P q}
    {state : search.Search} {event : SearchStep} (h : PolicyStep nm names policy state event)
    (hs : event.next = none) (hc : ¬ event.isComplete) : state.depth.val = Usize.max := by
  cases event with
  | Emitted depth answers continuation => simp [SearchStep.next] at hs
  | Complete depth answers session => exact (hc trivial).elim
  | DepthLimit depth answers session => exact h.status

def runPolicy {P : Program} {q : Rel} (policy : SearchPolicy P q)
    (state : search.Search) : Nat → Result (List SearchStep)
  | 0 => ok []
  | fuel + 1 => do
    let event ← policy.advance state
    match event.next with
    | none => ok [event]
    | some next => do
      let tail ← runPolicy policy next fuel
      ok (event :: tail)

def SearchPolicy.prefixBudget {P : Program} {q : Rel} (policy : SearchPolicy P q)
    (depth : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => policy.budget depth + policy.prefixBudget (depth + 1) fuel

def searchPairs (nm : Option Nat → Sym) (P : Program) (events : List SearchStep) : PRel :=
  ⋃ event ∈ events, event.pairs nm P

def SearchCompleted (events : List SearchStep) : Prop := ∃ event ∈ events, event.isComplete

theorem searchPairs_cons (nm : Option Nat → Sym) (P : Program) (event : SearchStep)
    (events : List SearchStep) :
    searchPairs nm P (event :: events) = event.pairs nm P ∪ searchPairs nm P events := by
  ext p
  simp only [searchPairs, Set.mem_iUnion, List.mem_cons, Set.mem_union]
  constructor
  · rintro ⟨other, rfl | h, hp⟩
    · exact Or.inl hp
    · exact Or.inr ⟨other, h, hp⟩
  · exact fun h => h.elim (fun hp => ⟨event, Or.inl rfl, hp⟩)
      (fun ⟨other, hm, hp⟩ => ⟨other, Or.inr hm, hp⟩)

theorem event_pairs_subset {P : Program} {events : List SearchStep} {event : SearchStep}
    (h : event ∈ events) : event.pairs nm P ⊆ searchPairs nm P events := by
  intro p hp
  simp only [searchPairs, Set.mem_iUnion]
  exact ⟨event, h, hp⟩

structure PolicyPrefixCorrect (nm : Option Nat → Sym) {P : Program} {q : Rel}
    (policy : SearchPolicy P q) (depth fuel : Nat) (events : List SearchStep) : Prop where
  sound : searchPairs nm P events ⊆ P.pairs q
  final_exact : ∀ event ∈ events, event.isComplete → event.pairs nm P = P.pairs q
  covers : ∀ k < fuel, policy.pairs (depth + k) ⊆ searchPairs nm P events
  completes : ∀ k < fuel, policy.closes (depth + k) → SearchCompleted events

theorem PolicyPrefixCorrect.final_eq_emitted {P : Program} {q : Rel} {policy : SearchPolicy P q}
    {depth fuel : Nat} {events : List SearchStep} (h : PolicyPrefixCorrect nm policy depth fuel events)
    {event : SearchStep} (hm : event ∈ events) (hc : event.isComplete) :
    event.pairs nm P = searchPairs nm P events := by
  apply Set.Subset.antisymm (event_pairs_subset hm)
  rw [h.final_exact event hm hc]
  exact h.sound

theorem runPolicy_spec {P : Program} {q : Rel} (policy : SearchPolicy P q)
    (hpolicy : ∀ state, SearchAt nm names P q state →
      Room state.unfolding.arena (policy.budget state.depth.val) →
      policy.advance state ⦃ PolicyStep nm names policy state ⦄)
    (state : search.Search) (fuel : Nat) (hs : SearchAt nm names P q state)
    (hdepth : state.depth.val + fuel ≤ Usize.max + 1)
    (hroom : Room state.unfolding.arena (policy.prefixBudget state.depth.val fuel)) :
    runPolicy policy state fuel ⦃ PolicyPrefixCorrect nm policy state.depth.val fuel ⦄ := by
  induction fuel generalizing state with
  | zero =>
    rw [runPolicy, WP.spec_ok]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [searchPairs]
    · simp
    · intro k hk; omega
    · intro k hk; omega
  | succ fuel ih =>
    rw [runPolicy]
    have hallow : Room state.unfolding.arena (policy.budget state.depth.val) :=
      hroom.mono (by simp [SearchPolicy.prefixBudget])
    step with hpolicy state hs hallow as ⟨event, hevent⟩
    cases hnext : event.next with
    | none =>
      rw [WP.spec_ok]
      have hsingle : searchPairs nm P [event] = event.pairs nm P := by
        rw [searchPairs_cons]
        simp [searchPairs]
      refine ⟨hsingle ▸ hevent.sound, ?_, ?_, ?_⟩
      · intro e hm hc
        obtain rfl := List.mem_singleton.mp hm
        exact hevent.exact_report hc
      · intro k hk
        rw [hsingle]
        by_cases hc : event.isComplete
        · rw [hevent.exact_report hc]
          exact policy.pairs_sound _
        · have hmax := hevent.exhausted_depth hnext hc
          have hk0 : k = 0 := by omega
          simpa only [hk0, Nat.add_zero] using hevent.covered
      · intro k hk hclosed
        refine ⟨event, by simp, ?_⟩
        by_contra hc
        have hmax := hevent.exhausted_depth hnext hc
        have hk0 : k = 0 := by omega
        exact hc (hevent.completes (by simpa only [hk0, Nat.add_zero] using hclosed))
    | some next =>
      obtain ⟨hn, hstep, hticks⟩ := hevent.next_state hnext
      have hremain : Room next.unfolding.arena (policy.prefixBudget next.depth.val fuel) := by
        rw [hstep]
        rw [SearchPolicy.prefixBudget] at hroom
        have h := hroom.next hticks (Nat.le_add_right _ _)
        simpa only [Nat.add_sub_cancel_left] using h
      step with ih next hn (by omega) hremain as ⟨tail, htail⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [searchPairs_cons]
        exact Set.union_subset hevent.sound htail.sound
      · intro e hm hc
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hevent.exact_report hc
        · exact htail.final_exact _ hm hc
      · intro k hk
        rw [searchPairs_cons]
        cases k with
        | zero => exact hevent.covered.trans Set.subset_union_left
        | succ k =>
          rw [show state.depth.val + (k + 1) = next.depth.val + k by omega]
          exact (htail.covers k (by omega)).trans Set.subset_union_right
      · intro k hk hclosed
        cases k with
        | zero => exact ⟨event, List.mem_cons_self, hevent.completes hclosed⟩
        | succ k =>
          rw [show state.depth.val + (k + 1) = next.depth.val + k by omega] at hclosed
          obtain ⟨e, hm, hc⟩ := htail.completes k (by omega) hclosed
          exact ⟨e, List.mem_cons_of_mem _ hm, hc⟩

end RwLogVerified
