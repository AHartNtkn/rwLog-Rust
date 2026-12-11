import RwLogVerified.SearchPolicy
import RwLogVerified.EpochRound
import RwLog.Optimized.EpochSymbolic

/-!
# Search with pinned reference completion

Open steps cover the current unfolding round and the historical normalized
round. A completed step may publish either evaluator's exact final relation.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core rwlog_core.search RwLog
open RwLog.Optimized

variable {nm : Option Nat → Sym} {names : Nat → Name}

def pinnedPolicy (nil : Sym) (P : Program) (q : Rel) : SearchPolicy P q where
  advance := search.Search.advance_pinned
  pairs depth := Answer.pairs P.sorts.interp (Naive.round P depth q).1 ∪
    Answer.pairs P.sorts.interp (EpochNormalize.roundSpans P q depth)
  closes depth := (Naive.round P depth q).2 = true ∨ EpochNormalize.roundFinal P q depth = true
  budget depth := roundBudget nil P depth q + epochRoundBudget nil P depth q
  pairs_sound depth := Set.union_subset (Naive.round_pairs_subset P q depth)
    (EpochTrace.roundPairs_subset (P := P) (q := q) depth)

theorem unfolding_evaluate_epoch_spec (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (depth : Usize) (q : Rel) (e : eval.Expr)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena e q)
    (hroom : Room session.arena (epochRoundBudget (nm none) P depth.val q)) :
    eval.Unfolding.evaluate_epoch session depth e ⦃ result next =>
      UnfoldingAt nm names P next ∧ next.definitions = session.definitions ∧
      next.memo = session.memo ∧ Extends session.arena next.arena ∧
      AnswersAt nm next.arena result.1 (EpochNormalize.roundSpans P q depth.val) ∧
      result.2 = EpochNormalize.roundFinal P q depth.val ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + epochRoundBudget (nm none) P depth.val q ⦄ := by
  rw [eval.Unfolding.evaluate_epoch]
  step with epoch_round_spec hnm session.arena session.definitions.deref P depth q e
    hs.arena hs.definitions hq hroom as ⟨result, next, hi, he, ha, hc, ht⟩
  exact ⟨⟨hi, hs.definitions.extends he, hs.memo.extends he⟩, he, ha, hc, ht⟩

private theorem answer_pairs_append (M : Interp) (xs ys : List Span) :
    Answer.pairs M (xs ++ ys) = Answer.pairs M xs ∪ Answer.pairs M ys := by
  ext p
  simp only [Answer.pairs, Set.mem_iUnion, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨a, ha | hb, hp⟩
    · exact Or.inl ⟨a, ha, hp⟩
    · exact Or.inr ⟨a, hb, hp⟩
  · rintro (⟨a, ha, hp⟩ | ⟨a, hb, hp⟩)
    · exact ⟨a, Or.inl ha, hp⟩
    · exact ⟨a, Or.inr hb, hp⟩

private theorem finish_pinned_spec {P : Program} {q : Rel} (state : search.Search)
    (session : eval.Unfolding) (answers : eval.Answers) (closed : Bool)
    (hs : SearchAt nm names P q state) (hnext : UnfoldingAt nm names P session)
    (hd : session.definitions = state.unfolding.definitions)
    (he : Extends state.unfolding.arena session.arena)
    (ht : session.arena.ticks.val ≤ state.unfolding.arena.ticks.val +
      (pinnedPolicy (nm none) P q).budget state.depth.val)
    (hsound : rustAnswerPairs nm session.arena P.sorts.interp answers ⊆ P.pairs q)
    (hcover : (pinnedPolicy (nm none) P q).pairs state.depth.val ⊆
      rustAnswerPairs nm session.arena P.sorts.interp answers)
    (hfinal : closed = true → rustAnswerPairs nm session.arena P.sorts.interp answers = P.pairs q)
    (hclosed : (pinnedPolicy (nm none) P q).closes state.depth.val → closed = true) :
    search.finish_round session state.query state.depth state.flags answers closed
      ⦃ PolicyStep nm names (pinnedPolicy (nm none) P q) state ⦄ := by
  refine WP.spec_mono (finish_round_transition_spec state session answers closed hs hnext hd he) ?_
  rintro event ⟨_, hu, ha, hc, hstatus⟩
  have hp : event.pairs nm P = rustAnswerPairs nm session.arena P.sorts.interp answers := by
    simp only [SearchStep.pairs, hu, ha]
  exact ⟨hp.symm ▸ hsound, hp.symm ▸ hcover, fun hr => hp.trans (hfinal (hc.mp hr)),
    fun hr => hc.mpr (hclosed hr), hu.symm ▸ ht, hstatus⟩

theorem search_advance_pinned_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (state : search.Search) (hs : SearchAt nm names P q state)
    (hroom : Room state.unfolding.arena ((pinnedPolicy (nm none) P q).budget state.depth.val)) :
    search.Search.advance_pinned state ⦃ PolicyStep nm names (pinnedPolicy (nm none) P q) state ⦄ := by
  rw [search.Search.advance_pinned]
  have hroomRound : Room state.unfolding.arena (roundBudget (nm none) P state.depth.val q) :=
    hroom.mono (Nat.le_add_right _ _)
  have hprimary := unfolding_evaluate_certified_observation hnm hnames state.unfolding P state.depth
    q state.query state.flags.deref hs.unfolding hs.query hroomRound
  have hraw := unfolding_evaluate_certified_represents_answers hnm hnames state.unfolding P state.depth
    q state.query state.flags.deref hs.unfolding hs.query hroomRound
  have hcloses : eval.Unfolding.evaluate_certified state.unfolding state.depth state.query state.flags.deref
      ⦃ result _ => (Naive.round P state.depth.val q).2 = true → result.2 = true ⦄ := by
    by_cases h : (Naive.round P state.depth.val q).2 = true
    · refine WP.spec_mono (unfolding_evaluate_certified_preserves_closed hnm hnames
        state.unfolding P state.depth q state.query state.flags.deref hs.unfolding hs.query hroomRound h) ?_
      rintro ⟨_, _⟩ hc _
      exact hc
    · refine WP.spec_mono hprimary ?_
      rintro ⟨_, _⟩ _ hc
      exact (h hc).elim
  step with WP.spec_and hprimary (WP.spec_and hraw hcloses)
    as ⟨answers, closed, afterRound, hround, hd, he, _, ht, hpairs, hsound, hfinal, spans, hspans, hdone⟩
  cases closed with
  | true =>
    simp only [ite_true]
    refine finish_pinned_spec state afterRound answers true hs hround hd he ?_ hsound ?_ hfinal (fun _ => rfl)
    · exact ht.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    · rw [hfinal rfl]
      exact (pinnedPolicy (nm none) P q).pairs_sound _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hroomEpoch : Room afterRound.arena (epochRoundBudget (nm none) P state.depth.val q) := by
      have ht' := hroom.next ht (Nat.le_add_right _ _)
      simpa only [pinnedPolicy, Nat.add_sub_cancel_left] using ht'
    step with unfolding_evaluate_epoch_spec hnm afterRound P state.depth q state.query hround
      (hs.query.extends he) hroomEpoch as ⟨pinned, final, afterEpoch, hnext, hdefs, _, hg, ha, hf, hcost⟩
    have hclosed : (pinnedPolicy (nm none) P q).closes state.depth.val → final = true := by
      rintro (h | h)
      · exact Bool.noConfusion (hdone h)
      · exact hf.trans h
    have htotal := hcost.trans (Nat.add_le_add_right ht _)
    rw [Nat.add_assoc] at htotal
    have hpinned := ha.pairs_eq P.sorts.interp
    cases final with
    | true =>
      simp only [ite_true, bind_ok]
      have heq := hpinned.trans (EpochTrace.roundPairs_eq_of_final hf.symm)
      refine finish_pinned_spec state afterEpoch pinned true hs hnext (hdefs.trans hd) (he.trans hg)
        htotal heq.le ?_ (fun _ => heq) hclosed
      rw [heq]
      exact (pinnedPolicy (nm none) P q).pairs_sound _
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hbefore := hpairs.symm.trans (hspans.pairs_eq P.sorts.interp)
      step with append_answers (hspans.extends hg) ha as ⟨report, hreport⟩
      have heq := hreport.pairs_eq P.sorts.interp
      rw [answer_pairs_append, ← hbefore] at heq
      refine finish_pinned_spec state afterEpoch report false hs hnext (hdefs.trans hd) (he.trans hg)
        htotal ?_ heq.ge (fun h => Bool.noConfusion h) hclosed
      exact heq.le.trans ((pinnedPolicy (nm none) P q).pairs_sound _)

abbrev PinnedPrefixCorrect (nm : Option Nat → Sym) (P : Program) (q : Rel) :=
  PolicyPrefixCorrect nm (pinnedPolicy (nm none) P q) 0

abbrev pinnedSearchBudget (nil : Sym) (P : Program) (q : Rel) :=
  (pinnedPolicy nil P q).prefixBudget 0

/-- A finite prefix taken from a new Rust cursor in pinned mode. -/
def startPinnedSearch (nil : Sym) (P : Program) (q : Rel) (session : eval.Unfolding)
    (query : eval.Expr) (fuel : Nat) : Result (List SearchStep) := do
  let state ← search.Search.new session query
  runPolicy (pinnedPolicy nil P q) state fuel

theorem startPinnedSearch_spec (hnm : Function.Injective nm) (hnames : Function.Injective names)
    {P : Program} {q : Rel} (session : eval.Unfolding) (query : eval.Expr) (fuel : Nat)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hdepth : fuel ≤ Usize.max + 1)
    (hroom : Room session.arena (pinnedSearchBudget (nm none) P q fuel)) :
    startPinnedSearch (nm none) P q session query fuel ⦃ PinnedPrefixCorrect nm P q fuel ⦄ := by
  rw [startPinnedSearch]
  step with search_new_spec hnames session P q query hs hq as ⟨state, hstate, hunfolding, _, hzero⟩
  have hr := runPolicy_spec (pinnedPolicy (nm none) P q)
    (search_advance_pinned_spec hnm hnames (P := P) (q := q))
    state fuel hstate (by simpa [hzero] using hdepth) (by simpa [hunfolding, hzero] using hroom)
  simpa only [hzero] using hr

/-- A termination witness of the pinned evaluator certifies that the Rust
search will finish within a sufficient representable prefix. -/
theorem startPinnedSearch_preserves_reference_completion (hnm : Function.Injective nm)
    (hnames : Function.Injective names) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena query q)
    (hn : Epoch1.Reference.Terminates (Epoch1.ofProgram P) (Epoch1.ofRel q)) :
    ∃ fuel, fuel ≤ Usize.max + 1 → Room session.arena (pinnedSearchBudget (nm none) P q fuel) →
      startPinnedSearch (nm none) P q session query fuel ⦃ SearchCompleted ⦄ := by
  obtain ⟨depth, hc⟩ := (EpochTrace.terminates_iff_finalRound (P := P) (q := q)).mp
    ((EpochTrace.terminates_iff_reference P q).mp hn)
  refine ⟨depth + 1, fun hdepth hroom => WP.spec_mono
    (startPinnedSearch_spec hnm hnames session query (depth + 1) hs hq hdepth hroom) ?_⟩
  intro events hp
  exact hp.completes depth (Nat.lt_succ_self _) (by simpa only [Nat.zero_add, pinnedPolicy] using Or.inr hc)

theorem pinned_covers_derivable {P : Program} {q : Rel} {a : Span} (ha : Derives P q a) :
    ∃ fuel, ∀ {events}, PinnedPrefixCorrect nm P q fuel events →
      a.denAt P.sorts.interp ⊆ searchPairs nm P events := by
  by_cases he : a.denAt P.sorts.interp = ∅
  · exact ⟨0, fun _ => he.symm ▸ Set.empty_subset _⟩
  · obtain ⟨depth, hd⟩ := ha.derivesN
    refine ⟨depth + 1, fun {events} h => ?_⟩
    have hcurrent : Answer.pairs P.sorts.interp (Naive.round P depth q).1 ⊆ searchPairs nm P events :=
      Set.subset_union_left.trans (by simpa only [Nat.zero_add, pinnedPolicy] using h.covers depth (Nat.lt_succ_self _))
    apply (show a.denAt P.sorts.interp ⊆ Answer.pairs P.sorts.interp (Naive.round P depth q).1 from ?_).trans hcurrent
    intro p hp
    simp only [Answer.pairs, Set.mem_iUnion]
    exact ⟨a, (Naive.mem_round P depth q a).2 hd, hp⟩

theorem pinned_covers_reference_emission {P : Program} {q : Rel} {n : Nat} {a : Span}
    (ha : a ∈ EpochTrace.runtime.emitted (EpochTrace.runtime.init P q) n) :
    ∃ fuel, ∀ {events}, PinnedPrefixCorrect nm P q fuel events →
      a.denAt P.sorts.interp ⊆ searchPairs nm P events := by
  obtain ⟨span, hd, he⟩ := EpochTrace.emitted_span_has_derivation ha
  obtain ⟨fuel, hf⟩ := pinned_covers_derivable (nm := nm) hd
  exact ⟨fuel, fun h => by simpa only [Span.denAt_eq, he] using hf h⟩

theorem pinned_covers_reference_derivation {P : Program} {q : Rel} {a : Span}
    (hd : Epoch1.Reference.Derives (Epoch1.ofProgram P) (Epoch1.ofRel q) (Epoch1.Span.ofSource a)) :
    ∃ fuel, ∀ {events}, PinnedPrefixCorrect nm P q fuel events →
      a.denAt P.sorts.interp ⊆ searchPairs nm P events :=
  pinned_covers_derivable (Epoch1.Reference.derives_ofRel_iff.mp hd)

theorem allPinnedPairs_eq_reference {P : Program} {q : Rel} (hw : P.WellFormed q)
    (prefixes : Nat → List SearchStep) (h : ∀ fuel, PinnedPrefixCorrect nm P q fuel (prefixes fuel)) :
    (⋃ fuel, searchPairs nm P (prefixes fuel)) = EpochTrace.runtime.allEmittedPairs P q := by
  rw [EpochTrace.allEmittedPairs_eq_pairs hw]
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨fuel, hp⟩
    exact (h fuel).sound hp
  · intro hp
    obtain ⟨a, hd, ha⟩ := mem_pairs_iff_derives.mp hp
    obtain ⟨fuel, hc⟩ := pinned_covers_derivable (nm := nm) hd
    exact ⟨fuel, hc (h fuel) ha⟩

end RwLogVerified
