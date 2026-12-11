import RwLogVerified.Memo
import RwLog.Optimized.Observation

/-!
# Ground-pair observations of memoized Rust rounds

The result is interpreted in the arena returned by Rust. Its interpretation
is determined by that arena and the symbol map.
-/

open Aeneas Aeneas.Std

namespace RwLogVerified

open rwlog_core RwLog

variable {nm : Option Nat → Sym} {names : Nat → Name}

theorem SpanAt.unique {nodes : List store.Node} {raw : span.Span} {a b : Span}
    (ha : SpanAt nm nodes raw a) (hb : SpanAt nm nodes raw b) : a = b := by
  have hl := ha.l.unique hb.l
  have hr := ha.r.unique hb.r
  have hc := encList_inj (nm none) (ha.c.unique hb.c)
  cases a
  cases b
  simp_all

theorem AnswersAt.unique {arena : store.Store} {raw : eval.Answers} {as₁ as₂ : List Span}
    (ha : AnswersAt nm arena raw as₁) (hb : AnswersAt nm arena raw as₂) : as₁ = as₂ := by
  induction ha generalizing as₂ with
  | nil =>
    cases hb
    rfl
  | cons h₁ _ ih =>
    cases hb with
    | cons h₂ ht => rw [h₁.unique h₂, ih ht]

/-- Ground pairs of the returned Rust answer list, read in its output arena. -/
def rustAnswerPairs (nm : Option Nat → Sym) (arena : store.Store) (M : Interp)
    (raw : eval.Answers) : PRel :=
  {p | ∃ spans, AnswersAt nm arena raw spans ∧ p ∈ Answer.pairs M spans}

theorem AnswersAt.pairs_eq {arena : store.Store} {raw : eval.Answers} {spans : List Span}
    (h : AnswersAt nm arena raw spans) (M : Interp) :
    rustAnswerPairs nm arena M raw = Answer.pairs M spans := by
  ext p
  constructor
  · rintro ⟨other, hother, hp⟩
    simpa only [hother.unique h] using hp
  · intro hp
    exact ⟨spans, h, hp⟩

/-- Arena growth preserves earlier published answers under their original
symbol map and interpretation. -/
theorem AnswersAt.pairs_eq_of_extends {arena arena' : store.Store} {raw : eval.Answers}
    {spans : List Span} (h : AnswersAt nm arena raw spans) (he : Extends arena arena')
    (M : Interp) : rustAnswerPairs nm arena' M raw = rustAnswerPairs nm arena M raw :=
  ((h.extends he).pairs_eq M).trans (h.pairs_eq M).symm

/-- The ground-pair observation of a depth-indexed Rust result agrees with
the reference round. A depth limit remains visible in the completion flag. -/
structure RoundObservation (P : Program) (q : Rel) (depth : Nat) (pairs : PRel)
    (closed : Bool) : Prop where
  pairs_eq : pairs = Answer.pairs P.sorts.interp (Naive.round P depth q).1
  closed_eq : closed = (Naive.round P depth q).2

namespace RoundObservation

variable {P : Program} {q : Rel} {depth : Nat} {pairs : PRel} {closed : Bool}

theorem sound (h : RoundObservation P q depth pairs closed) : pairs ⊆ P.pairs q := by
  rw [h.pairs_eq]
  exact Naive.round_pairs_subset P q depth

theorem honest_completion (h : RoundObservation P q depth pairs closed) (hc : closed = true) :
    pairs = P.pairs q := by
  rw [h.pairs_eq]
  exact Naive.closed_round_pairs (h.closed_eq.symm.trans hc)

theorem covers_derivation (h : RoundObservation P q depth pairs closed) {a : Span}
    (ha : DerivesN P depth q a) : a.denAt P.sorts.interp ⊆ pairs := by
  rw [h.pairs_eq]
  intro p hp
  simp only [Answer.pairs, Set.mem_iUnion]
  exact ⟨a, (Naive.mem_round P depth q a).2 ha, hp⟩

end RoundObservation

/-- The memoized Rust result has the reference round's ground pairs and
completion flag. -/
theorem memoized_round_observation (hnm : Function.Injective nm) (arena : store.Store)
    (defs : Slice eval.Expr) (P : Program) (depth : Usize) (q : Rel) (e : eval.Expr)
    (hi : Inv arena) (hP : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena e q)
    (hroom : Room arena (roundBudget (nm none) P depth.val q)) :
    eval.memoized_round arena defs depth e ⦃ result arena' =>
      RoundObservation P q depth.val
        (rustAnswerPairs nm arena' P.sorts.interp result.1) result.2 ⦄ := by
  refine WP.spec_mono (memoized_round_spec hnm arena defs P depth q e hi hP hq hroom) ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨_, _, ha, hc, _⟩
  exact ⟨ha.pairs_eq _, hc⟩

/-- The persistent unfolding interface gives the same observation and
keeps its invariant for the next query. -/
theorem unfolding_evaluate_observation (hnm : Function.Injective nm) (session : eval.Unfolding)
    (P : Program) (depth : Usize) (q : Rel) (e : eval.Expr)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena e q)
    (hroom : Room session.arena (roundBudget (nm none) P depth.val q)) :
    eval.Unfolding.evaluate session depth e ⦃ result next =>
      UnfoldingAt nm names P next ∧
      RoundObservation P q depth.val
        (rustAnswerPairs nm next.arena P.sorts.interp result.1) result.2 ⦄ := by
  refine WP.spec_mono (unfolding_evaluate_spec hnm session P depth q e hs hq hroom) ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨hs', _, _, ha, hc, _, _⟩
  exact ⟨hs', ha.pairs_eq _, hc⟩

/-- Once a reference span's finite derivation depth is reached, every
memoized Rust round at that depth or higher covers the entire span.
The concrete call requires a representable depth and sufficient arena
room for that round. -/
theorem memoized_round_covers_reference (hnm : Function.Injective nm) (arena : store.Store)
    (defs : Slice eval.Expr) (P : Program) (q : Rel) (e : eval.Expr)
    (hi : Inv arena) (hP : ProgramAt nm names arena defs P) (hq : ExprAt nm names arena e q)
    {n : Nat} {a : Span} (ha : a ∈ Naive.runtime.emitted (Naive.runtime.init P q) n) :
    ∃ threshold : Nat, ∀ (depth : Usize), threshold ≤ depth.val →
      Room arena (roundBudget (nm none) P depth.val q) →
      eval.memoized_round arena defs depth e ⦃ result arena' =>
        a.denAt P.sorts.interp ⊆ rustAnswerPairs nm arena' P.sorts.interp result.1 ⦄ := by
  obtain ⟨threshold, hd⟩ := (Naive.derives_of_runtime_emitted ha).derivesN
  refine ⟨threshold, fun depth hle hroom => ?_⟩
  refine WP.spec_mono (memoized_round_observation hnm arena defs P depth q e hi hP hq hroom) ?_
  rintro ⟨⟨_, _⟩, _⟩ h
  exact h.covers_derivation (hd.mono hle)

end RwLogVerified
