import RwLog.Naive.Correct

/-!
# Ground-pair observations

A runtime can emit one reference span as several exact answer families.
Symbolic coverage requires a finite prefix covering the reference span in
its entirety.
-/

namespace RwLog

/-- Ground pairs denoted by the answers in a finite report. -/
def Answer.pairs {A : Type} [Answer A] (M : Interp) (answers : List A) : PRel :=
  ⋃ a ∈ answers, Answer.den M a

theorem mem_semAt_iff_derives {P : Program} {q : Rel} {p : GTerm × GTerm} (M : Interp) :
    p ∈ P.semAt M q ↔ ∃ s, Derives P q s ∧ p ∈ s.denAt M := by
  cases p
  simp only [ProgramOf.semAt_eq, sem_eq_derivable, Span.denAt_eq, GRel.at]
  constructor
  · rintro ⟨S, h, hS⟩
    obtain ⟨s, hs, hmem⟩ := mem_derivable.1 h
    exact ⟨s, hs, S, hmem, hS⟩
  · rintro ⟨s, hs, S, hmem, hS⟩
    exact ⟨S, mem_derivable.2 ⟨s, hs, hmem⟩, hS⟩

theorem mem_pairs_iff_derives {P : Program} {q : Rel} {p : GTerm × GTerm} :
    p ∈ P.pairs q ↔ ∃ s, Derives P q s ∧ p ∈ s.denAt P.sorts.interp :=
  mem_semAt_iff_derives P.sorts.interp

namespace Runtime

variable (R : Runtime)

/-- The relational observation through a finite number of runtime steps. -/
def emittedPairs (P : Program) (q : Rel) (n : Nat) : PRel :=
  Answer.pairs P.sorts.interp (R.emitted (R.init P q) n)

/-- The relational observation over the whole run. -/
def allEmittedPairs (P : Program) (q : Rel) : PRel :=
  ⋃ n, R.emittedPairs P q n

/-- Each derivable span is covered by a finite prefix of exact answers. -/
def CoversDerivable : Prop :=
  ∀ P q, P.WellFormed q → ∀ s, Derives P q s →
    ∃ n, s.denAt P.sorts.interp ⊆ R.emittedPairs P q n

theorem emittedPairs_subset (hs : R.Sound) {P : Program} {q : Rel} (hw : P.WellFormed q)
    (n : Nat) : R.emittedPairs P q n ⊆ P.pairs q := by
  intro p hp
  simp only [emittedPairs, Answer.pairs, Set.mem_iUnion] at hp
  obtain ⟨a, ha, hpa⟩ := hp
  exact hs P q hw n a ha hpa

theorem coversDerivable_of_complete (hc : R.Complete) : R.CoversDerivable := by
  intro P q hw s hd
  rcases hc P q hw s hd with hdead | ⟨n, a, ha, hcovers⟩
  · refine ⟨0, ?_⟩
    change s.denAt P.sorts.interp = ∅ at hdead
    rw [hdead]
    exact Set.empty_subset _
  · refine ⟨n, fun p hp => ?_⟩
    simp only [emittedPairs, Answer.pairs, Set.mem_iUnion]
    exact ⟨a, ha, hcovers hp⟩

theorem eventually_emits_pair (hc : R.CoversDerivable) {P : Program} {q : Rel}
    (hw : P.WellFormed q) {p : GTerm × GTerm} (hp : p ∈ P.pairs q) :
    ∃ n, p ∈ R.emittedPairs P q n := by
  obtain ⟨s, hd, hps⟩ := mem_pairs_iff_derives.1 hp
  obtain ⟨n, hcover⟩ := hc P q hw s hd
  exact ⟨n, hcover hps⟩

theorem allEmittedPairs_eq (hs : R.Sound) (hc : R.CoversDerivable) {P : Program} {q : Rel}
    (hw : P.WellFormed q) : R.allEmittedPairs P q = P.pairs q := by
  ext p
  simp only [allEmittedPairs, Set.mem_iUnion]
  exact ⟨fun ⟨n, hn⟩ => R.emittedPairs_subset hs hw n hn, R.eventually_emits_pair hc hw⟩

theorem emittedPairs_eq_of_halts (he : R.HonestExhaustion) {P : Program} {q : Rel}
    (hw : P.WellFormed q) {n : Nat} (hh : R.Halts (R.init P q) n) :
    R.emittedPairs P q n = P.pairs q :=
  (he P q hw n hh).symm

end Runtime

namespace Naive

theorem round_pairs_subset (P : Program) (q : Rel) (depth : Nat) :
    Answer.pairs P.sorts.interp (round P depth q).1 ⊆ P.pairs q := by
  intro p hp
  simp only [Answer.pairs, Set.mem_iUnion] at hp
  obtain ⟨s, hs, hps⟩ := hp
  exact mem_pairs_iff_derives.2 ⟨s, ((mem_round P depth q s).1 hs).derives, hps⟩

theorem closed_round_pairs {P : Program} {q : Rel} {depth : Nat}
    (hclosed : (round P depth q).2 = true) :
    Answer.pairs P.sorts.interp (round P depth q).1 = P.pairs q := by
  refine le_antisymm (round_pairs_subset P q depth) ?_
  intro p hp
  obtain ⟨s, hd, hps⟩ := mem_pairs_iff_derives.1 hp
  simp only [Answer.pairs, Set.mem_iUnion]
  exact ⟨s, (mem_round P depth q s).2 (derivesN_of_closed P depth q hclosed hd), hps⟩

private theorem derives_of_search_emitted (P : Program) (q : Rel) (n depth : Nat) {s : Span}
    (h : s ∈ runtime.emitted (.search P q depth) n) : Derives P q s := by
  induction n generalizing depth with
  | zero => simp [Runtime.emitted, Runtime.run] at h
  | succ n ih =>
    cases hc : (round P depth q).2 with
    | false =>
      have hs : s ∈ (round P depth q).1 ∨
          s ∈ runtime.emitted (.search P q (depth + 1)) n := by
        simpa only [Runtime.emitted, Runtime.run, step, hc, Bool.false_eq_true,
          ite_false, List.mem_append] using h
      exact hs.elim (fun hr => ((mem_round P depth q s).1 hr).derives) (ih (depth + 1))
    | true =>
      have hs : s ∈ (round P depth q).1 := by
        cases n <;> simpa [Runtime.emitted, Runtime.run, step, hc] using h
      exact ((mem_round P depth q s).1 hs).derives

theorem derives_of_runtime_emitted {P : Program} {q : Rel} {n : Nat} {s : Span}
    (h : s ∈ runtime.emitted (runtime.init P q) n) : Derives P q s :=
  derives_of_search_emitted P q n 0 h

theorem allEmittedPairs_eq_pairs {P : Program} {q : Rel} (hw : P.WellFormed q) :
    runtime.allEmittedPairs P q = P.pairs q :=
  runtime.allEmittedPairs_eq sound (runtime.coversDerivable_of_complete complete) hw

private theorem final_of_search {P : Program} {q : Rel} {answers : List Span}
    (n depth : Nat) (h : runtime.final (.search P q depth) n = some answers) :
    ∃ k, (round P k q).2 = true ∧ answers = (round P k q).1 := by
  induction n generalizing depth with
  | zero => simp [Runtime.final, Runtime.run] at h
  | succ n ih =>
    cases hc : (round P depth q).2 with
    | false =>
      apply ih (depth + 1)
      simpa only [Runtime.final, Runtime.run, step, hc, Bool.false_eq_true, ite_false] using h
    | true =>
      have h' : runtime.final (.finished (round P depth q).1) n = some answers := by
        simpa only [Runtime.final, Runtime.run, step, hc, ite_true] using h
      cases n with
      | zero => simp [Runtime.final, Runtime.run] at h'
      | succ n =>
        refine ⟨depth, hc, ?_⟩
        simpa [Runtime.final, Runtime.run, step, eq_comm] using h'

/-- The actual final report, as well as the cumulative emissions, denotes
the completed query relation. -/
theorem final_pairs_eq_pairs {P : Program} {q : Rel} {n : Nat} {answers : List Span}
    (h : runtime.final (runtime.init P q) n = some answers) :
    Answer.pairs P.sorts.interp answers = P.pairs q := by
  obtain ⟨_, hc, rfl⟩ := final_of_search n 0 h
  exact closed_round_pairs hc

/-- A finite termination witness identifies a depth whose round is closed.
The number of runtime steps also counts the distinct final-report event. -/
theorem terminates_iff_closedRound {P : Program} {q : Rel} :
    runtime.Terminates P q ↔ ∃ depth, (round P depth q).2 = true := by
  constructor
  · rintro ⟨n, hn⟩
    cases h : runtime.final (runtime.init P q) n with
    | none => simp [Runtime.Halts, h] at hn
    | some answers =>
      obtain ⟨depth, hclosed, _⟩ := final_of_search n 0 h
      exact ⟨depth, hclosed⟩
  · rintro ⟨depth, hclosed⟩
    exact terminates_of_closed hclosed

end Naive

namespace Runtime

/-- The optimized runtime covers each reference answer in a finite prefix. -/
theorem symbolicCoverage_of_coversDerivable (R : Runtime) (hc : R.CoversDerivable)
    {P : Program} {q : Rel} (hw : P.WellFormed q) {n : Nat} {s : Span}
    (h : s ∈ Naive.runtime.emitted (Naive.runtime.init P q) n) :
    ∃ k, s.denAt P.sorts.interp ⊆ R.emittedPairs P q k :=
  hc P q hw s (Naive.derives_of_runtime_emitted h)

end Runtime

end RwLog
