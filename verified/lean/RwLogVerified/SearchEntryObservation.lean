import RwLogVerified.SearchEntry

open Aeneas Aeneas.Std Result
open rwlog_core RwLog RwLog.Optimized

namespace RwLogVerified

open SourceValidation (DenseProgramAt)

variable {nm : Option Nat → Sym} {names : Nat → Name}

def CheckedPrefix.pairs (nm : Option Nat → Sym) (P : Program) : CheckedPrefix → PRel
  | .invalid _ => ∅
  | .events steps => searchPairs nm P steps

theorem CheckedPrefixCorrect.pairs_subset {P : Program} {q : Rel} {query : eval.Expr}
    {session : eval.Unfolding} {fuel : Nat} {observed : CheckedPrefix}
    (h : CheckedPrefixCorrect nm names P q query session fuel observed) :
    observed.pairs nm P ⊆ P.pairs q := by
  cases observed with
  | invalid _ => exact Set.empty_subset _
  | events _ => exact h.2.sound

theorem allCheckedPairs_eq_reference {P : Program} {q : Rel}
    {query : eval.Expr} {session : eval.Unfolding} (hw : P.WellFormed q)
    (prefixes : Nat → CheckedPrefix)
    (h : ∀ fuel, CheckedPrefixCorrect nm names P q query session fuel (prefixes fuel)) :
    (⋃ fuel, (prefixes fuel).pairs nm P) = EpochTrace.runtime.allEmittedPairs P q := by
  rw [EpochTrace.allEmittedPairs_eq_pairs hw]
  ext p
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨fuel, hp⟩
    exact CheckedPrefixCorrect.pairs_subset (h fuel) hp
  · intro hp
    obtain ⟨span, hspan, hmember⟩ := mem_pairs_iff_derives.mp hp
    obtain ⟨fuel, hcover⟩ := pinned_covers_derivable (nm := nm) hspan
    have hprefix := h fuel
    cases he : prefixes fuel with
    | invalid _ =>
      rw [he] at hprefix
      exact False.elim (hprefix.1 hw)
    | events events =>
      rw [he] at hprefix
      exact ⟨fuel, by simpa only [he, CheckedPrefix.pairs] using hcover hprefix.2 hmember⟩

/-- A completed checked run publishes an exact final report and its whole
emission prefix has the same denotation. -/
theorem checkedWordSearch_final_spec (hnm : Function.Injective nm) {P : Program} {q : Rel}
    (session : eval.Unfolding) (query : eval.Expr) (symbols : word_plan.WordSymbols)
    (pairCapacity : Usize) (fuel : Nat) (hs : UnfoldingAt nm names P session)
    (hd : DenseProgramAt nm names session.arena session.definitions.deref P)
    (hq : ExprAt nm names session.arena query q) (hw : P.WellFormed q)
    (hsym : WordPlan.SymbolsAt nm symbols) (hdepth : fuel ≤ Usize.max + 1)
    (hr : Room session.arena (checkedWordBudget (nm none) P q session.arena fuel)) :
    checkedWordSearch (nm none) P q session query symbols pairCapacity fuel ⦃ result =>
      ∃ events, result = .events events ∧
        searchPairs nm P events ⊆ P.pairs q ∧
        ∀ event ∈ events, event.isComplete →
          event.pairs nm P = searchPairs nm P events ∧
          searchPairs nm P events = EpochTrace.runtime.allEmittedPairs P q ⦄ := by
  refine WP.spec_mono (checkedWordSearch_wellFormed_spec hnm session query symbols pairCapacity
    fuel hs hd hq hw hsym hdepth hr) ?_
  rintro result ⟨events, rfl, hc⟩
  refine ⟨events, rfl, hc.sound, fun event hm hclosed => ?_⟩
  have he := hc.final_eq_emitted hm hclosed
  exact ⟨he, he.symm.trans ((hc.final_exact event hm hclosed).trans
    (EpochTrace.allEmittedPairs_eq_pairs hw).symm)⟩

end RwLogVerified
