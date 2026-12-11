import RwLog.Optimized.ContextMatch
import RwLogVerified.ContextGrammar
import RwlogCore.Funs

/-! Refinement of the extracted one-hole periodic matcher. -/

open Aeneas Aeneas.Std Result
open rwlog_core RwLog

namespace RwLogVerified.ContextMatch

open Optimized.ContextGrammar (Period)
open ContextGrammar (Symbols decodePeriod decodeView decodeWindow decodeLeaf)

def decodeVar (v : term_view.ScopedVar) : Optimized.TermView.ScopedVar :=
  ⟨v.scope.val, v.slot.val⟩

private theorem shares_hole_spec (names : Symbols) (key : term_view.ScopedVar)
    (leaf : context_grammar.Leaf) :
    context_match.shares_hole key leaf ⦃ out =>
      out = true ↔ decodeLeaf names leaf = .variable (decodeVar key) ⦄ := by
  cases leaf with
  | Atom symbol => simp [context_match.shares_hole, decodeLeaf]
  | Variable rigid =>
    unfold context_match.shares_hole
    dsimp only
    split
    · rename_i hs
      have he : rigid.scope.val = key.scope.val := by scalar_tac
      simp only [WP.spec_ok, decide_eq_true_eq, decodeLeaf, decodeVar,
        Optimized.ContextGrammar.Leaf.variable.injEq, Optimized.TermView.ScopedVar.mk.injEq,
        he, true_and]
      constructor <;> intro hh <;> scalar_tac
    · rename_i hs
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, decodeLeaf, decodeVar,
        Optimized.ContextGrammar.Leaf.variable.injEq, Optimized.TermView.ScopedVar.mk.injEq]
      rintro ⟨he, _⟩
      apply hs
      scalar_tac

def OutcomeAt (names : Symbols) (p q : Period) (pattern target : context_grammar.View) (limit : Nat) :
    context_match.Outcome → Prop
  | .Unsupported => ¬ Optimized.ContextMatch.Supported (decodeView names p pattern) (decodeView names q target)
  | .NoMatch => Optimized.ContextMatch.Supported (decodeView names p pattern) (decodeView names q target) ∧
      ∀ σ, (decodeView names p pattern).denote.bind σ ≠ (decodeView names q target).denote
  | .ComparisonLimit =>
      Optimized.ContextMatch.Supported (decodeView names p pattern) (decodeView names q target) ∧
      pattern.path.length.val ≤ target.path.length.val ∧
      limit < Optimized.ContextGrammar.comparisonCount p q pattern.path.length.val
  | .EmptyPeriod => False
  | .Bound binding =>
      pattern.leaf = .Variable binding.variable ∧
      binding.value.leaf = target.leaf ∧
      (decodeWindow pattern.path).prefixResidual p q (decodeWindow target.path) =
        some (decodeWindow binding.value.path) ∧
      decodeVar binding.variable ∉ (decodeView names q binding.value).denote.vars ∧
      ∀ σ, (decodeView names p pattern).denote.bind σ = (decodeView names q target).denote ↔
        σ (decodeVar binding.variable) = (decodeView names q binding.value).denote

/-- The extracted matcher agrees with source instantiation on its accepted
    fragment. Refusal is separate from the exact no-instance outcome. -/
theorem match_periodic_spec {names : Symbols} (hn : Function.Injective names)
    (pattern_period target_period : Slice U32)
    (hp : 0 < pattern_period.val.length) (ht : 0 < target_period.val.length)
    (pattern target : context_grammar.View) (limit : U64) :
    context_match.match_periodic pattern_period pattern target_period target limit ⦃ out =>
      OutcomeAt names (decodePeriod names pattern_period hp) (decodePeriod names target_period ht)
        pattern target limit.val out ⦄ := by
  let p := decodePeriod names pattern_period hp
  let q := decodePeriod names target_period ht
  unfold context_match.match_periodic
  cases hleaf : pattern.leaf with
  | Atom symbol =>
    simp [OutcomeAt, Optimized.ContextMatch.Supported, decodeView, hleaf, decodeLeaf]
  | Variable key =>
    dsimp only
    have hv : (decodeView names p pattern).leaf = .variable (decodeVar key) := by
      simp [decodeView, hleaf, decodeLeaf, decodeVar]
    step with shares_hole_spec names key target.leaf as ⟨shared, hs⟩
    split
    · rename_i hy
      have hbad : (decodeView names q target).leaf = .variable (decodeVar key) := hs.mp hy
      rw [WP.spec_ok]
      change ¬ Optimized.ContextMatch.Supported (decodeView names p pattern) (decodeView names q target)
      simp [Optimized.ContextMatch.Supported, hv, hbad]
    · rename_i hnshare
      have hrigid : (decodeView names q target).leaf ≠ .variable (decodeVar key) :=
        mt hs.mpr hnshare
      have hsupported : Optimized.ContextMatch.Supported (decodeView names p pattern)
          (decodeView names q target) := ⟨decodeVar key, hv, hrigid⟩
      step with ContextGrammar.prefix_residual_spec hn pattern_period target_period hp ht
        pattern.path target limit as ⟨result, hr⟩
      cases result with
      | EmptyPeriod => exact False.elim hr
      | ComparisonLimit =>
        rw [WP.spec_ok]
        exact ⟨hsupported, hr⟩
      | NoMatch =>
        rw [WP.spec_ok]
        exact ⟨hsupported, Optimized.ContextMatch.no_match hv hr⟩
      | Match value =>
        rw [WP.spec_ok]
        have hl : (decodeView names q value).leaf = (decodeView names q target).leaf :=
          congrArg (decodeLeaf names) hr.2
        exact ⟨hleaf, hr.2, hr.1,
          Optimized.ContextMatch.preserve_rigid_leaf hrigid hl,
          Optimized.ContextMatch.matched_iff hv hr.1 rfl hl⟩

/-- For an otherwise supported pattern, an empty period is reported explicitly. -/
theorem match_periodic_empty_spec (names : Symbols) (pattern_period target_period : Slice U32)
    (h : pattern_period.val.length = 0 ∨ target_period.val.length = 0)
    (pattern target : context_grammar.View) (limit : U64) (key : term_view.ScopedVar)
    (hp : pattern.leaf = .Variable key)
    (hr : decodeLeaf names target.leaf ≠ .variable (decodeVar key)) :
    context_match.match_periodic pattern_period pattern target_period target limit ⦃ out =>
      out = .EmptyPeriod ⦄ := by
  unfold context_match.match_periodic
  rw [hp]
  dsimp only
  step with shares_hole_spec names key target.leaf as ⟨shared, hs⟩
  split
  · rename_i he
    exact False.elim (hr (hs.mp he))
  · step with ContextGrammar.prefix_residual_empty_spec pattern_period target_period h
      pattern.path target limit as ⟨out, he⟩
    subst out
    rw [WP.spec_ok]

end RwLogVerified.ContextMatch
