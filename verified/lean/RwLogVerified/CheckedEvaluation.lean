import RwLogVerified.MemoObservation
import RwLogVerified.Productivity

/-!
# Checked empty-query completion

An accepted certificate establishes emptiness of the unrestricted query.
Consequently, reporting completion early still gives the exact finite-depth
pair observation. When the checker rejects the certificate, the evaluator
uses the ordinary memoized round.
-/

open Aeneas Aeneas.Std Result

namespace RwLogVerified

open rwlog_core RwLog

variable {nm : Option Nat → Sym} {names : Nat → Name}

/-- An accepted certificate completes without allocating any arena space.
The exact returned session is the caller's original session. -/
theorem unfolding_evaluate_certified_accepts (hnames : Function.Injective names)
    (session : eval.Unfolding) (P : Program) (depth : Usize)
    (q : Rel) (e : eval.Expr) (flags : Slice Bool)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena e q)
    (haccepted : productivity.certifies_empty session.definitions.deref flags e = ok true) :
    eval.Unfolding.evaluate_certified session depth e flags = ok ((eval.Answers.Nil, true), session) ∧
      P.pairs q = ∅ := by
  constructor
  · simp [eval.Unfolding.evaluate_certified, haccepted]
  · have h := certifies_empty_sound hnames hs.definitions hq flags
    rw [haccepted, WP.spec_ok] at h
    exact h rfl

/-- The optional productivity check can finish earlier but preserves the
completion of every closed reference round. -/
theorem unfolding_evaluate_certified_preserves_closed (hnm : Function.Injective nm)
    (hnames : Function.Injective names) (session : eval.Unfolding)
    (P : Program) (depth : Usize) (q : Rel) (e : eval.Expr) (flags : Slice Bool)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena e q)
    (hroom : Room session.arena (roundBudget (nm none) P depth.val q))
    (hclosed : (Naive.round P depth.val q).2 = true) :
    eval.Unfolding.evaluate_certified session depth e flags ⦃ result _ => result.2 = true ⦄ := by
  rw [eval.Unfolding.evaluate_certified]
  step with certifies_empty_sound hnames hs.definitions hq flags as ⟨checked, _⟩
  cases checked with
  | false =>
    rw [ite_eq_right (show (false : Bool) ≠ true by decide)]
    refine WP.spec_mono (unfolding_evaluate_spec hnm session P depth q e hs hq hroom) ?_
    rintro ⟨⟨_, closed⟩, _⟩ ⟨_, _, _, _, hc, _, _⟩
    exact hc.trans hclosed
  | true => simp [WP.spec_ok]

theorem unfolding_evaluate_certified_represents_answers (hnm : Function.Injective nm)
    (hnames : Function.Injective names) (session : eval.Unfolding)
    (P : Program) (depth : Usize) (q : Rel) (e : eval.Expr) (flags : Slice Bool)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena e q)
    (hroom : Room session.arena (roundBudget (nm none) P depth.val q)) :
    eval.Unfolding.evaluate_certified session depth e flags ⦃ result next =>
      ∃ spans, AnswersAt nm next.arena result.1 spans ⦄ := by
  rw [eval.Unfolding.evaluate_certified]
  step with certifies_empty_sound hnames hs.definitions hq flags as ⟨checked, _⟩
  cases checked with
  | false =>
    rw [ite_eq_right (show (false : Bool) ≠ true by decide)]
    refine WP.spec_mono (unfolding_evaluate_spec hnm session P depth q e hs hq hroom) ?_
    rintro ⟨⟨_, _⟩, _⟩ ⟨_, _, _, ha, _, _, _⟩
    exact ⟨_, ha⟩
  | true =>
    rw [ite_eq_left (show (true : Bool) = true by rfl), WP.spec_ok]
    exact ⟨[], .nil⟩

/-- The checked evaluator preserves the session invariant and the pair
observation of the requested depth. Its completion flag is honest even
when the checker establishes emptiness before the reference round closes. -/
theorem unfolding_evaluate_certified_observation (hnm : Function.Injective nm)
    (hnames : Function.Injective names) (session : eval.Unfolding)
    (P : Program) (depth : Usize) (q : Rel) (e : eval.Expr) (flags : Slice Bool)
    (hs : UnfoldingAt nm names P session) (hq : ExprAt nm names session.arena e q)
    (hroom : Room session.arena (roundBudget (nm none) P depth.val q)) :
    eval.Unfolding.evaluate_certified session depth e flags ⦃ result next =>
      let pairs := rustAnswerPairs nm next.arena P.sorts.interp result.1
      UnfoldingAt nm names P next ∧
      next.definitions = session.definitions ∧ Extends session.arena next.arena ∧
      MemoGrows session.definitions.val.length depth.val session.memo next.memo ∧
      next.arena.ticks.val ≤ session.arena.ticks.val + roundBudget (nm none) P depth.val q ∧
      pairs = Answer.pairs P.sorts.interp (Naive.round P depth.val q).1 ∧
      pairs ⊆ P.pairs q ∧
      (result.2 = true → pairs = P.pairs q) ⦄ := by
  rw [eval.Unfolding.evaluate_certified]
  step with certifies_empty_sound hnames hs.definitions hq flags as ⟨checked, hchecked⟩
  cases checked with
  | false =>
    rw [ite_eq_right (show (false : Bool) ≠ true by decide)]
    refine WP.spec_mono (unfolding_evaluate_spec hnm session P depth q e hs hq hroom) ?_
    rintro ⟨⟨answers, closed⟩, next⟩ ⟨hs', hd, he, ha, hc, hg, ht⟩
    have h : RoundObservation P q depth.val
        (rustAnswerPairs nm next.arena P.sorts.interp answers) closed :=
      ⟨ha.pairs_eq _, hc⟩
    exact ⟨hs', hd, he, hg, ht, h.pairs_eq, h.sound, h.honest_completion⟩
  | true =>
    rw [ite_eq_left (show (true : Bool) = true by rfl), WP.spec_ok]
    have hempty := hchecked rfl
    have hnil : AnswersAt nm session.arena .Nil [] := .nil
    have hraw : rustAnswerPairs nm session.arena P.sorts.interp .Nil = ∅ := by
      rw [hnil.pairs_eq]
      simp [Answer.pairs]
    have hround : Answer.pairs P.sorts.interp (Naive.round P depth.val q).1 = ∅ := by
      apply Set.Subset.antisymm ?_ (Set.empty_subset _)
      rw [← hempty]
      exact Naive.round_pairs_subset P q depth.val
    refine ⟨hs, rfl, Extends.refl _, .refl _, Nat.le_add_right _ _, ?_, ?_, ?_⟩
    · exact hraw.trans hround.symm
    · rw [hraw]
      exact Set.empty_subset _
    · intro _
      exact hraw.trans hempty.symm

end RwLogVerified
