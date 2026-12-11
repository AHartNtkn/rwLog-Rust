import RwLogVerified.ContextCompare.Step

open Aeneas Aeneas.Std Result rwlog_core RwLog

namespace RwLogVerified.ContextCompare

open RwLogVerified.ContextGrammar (Symbols)
open ContextIndex (WordAt)

/-- A shared descriptor skips its entire common span in one native step
without invoking either grammar-row lookup. -/
theorem step_shared (state : State) (hne : state.left.path.length ≠ 0#u64)
    (hRoot : state.left_front.root = state.right_front.root)
    (hStart : state.left_front.start = state.right_front.start) :
    context_compare.step state =
      context_compare.consume state (if state.left_front.length < state.right_front.length
        then state.left_front.length else state.right_front.length) := by
  rw [context_compare.step, ite_eq_right hne, ite_eq_left hRoot, ite_eq_left hStart]
  split <;> simp

theorem shared_skip_spec (names : Symbols) (words : List (List Sym)) (state : State)
    (left right : List Sym) (hState : StateAt names words state left right)
    (hne : state.left.path.length ≠ 0#u64)
    (hRoot : state.left_front.root = state.right_front.root)
    (hStart : state.left_front.start = state.right_front.start) :
    context_compare.step state ⦃ out =>
      ∃ next, out = .Pending next ∧ next.index = state.index ∧
        next.left.leaf = state.left.leaf ∧ next.right.leaf = state.right.leaf ∧
        WordAt words next.left.path =
          some (left.drop (min state.left_front.length.val state.right_front.length.val)) ∧
        WordAt words next.right.path =
          some (right.drop (min state.left_front.length.val state.right_front.length.val)) ⦄ := by
  rw [step_shared state hne hRoot hStart]
  split
  · have hn : state.left_front.length.val ≤ state.right_front.length.val := by scalar_tac
    rw [Nat.min_eq_left hn]
    refine WP.spec_mono
      (consume_suffix_spec names words state left right _ hState hState.leftFront.bound) ?_
    rintro _ ⟨next, rfl, hi, hl, hr, hNext⟩
    exact ⟨next, rfl, hi, hl, hr, hNext.leftWord, hNext.rightWord⟩
  · have hn : state.right_front.length.val ≤ state.left_front.length.val := by scalar_tac
    rw [Nat.min_eq_right hn]
    refine WP.spec_mono
      (consume_suffix_spec names words state left right _ hState (hn.trans hState.leftFront.bound)) ?_
    rintro _ ⟨next, rfl, hi, hl, hr, hNext⟩
    exact ⟨next, rfl, hi, hl, hr, hNext.leftWord, hNext.rightWord⟩

end RwLogVerified.ContextCompare
