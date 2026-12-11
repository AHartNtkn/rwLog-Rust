import RwLogVerified.ContextCompare.Step

open Aeneas Aeneas.Std Result ControlFlow rwlog_core RwLog

namespace RwLogVerified.ContextCompare

open RwLogVerified.ContextGrammar (Symbols decodeLeaf)
open ContextIndex (denote)

private structure Running (names : Symbols) (words : List (List Sym)) (original : State)
    (left right : List Sym) (allowance : Usize) (cursor : State × Usize) : Prop where
  room : cursor.2.val ≤ allowance.val
  outstanding : StepAt names words original left right (.Pending cursor.1)

theorem StepAt.resume {names : Symbols} {words : List (List Sym)} {original current : State}
    {left right l r : List Sym} {out : context_compare.Decision}
    (h : StepAt names words original left right (.Pending current))
    (hCut : Cut left right l r) (hNext : StepAt names words current l r out) :
    StepAt names words original left right out := by
  obtain ⟨hi, hl, hr, _, _, _, _⟩ := h
  cases out with
  | Pending next =>
    obtain ⟨hni, hnl, hnr, l', r', hState, hMore⟩ := hNext
    exact ⟨hni.trans hi, hnl.trans hl, hnr.trans hr, l', r', hState, hCut.trans hMore⟩
  | Equal stored => exact ⟨hNext.1.trans hi, hCut.eq_iff.mpr hNext.2⟩
  | Different stored => exact ⟨hNext.1.trans hi, fun he => hNext.2 (hCut.eq_iff.mp he)⟩
  | InvalidState stored => exact hNext

/-- Each native transition is charged once. A pause retains exactly the
unresolved pair after discarding a common prefix. -/
theorem advance_spec (names : Symbols) (hNames : Function.Injective names)
    (words : List (List Sym)) (state : State) (left right : List Sym) (allowance : Usize)
    (hState : StateAt names words state left right) :
    context_compare.advance state allowance ⦃ out => Advanced names words state left right allowance out ⦄ := by
  have hloop : context_compare.advance_loop state allowance 0#usize
      ⦃ out => Advanced names words state left right allowance ⟨out.1, out.2⟩ ⦄ := by
    unfold context_compare.advance_loop
    apply loop.spec_decr_nat (fun (p : State × Usize) => allowance.val - p.2.val)
      (Running names words state left right allowance)
    · rintro ⟨current, spent⟩ ⟨hRoom, hCurrent⟩
      unfold context_compare.advance_loop.body
      dsimp only at hRoom hCurrent ⊢
      split
      · have hSpend : spent.val < allowance.val := by scalar_tac
        step with Usize.add_spec (x := spent) (y := 1#usize) (by scalar_tac) as ⟨more, hMore⟩
        have hCopy := hCurrent
        obtain ⟨_, _, _, l, r, hActive, hCut⟩ := hCopy
        step with step_spec names hNames words current l r hActive as ⟨next, hNext⟩
        have hn : more.val ≤ allowance.val := by omega
        have hOutcome := StepAt.resume hCurrent hCut hNext
        cases next <;> dsimp only
        case Pending thenState =>
          rw [WP.spec_ok]
          refine ⟨⟨hn, hOutcome⟩, ?_⟩
          change allowance.val - more.val < allowance.val - spent.val
          omega
        case Equal index =>
          rw [WP.spec_ok]
          exact ⟨hn, by simp, hOutcome⟩
        case Different index =>
          rw [WP.spec_ok]
          exact ⟨hn, by simp, hOutcome⟩
        case InvalidState index => exact False.elim hOutcome
      · have he : spent = allowance := by scalar_tac
        rw [WP.spec_ok]
        exact ⟨hRoom, fun _ _ => he, hCurrent⟩
    · exact ⟨Nat.zero_le _, rfl, rfl, rfl, left, right, hState, Cut.refl left right⟩
  unfold context_compare.advance
  step with hloop as ⟨decision, spent, hReport⟩
  exact hReport

theorem source_eq_iff {names : Symbols} {words : List (List Sym)} {state : State} {left right : List Sym}
    (h : StateAt names words state left right) :
    denote names words state.left = denote names words state.right ↔ left = right := by
  simp only [denote, h.leftWord, h.rightWord, Option.map_some, Option.some.injEq, plug_leaf_iff,
    h.sameLeaf, and_true]

theorem source_outcome {names : Symbols} {words : List (List Sym)} {state : State}
    {left right : List Sym} {out : context_compare.Decision}
    (hState : StateAt names words state left right) (hOut : StepAt names words state left right out) :
    match out with
    | .Pending after => ∃ shared l r, left = shared ++ l ∧ right = shared ++ r ∧
        StateAt names words after l r ∧
        (denote names words state.left = denote names words state.right ↔
          denote names words after.left = denote names words after.right)
    | .Equal _ => denote names words state.left = denote names words state.right
    | .Different _ => denote names words state.left ≠ denote names words state.right
    | .InvalidState _ => False := by
  cases out with
  | Pending after =>
    obtain ⟨_, _, _, l, r, hAfter, hCut⟩ := hOut
    have he := (source_eq_iff hState).trans (hCut.eq_iff.trans (source_eq_iff hAfter).symm)
    obtain ⟨shared, hl, hr⟩ := hCut
    exact ⟨shared, l, r, hl, hr, hAfter, he⟩
  | Equal index => exact (source_eq_iff hState).mpr hOut.2
  | Different index => exact fun he => hOut.2 ((source_eq_iff hState).mp he)
  | InvalidState index => exact hOut

theorem prefix_eq_iff (pattern target : List Sym) :
    pattern = target.take pattern.length ↔ ∃ suffix, target = pattern ++ suffix := by
  constructor
  · intro h
    exact ⟨target.drop pattern.length, by
      conv_lhs => rw [← List.take_append_drop pattern.length target]
      rw [← h]⟩
  · rintro ⟨suffix, rfl⟩
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem prefix_outcome {names : Symbols} {words : List (List Sym)} {state : State}
    {pattern target : List Sym} {out : context_compare.Decision}
    (h : StepAt names words state pattern (target.take pattern.length) out) :
    match out with
    | .Equal _ => ∃ suffix, target = pattern ++ suffix
    | .Different _ => ¬ ∃ suffix, target = pattern ++ suffix
    | .Pending _ => True
    | .InvalidState _ => False := by
  cases out with
  | Equal index => exact (prefix_eq_iff pattern target).mp h.2
  | Different index => exact fun he => h.2 ((prefix_eq_iff pattern target).mpr he)
  | Pending next => trivial
  | InvalidState index => exact h

end RwLogVerified.ContextCompare
