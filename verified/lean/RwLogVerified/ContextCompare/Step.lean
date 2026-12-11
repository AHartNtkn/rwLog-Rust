import RwLogVerified.ContextCompare.Front

open Aeneas Aeneas.Std Result rwlog_core RwLog

namespace RwLogVerified.ContextCompare

open RwLogVerified.ContextGrammar (Symbols)
open ContextIndex (WordAt Segment wordAt_parts wordAt_length SplitAt)

private theorem split_success {words : List (List Sym)} {view : ContextIndex.View}
    {word : List Sym} {count : U64} {out : core.result.Result context_index.Split context_index.NavigationError}
    (hw : WordAt words view.path = some word) (hn : count.val ≤ word.length)
    (h : SplitAt words view count out) :
    ∃ parts : context_index.Split, out = .Ok parts ∧ parts.suffix.leaf = view.leaf ∧
      WordAt words parts.suffix.path = some (word.drop count.val) := by
  cases out with
  | Ok parts =>
    obtain ⟨actual, hWord, _, _, _, hLeaf, _, hRest⟩ := h
    have he := Option.some.inj (hWord.symm.trans hw)
    subst actual
    exact ⟨parts, rfl, hLeaf, hRest⟩
  | Err problem =>
    cases problem with
    | InvalidView =>
      change WordAt words view.path = none at h
      rw [hw] at h
      contradiction
    | VisitLimit => exact False.elim h
    | OutsideView =>
      obtain ⟨actual, hWord, hOutside⟩ := h
      have he := Option.some.inj (hWord.symm.trans hw)
      subst actual
      omega

theorem consume_suffix_spec (names : Symbols) (words : List (List Sym)) (state : State)
    (left right : List Sym) (count : U64) (hState : StateAt names words state left right)
    (hCount : count.val ≤ left.length) :
    context_compare.consume state count ⦃ out =>
      ∃ next, out = .Pending next ∧ next.index = state.index ∧
        next.left.leaf = state.left.leaf ∧ next.right.leaf = state.right.leaf ∧
        StateAt names words next (left.drop count.val) (right.drop count.val) ⦄ := by
  unfold context_compare.consume
  step with ContextIndex.split_spec names state.index words state.left count hState.table as ⟨l, hl⟩
  obtain ⟨lp, rfl, hLeftLeaf, hLeft⟩ := split_success hState.leftWord hCount hl
  dsimp only
  step with ContextIndex.split_spec names state.index words state.right count hState.table as ⟨r, hr⟩
  obtain ⟨rp, rfl, hRightLeaf, hRight⟩ := split_success hState.rightWord (hState.sameLength ▸ hCount) hr
  dsimp only
  rw [WP.spec_ok]
  refine ⟨_, rfl, rfl, hLeftLeaf, hRightLeaf, ?_⟩
  exact ⟨hState.table, hLeft, hRight, by simp [hState.sameLength],
    by rw [hLeftLeaf, hRightLeaf, hState.sameLeaf], Leading.full hLeft, Leading.full hRight⟩

theorem consume_spec (names : Symbols) (words : List (List Sym)) (state : State)
    (left right : List Sym) (count : U64) (hState : StateAt names words state left right)
    (hCount : count.val ≤ left.length) (hTake : left.take count.val = right.take count.val) :
    context_compare.consume state count ⦃ out => StepAt names words state left right out ⦄ := by
  refine WP.spec_mono (consume_suffix_spec names words state left right count hState hCount) ?_
  rintro _ ⟨next, rfl, hi, hl, hr, hnext⟩
  exact ⟨hi, hl, hr, _, _, hnext, Cut.drop hTake⟩

private theorem same_anchor {words : List (List Sym)} {lp rp : Segment}
    {left right : List Sym} (hl : Leading words lp left) (hr : Leading words rp right)
    (hroot : lp.root = rp.root) (hstart : lp.start = rp.start)
    {n : Nat} (hL : n ≤ lp.length.val) (hR : n ≤ rp.length.val) :
    left.take n = right.take n := by
  obtain ⟨l, hLeft, _, hld⟩ := wordAt_parts hl.word
  obtain ⟨r, hRight, _, hrd⟩ := wordAt_parts hr.word
  rw [hroot, hRight] at hLeft
  have he := Option.some.inj hLeft
  subst l
  rw [hstart] at hld
  have ha := congrArg (List.take n) hld
  have hb := congrArg (List.take n) hrd
  simp only [List.take_take, Nat.min_eq_left hL] at ha
  simp only [List.take_take, Nat.min_eq_left hR] at hb
  exact ha.trans hb.symm

private theorem descend_left {names : Symbols} {words : List (List Sym)} {state : State}
    {left right : List Sym} {child : Segment}
    (h : StateAt names words state left right)
    (hc : Leading words child (left.take state.left_front.length.val)) :
    StepAt names words state left right (.Pending { state with left_front := child }) :=
  ⟨rfl, rfl, rfl, left, right,
    { h with leftFront := h.leftFront.trans h.leftFront.word hc }, Cut.refl left right⟩

private theorem descend_right {names : Symbols} {words : List (List Sym)} {state : State}
    {left right : List Sym} {child : Segment}
    (h : StateAt names words state left right)
    (hc : Leading words child (right.take state.right_front.length.val)) :
    StepAt names words state left right (.Pending { state with right_front := child }) :=
  ⟨rfl, rfl, rfl, left, right,
    { h with rightFront := h.rightFront.trans h.rightFront.word hc }, Cut.refl left right⟩

private theorem take_one {left right : List Sym} (h : left[0]? = right[0]?) :
    left.take 1 = right.take 1 := by
  cases left <;> cases right <;> simp_all

theorem step_spec (names : Symbols) (hNames : Function.Injective names)
    (words : List (List Sym)) (state : State) (left right : List Sym)
    (hState : StateAt names words state left right) :
    context_compare.step state ⦃ out => StepAt names words state left right out ⦄ := by
  unfold context_compare.step
  have hLeftLen := wordAt_length hState.leftWord
  split
  · have hz : left.length = 0 := by scalar_tac
    have hw : right.length = 0 := hState.sameLength.symm.trans hz
    rw [WP.spec_ok]
    exact ⟨rfl, (List.length_eq_zero_iff.mp hz).trans (List.length_eq_zero_iff.mp hw).symm⟩
  · have hp : 0 < left.length := by scalar_tac
    have hPosL := hState.leftFront.positive hp
    have hPosR := hState.rightFront.positive (hState.sameLength ▸ hp)
    split
    case' isTrue hroot =>
      split
      case' isTrue hstart =>
        have hShared (count : U64) (hl : count.val ≤ state.left_front.length.val)
            (hr : count.val ≤ state.right_front.length.val) :
            context_compare.consume state count ⦃ out => StepAt names words state left right out ⦄ :=
          consume_spec names words state left right count hState (hl.trans hState.leftFront.bound)
            (same_anchor hState.leftFront hState.rightFront hroot hstart hl hr)
        split <;> simp only [bind_ok]
        · exact hShared state.left_front.length le_rfl (by scalar_tac)
        · exact hShared state.right_front.length (by scalar_tac) le_rfl
    all_goals
      step with front_spec names state.index words state.left_front _ hState.table
        hState.leftFront.word hPosL as ⟨l, hl⟩
      step with front_spec names state.index words state.right_front _ hState.table
        hState.rightFront.word hPosR as ⟨r, hr⟩
      cases l with
      | Empty => exact False.elim hl
      | Symbol ls =>
        cases r with
        | Empty => exact False.elim hr
        | Branch rs =>
          dsimp only
          rw [WP.spec_ok]
          exact descend_right hState hr.2
        | Symbol rs =>
          change (left.take state.left_front.length.val)[0]? = some (names ls.val) at hl
          change (right.take state.right_front.length.val)[0]? = some (names rs.val) at hr
          rw [List.getElem?_take_of_lt hPosL] at hl
          rw [List.getElem?_take_of_lt hPosR] at hr
          dsimp only
          split
          · rename_i he
            have hTake : left.take 1 = right.take 1 := take_one (hl.trans (by simpa only [he] using hr.symm))
            exact consume_spec names words state left right 1#u64 hState hp hTake
          · rename_i hne
            rw [WP.spec_ok]
            refine ⟨rfl, fun he => ?_⟩
            rw [he, hr] at hl
            have hz := hNames (Option.some.inj hl)
            exact hne (by scalar_tac)
      | Branch ls =>
        cases r with
        | Empty => exact False.elim hr
        | Symbol rs =>
          dsimp only
          rw [WP.spec_ok]
          exact descend_left hState hl.2
        | Branch rs =>
          dsimp only
          split
          · rw [WP.spec_ok]
            exact descend_left hState hl.2
          · rw [WP.spec_ok]
            exact descend_right hState hr.2

end RwLogVerified.ContextCompare
