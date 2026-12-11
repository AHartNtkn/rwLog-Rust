import RwLogVerified.SortDecision

/-!
# Ordered sort-table comparison for revision reuse

The comparator checks the native order of declarations, cases, child
requirements, and exclusions. Equality preserves the interpretation of both
snapshots under the shared symbol encoding.
-/

open Aeneas Aeneas.Std Result ControlFlow
open alloc.vec rwlog_core RwLog

namespace RwLogVerified.RevisionReuse

private def CompareStep {α : Type} (left right : List α) (cursor : Usize) : ControlFlow Usize Bool → Prop
  | .cont next => cursor.val < left.length ∧ next.val = cursor.val + 1 ∧
      left[cursor.val]? = right[cursor.val]?
  | .done b => b = true ↔ left.drop cursor.val = right.drop cursor.val

private theorem done_mismatch {α : Type} {left right : List α} {cursor : Usize}
    (hl : cursor.val < left.length) (hr : cursor.val < right.length)
    (hne : left[cursor.val]'hl ≠ right[cursor.val]'hr) : CompareStep left right cursor (.done false) := by
  simp only [CompareStep, Bool.false_eq_true, false_iff]
  intro he
  rw [List.drop_eq_getElem_cons hl, List.drop_eq_getElem_cons hr] at he
  exact hne (List.cons.inj he).1

private theorem done_at_end {α : Type} {left right : List α} {cursor : Usize}
    (hl : left.length ≤ cursor.val) (hr : right.length ≤ cursor.val) : CompareStep left right cursor (.done true) := by
  simp [CompareStep, List.drop_eq_nil_of_le hl, List.drop_eq_nil_of_le hr]

private theorem ordered_loop_spec {α : Type} (left right : List α) (cursor : Usize)
    (body : Usize → Result (ControlFlow Usize Bool)) (hlen : left.length = right.length)
    (hc : cursor.val ≤ left.length)
    (hbody : ∀ i, i.val ≤ left.length → body i ⦃ step => CompareStep left right i step ⦄) :
    loop body cursor ⦃ b => b = true ↔ left.drop cursor.val = right.drop cursor.val ⦄ := by
  apply loop.spec_decr_nat (fun i : Usize => left.length - i.val)
    (fun i => i.val ≤ left.length ∧ (left.drop i.val = right.drop i.val ↔
      left.drop cursor.val = right.drop cursor.val))
  · intro i ⟨hi, hp⟩
    refine WP.spec_mono (hbody i hi) ?_
    intro next hn
    cases next with
    | done b => exact hn.trans hp
    | cont index =>
      obtain ⟨hlt, hn, he⟩ := hn
      have hr : i.val < right.length := hlen ▸ hlt
      have hEq : left[i.val]'hlt = right[i.val]'hr := by
        simpa only [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem hr, Option.some.injEq] using he
      have hshift : left.drop i.val = right.drop i.val ↔ left.drop index.val = right.drop index.val := by
        rw [List.drop_eq_getElem_cons hlt, List.drop_eq_getElem_cons hr, List.cons.injEq, hn]
        exact ⟨And.right, fun h => ⟨hEq, h⟩⟩
      exact ⟨⟨by omega, hshift.symm.trans hp⟩, by omega⟩
  · exact ⟨hc, Iff.rfl⟩


private theorem case_eq_iff (left right : sort_decision.Case) :
    left = right ↔ left.constructor = right.constructor ∧ left.children.val = right.children.val := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hctor, hchildren⟩
    have he := Vec.ext _ _ hchildren
    cases left
    cases right
    simp only [sort_decision.Case.mk.injEq]
    exact ⟨hctor, he⟩

private theorem default_eq_iff (left right : sort_decision.DefaultCase) :
    left = right ↔ left.child_sort = right.child_sort ∧ left.excluded.val = right.excluded.val := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hchild, hexcluded⟩
    have he := Vec.ext _ _ hexcluded
    cases left
    cases right
    simp only [sort_decision.DefaultCase.mk.injEq]
    exact ⟨he, hchild⟩

private theorem declaration_eq_iff (left right : sort_decision.Declaration) :
    left = right ↔ left.name = right.name ∧ left.cases.val = right.cases.val ∧ left.default = right.default := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hname, hcases, hdefault⟩
    have he := Vec.ext _ _ hcases
    cases left
    cases right
    simp only [sort_decision.Declaration.mk.injEq]
    exact ⟨hname, he, hdefault⟩

/-- Structural native equality transfers to the source sort interpretation. -/
theorem sortsAt_eq_of_tables_eq {nm : Option Nat → Sym} {left right : Slice sort_decision.Declaration}
    {S T : Sorts} (hl : SortDecision.SortsAt nm left S) (hr : SortDecision.SortsAt nm right T)
    (he : left.val = right.val) : S = T := by
  unfold SortDecision.SortsAt at hl hr
  rw [he] at hl
  exact hl.symm.trans hr


private theorem ordered_scan_spec {α : Type} (left right : Slice α)
    (body : Usize → Result (ControlFlow Usize Bool))
    (hbody : left.val.length = right.val.length →
      ∀ i, i.val ≤ left.val.length → body i ⦃ step => CompareStep left.val right.val i step ⦄) :
    (if left.len != right.len then ok false else loop body 0#usize) ⦃ b => b = true ↔ left.val = right.val ⦄ := by
  split
  · have hne : left.val.length ≠ right.val.length := by scalar_tac
    rw [WP.spec_ok]
    exact ⟨fun h => Bool.noConfusion h, fun he => (hne (congrArg List.length he)).elim⟩
  · have hlen : left.val.length = right.val.length := by scalar_tac
    have hzero : (0#usize).val = 0 := by scalar_tac
    simpa only [hzero, List.drop_zero] using
      ordered_loop_spec left.val right.val 0#usize body hlen (by simp) (hbody hlen)

private theorem cont_equal {α : Type} {left right : List α} {index next : Usize} {a b : α}
    (hl : index.val < left.length) (hr : index.val < right.length)
    (ha : a = left[index.val]'hl) (hb : b = right[index.val]'hr) (he : a = b)
    (hnext : next.val = index.val + 1) : CompareStep left right index (.cont next) := by
  refine ⟨hl, hnext, ?_⟩
  rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr, ← ha, ← hb, he]

private theorem same_requirement_spec (left right : Option U32) :
    revision_reuse.same_requirement left right ⦃ same => same = true ↔ left = right ⦄ := by
  cases left <;> cases right <;> simp [revision_reuse.same_requirement, WP.spec_ok]

private theorem same_children_spec (left right : Slice (Option U32)) :
    revision_reuse.same_children left right ⦃ same => same = true ↔ left.val = right.val ⦄ := by
  unfold revision_reuse.same_children revision_reuse.same_children_loop
  apply ordered_scan_spec
  intro hlen index hbound
  unfold revision_reuse.same_children_loop.body
  dsimp only
  split
  · have hl : index.val < left.val.length := by scalar_tac
    have hr : index.val < right.val.length := hlen ▸ hl
    step with Slice.index_usize_spec left index hl as ⟨a, ha⟩
    step with Slice.index_usize_spec right index hr as ⟨b, hb⟩
    step with same_requirement_spec a b as ⟨same, hs⟩
    split
    · rename_i hEq
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
      exact cont_equal hl hr ha hb (hs.mp hEq) (by scalar_tac)
    · rename_i hNe
      rw [WP.spec_ok]
      exact done_mismatch hl hr (by rw [← ha, ← hb]; exact fun he => hNe (hs.mpr he))
  · rw [WP.spec_ok]
    exact done_at_end (by scalar_tac) (by scalar_tac)

private theorem same_cases_spec (left right : Slice sort_decision.Case) :
    revision_reuse.same_cases left right ⦃ same => same = true ↔ left.val = right.val ⦄ := by
  unfold revision_reuse.same_cases revision_reuse.same_cases_loop
  apply ordered_scan_spec
  intro hlen index hbound
  unfold revision_reuse.same_cases_loop.body
  dsimp only
  split
  · have hl : index.val < left.val.length := by scalar_tac
    have hr : index.val < right.val.length := hlen ▸ hl
    step with Slice.index_usize_spec left index hl as ⟨a, ha⟩
    step with Slice.index_usize_spec right index hr as ⟨b, hb⟩
    split
    · have hne : a.constructor ≠ b.constructor := by scalar_tac
      rw [WP.spec_ok]
      exact done_mismatch hl hr (by rw [← ha, ← hb]; exact fun e => hne ((case_eq_iff a b).mp e).1)
    · have hc : a.constructor = b.constructor := by scalar_tac
      step with same_children_spec a.children.deref b.children.deref as ⟨same, hs⟩
      simp only [Vec.deref, Slice.from_val] at hs
      split
      · rename_i hEq
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        exact cont_equal hl hr ha hb ((case_eq_iff a b).mpr ⟨hc, hs.mp hEq⟩) (by scalar_tac)
      · rename_i hNe
        rw [WP.spec_ok]
        exact done_mismatch hl hr (by rw [← ha, ← hb]; exact fun e => hNe (hs.mpr ((case_eq_iff a b).mp e).2))
  · rw [WP.spec_ok]
    exact done_at_end (by scalar_tac) (by scalar_tac)


private theorem same_exclusions_spec (left right : Slice (U32 × Usize)) :
    revision_reuse.same_exclusions left right ⦃ same => same = true ↔ left.val = right.val ⦄ := by
  unfold revision_reuse.same_exclusions revision_reuse.same_exclusions_loop
  apply ordered_scan_spec
  intro hlen index hbound
  unfold revision_reuse.same_exclusions_loop.body
  dsimp only
  split
  · have hl : index.val < left.val.length := by scalar_tac
    have hr : index.val < right.val.length := hlen ▸ hl
    step with Slice.index_usize_spec left index hl as ⟨p, hp⟩
    obtain ⟨a, arityA⟩ := p
    step with Slice.index_usize_spec right index hr as ⟨q, hq⟩
    obtain ⟨b, arityB⟩ := q
    change WP.spec (if a != b then ok (done false) else
      if arityA != arityB then ok (done false) else do
        let next ← index + 1#usize
        ok (cont next)) _
    split
    · have hne : a ≠ b := by scalar_tac
      rw [WP.spec_ok]
      exact done_mismatch hl hr (by rw [← hp, ← hq]; exact fun e => hne (congrArg Prod.fst e))
    · have hc : a = b := by scalar_tac
      split
      · have hne : arityA ≠ arityB := by scalar_tac
        rw [WP.spec_ok]
        exact done_mismatch hl hr (by rw [← hp, ← hq]; exact fun e => hne (congrArg Prod.snd e))
      · have ha : arityA = arityB := by scalar_tac
        step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hn⟩
        exact cont_equal hl hr hp hq (Prod.ext hc ha) (by scalar_tac)
  · rw [WP.spec_ok]
    exact done_at_end (by scalar_tac) (by scalar_tac)

private theorem same_default_spec (left right : Option sort_decision.DefaultCase) :
    revision_reuse.same_default left right ⦃ same => same = true ↔ left = right ⦄ := by
  cases left <;> cases right <;> simp only [revision_reuse.same_default.eq_def]
  all_goals try solve | simp [WP.spec_ok]
  case some.some a b =>
    step with same_requirement_spec a.child_sort b.child_sort as ⟨sameChild, hChild⟩
    split
    · rename_i he
      refine WP.spec_mono (same_exclusions_spec a.excluded.deref b.excluded.deref) ?_
      intro same hsame
      simp only [Vec.deref, Slice.from_val] at hsame
      rw [Option.some.injEq, default_eq_iff, ← hChild, he]
      simpa using hsame
    · rename_i hne
      rw [WP.spec_ok]
      exact ⟨fun h => Bool.noConfusion h, fun e => (hne (hChild.mpr ((default_eq_iff a b).mp (Option.some.inj e)).1)).elim⟩

/-- The native check accepts exactly structurally equal ordered tables,
including every child requirement, default rule, and exclusion key. -/
theorem same_sorts_spec (left right : Slice sort_decision.Declaration) :
    revision_reuse.same_sorts left right ⦃ same => same = true ↔ left.val = right.val ⦄ := by
  unfold revision_reuse.same_sorts revision_reuse.same_sorts_loop
  apply ordered_scan_spec
  intro hlen index hbound
  unfold revision_reuse.same_sorts_loop.body
  dsimp only
  split
  · have hl : index.val < left.val.length := by scalar_tac
    have hr : index.val < right.val.length := hlen ▸ hl
    step with Slice.index_usize_spec left index hl as ⟨a, ha⟩
    step with Slice.index_usize_spec right index hr as ⟨b, hb⟩
    split
    · have hne : a.name ≠ b.name := by scalar_tac
      rw [WP.spec_ok]
      exact done_mismatch hl hr (by rw [← ha, ← hb]; exact fun e => hne ((declaration_eq_iff a b).mp e).1)
    · have hn : a.name = b.name := by scalar_tac
      step with same_cases_spec a.cases.deref b.cases.deref as ⟨sameCases, hCases⟩
      simp only [Vec.deref, Slice.from_val] at hCases
      split
      · rename_i hsameCases
        step with same_default_spec a.default b.default as ⟨sameDefault, hDefault⟩
        split
        · rename_i hsameDefault
          step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨next, hnxt⟩
          exact cont_equal hl hr ha hb
            ((declaration_eq_iff a b).mpr ⟨hn, hCases.mp hsameCases, hDefault.mp hsameDefault⟩) (by scalar_tac)
        · rename_i hne
          rw [WP.spec_ok]
          exact done_mismatch hl hr (by
            rw [← ha, ← hb]
            exact fun e => hne (hDefault.mpr ((declaration_eq_iff a b).mp e).2.2))
      · rename_i hne
        rw [WP.spec_ok]
        exact done_mismatch hl hr (by
          rw [← ha, ← hb]
          exact fun e => hne (hCases.mpr ((declaration_eq_iff a b).mp e).2.1))
  · rw [WP.spec_ok]
    exact done_at_end (by scalar_tac) (by scalar_tac)

/-- A true structural check guarantees equality of the represented source
sorts used by both revisions. -/
theorem same_sorts_source_spec {nm : Option Nat → Sym} {left right : Slice sort_decision.Declaration}
    {S T : Sorts} (hl : SortDecision.SortsAt nm left S) (hr : SortDecision.SortsAt nm right T) :
    revision_reuse.same_sorts left right ⦃ same => same = true → S = T ⦄ := by
  refine WP.spec_mono (same_sorts_spec left right) ?_
  intro same hsame h
  exact sortsAt_eq_of_tables_eq hl hr (hsame.mp h)

end RwLogVerified.RevisionReuse
