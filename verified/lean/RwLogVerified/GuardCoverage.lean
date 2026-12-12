import RwLogVerified.Rows

open Aeneas Aeneas.Std Result RwLog rwlog_certificate

namespace RwLogVerified.GuardCoverage

open Images (ArenaAt Node substitution)
open Rows (RowAt decode)

/-- Each result occurrence names a premise guard whose checked forward link
points to exactly that result occurrence. -/
def CoverageAt (left right : Slice rows.GuardImage) (backlinks : Slice rows.GuardBacklink)
    (index : Nat) : Prop :=
  ∃ backlink link, backlinks.val[index]? = some backlink ∧
    (if backlink.right then right else left).val[backlink.premise_guard.val]? = some link ∧
    link.result_guard.val = index

private theorem coverage_loop_spec (left right : Slice rows.GuardImage)
    (backlinks : Slice rows.GuardBacklink) :
    rows.check_guard_coverage_loop left right backlinks 0#usize ⦃ accepted => accepted = true →
      ∀ index < backlinks.val.length, CoverageAt left right backlinks index ⦄ := by
  unfold rows.check_guard_coverage_loop
  apply loop.spec_decr_nat (fun i : Usize => backlinks.val.length - i.val)
    (fun i => i.val ≤ backlinks.val.length ∧ ∀ j < i.val, CoverageAt left right backlinks j)
  · intro i ⟨bounded, earlier⟩
    unfold rows.check_guard_coverage_loop.body
    dsimp only
    split
    · have inside : i.val < backlinks.val.length := by scalar_tac
      have read : Slice.index_usize backlinks i ⦃ backlink =>
          backlinks.val[i.val]? = some backlink ⦄ := by
        apply WP.spec_mono (Slice.index_usize_spec backlinks i inside)
        intro label registered
        exact List.getElem?_eq_some_iff.mpr ⟨inside, registered.symm⟩
      refine WP.spec_bind read fun backlink found => ?_
      have selected : (if backlink.right then ok right else ok left) =
          .ok (if backlink.right then right else left) := by cases backlink.right <;> rfl
      rw [selected, Std.bind_ok]
      have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice rows.GuardImage)
          (if backlink.right then right else left) backlink.premise_guard =
          .ok (if backlink.right then right else left).val[backlink.premise_guard.val]? := rfl
      rw [get, Std.bind_ok]
      cases foundPremise : (if backlink.right then right else left).val[backlink.premise_guard.val]? with
      | none => simp [WP.spec_ok]
      | some link =>
        by_cases same : link.result_guard = i
        · simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false]
          step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, advanced⟩
          refine ⟨by omega, ?_, by omega⟩
          intro j beforeNext
          by_cases old : j < i.val
          · exact earlier j old
          · have equal : j = i.val := by omega
            subst j
            exact ⟨backlink, link, found, foundPremise, congrArg (fun x : Usize => x.val) same⟩
        · simp [same, WP.spec_ok]
    · have last : i.val = backlinks.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [last] using earlier)
  · exact ⟨by simp, by simp⟩

/-- Successful stock Rust checking covers every guard in the result. -/
theorem check_guard_coverage_spec (result : rows.Span) (left right : Slice rows.GuardImage)
    (backlinks : Slice rows.GuardBacklink) :
    rows.check_guard_coverage result left right backlinks ⦃ accepted => accepted = true →
      ∀ index < result.guards.val.length, CoverageAt left right backlinks index ⦄ := by
  unfold rows.check_guard_coverage
  by_cases same : backlinks.len = result.guards.len
  · simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false]
    have count : backlinks.val.length = result.guards.val.length := by
      simpa only [Slice.len_val] using congrArg (fun x : Usize => x.val) same
    rw [← count]
    exact coverage_loop_spec left right backlinks
  · simp [same, WP.spec_ok]

/-- The result contains exactly the images of the premise guards. Repeated
guards may share a result occurrence. -/
def ExactGuards (left right result : RwLog.Span) (leftSub rightSub : Nat → Pat) : Prop :=
  ∀ guard : Pat, guard ∈ result.c ↔
    guard ∈ (left.c.map (fun g => g.bind leftSub) ++ right.c.map (fun g => g.bind rightSub))

theorem ExactGuards.holds_iff {left right result : RwLog.Span} {leftSub rightSub : Nat → Pat}
    (exactGuards : ExactGuards left right result leftSub rightSub) (M : Interp) (values : Nat → GTerm) :
    (∀ guard ∈ result.c, guard.bind values ∈ M) ↔
      (∀ guard ∈ left.c, guard.bind (fun slot => (leftSub slot).bind values) ∈ M) ∧
      (∀ guard ∈ right.c, guard.bind (fun slot => (rightSub slot).bind values) ∈ M) := by
  constructor
  · intro holds
    constructor
    · intro guard present
      have member := (exactGuards (guard.bind leftSub)).mpr
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨guard, present, rfl⟩)))
      simpa only [Term.bind_bind] using holds _ member
    · intro guard present
      have member := (exactGuards (guard.bind rightSub)).mpr
        (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨guard, present, rfl⟩)))
      simpa only [Term.bind_bind] using holds _ member
  · rintro ⟨leftHolds, rightHolds⟩ guard present
    rcases List.mem_append.mp ((exactGuards guard).mp present) with member | member
    · obtain ⟨left, found, rfl⟩ := List.mem_map.mp member
      simpa only [Term.bind_bind] using leftHolds left found
    · obtain ⟨right, found, rfl⟩ := List.mem_map.mp member
      simpa only [Term.bind_bind] using rightHolds right found

private theorem exact_guards {term : Usize → Pat} {left right result leftOutput rightOutput : rows.Span}
    {lw rw : rows.RowImages} {backlinks : Slice rows.GuardBacklink}
    (leftStore : leftOutput.guards = result.guards) (rightStore : rightOutput.guards = result.guards)
    (leftAt : RowAt term left leftOutput lw) (rightAt : RowAt term right rightOutput rw)
    (covered : ∀ index < result.guards.val.length, CoverageAt lw.guards rw.guards backlinks index) :
    ExactGuards (decode term left) (decode term right) (decode term result)
      (substitution lw.slots term) (substitution rw.slots term) := by
  have origin {premise output : rows.Span} {witness : rows.RowImages}
      (store : output.guards = result.guards) (checked : RowAt term premise output witness)
      {index : Nat} {id : Usize} (recorded : result.guards.val[index]? = some id)
      (backlink : rows.GuardBacklink) (link : rows.GuardImage)
      (linkAt : witness.guards.val[backlink.premise_guard.val]? = some link)
      (points : link.result_guard.val = index) :
      term id ∈ (decode term premise).c.map (fun guard => guard.bind (substitution witness.slots term)) := by
    obtain ⟨source, target, read, found, image⟩ := checked.guardAt _ link linkAt
    rw [store, points] at found
    have same := Option.some.inj (found.symm.trans recorded)
    subst target
    exact List.mem_map.mpr ⟨term source, List.mem_map.mpr ⟨source, List.mem_of_getElem? read, rfl⟩, image.symm⟩
  have retained {premise output : rows.Span} {witness : rows.RowImages}
      (store : output.guards = result.guards) (checked : RowAt term premise output witness)
      {guard : Pat}
      (image : guard ∈ (decode term premise).c.map (fun g => g.bind (substitution witness.slots term))) :
      guard ∈ (decode term result).c := by
    obtain ⟨template, member, rfl⟩ := List.mem_map.mp image
    obtain ⟨source, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨target, found, same⟩ := checked.guards source present
    exact List.mem_map.mpr ⟨target, store ▸ found, same⟩
  intro guard
  constructor
  · intro member
    obtain ⟨id, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨index, recorded⟩ := List.mem_iff_getElem?.mp present
    obtain ⟨backlink, link, _, linkAt, points⟩ := covered index (List.getElem?_eq_some_iff.mp recorded).1
    cases side : backlink.right with
    | false =>
      exact List.mem_append.mpr (.inl (origin leftStore leftAt recorded backlink link (by simpa [side] using linkAt) points))
    | true =>
      exact List.mem_append.mpr (.inr (origin rightStore rightAt recorded backlink link (by simpa [side] using linkAt) points))
  · intro member
    rcases List.mem_append.mp member with found | found
    · exact retained leftStore leftAt found
    · exact retained rightStore rightAt found

/-- The actual native intersection check establishes both row instantiations.
Accepted native backlinks give the exact guard set of their common result. -/
theorem intersection_coverage_spec (nodes : Slice Node) (left right result : rows.Span)
    (lw rw : rows.RowImages) (backlinks : Slice rows.GuardBacklink)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : ArenaAt nodes spell term)
    (accepted : rows.check_intersection nodes left right result lw rw = .ok true) :
    rows.check_guard_coverage result lw.guards rw.guards backlinks ⦃ covered => covered = true →
      RowAt term left result lw ∧ RowAt term right result rw ∧
      ExactGuards (decode term left) (decode term right) (decode term result)
        (substitution lw.slots term) (substitution rw.slots term) ⦄ := by
  have verified := Rows.check_intersection_rows nodes left right result lw rw arena
  rw [accepted, WP.spec_ok] at verified
  obtain ⟨leftAt, rightAt⟩ := verified rfl
  exact WP.spec_mono (check_guard_coverage_spec result lw.guards rw.guards backlinks)
    fun _ coverage yes => ⟨leftAt, rightAt, exact_guards rfl rfl leftAt rightAt (coverage yes)⟩

/-- For composition the two independently scoped row instances share the same
checked middle term, and the accepted backlinks cover the combined guards. -/
theorem composition_coverage_spec (nodes : Slice Node) (left right result : rows.Span) (middle : Usize)
    (lw rw : rows.RowImages) (backlinks : Slice rows.GuardBacklink)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : ArenaAt nodes spell term)
    (accepted : rows.check_composition nodes left right result middle lw rw = .ok true) :
    rows.check_guard_coverage result lw.guards rw.guards backlinks ⦃ covered => covered = true →
      RowAt term left {result with right := middle} lw ∧ RowAt term right {result with left := middle} rw ∧
      ExactGuards (decode term left) (decode term right) (decode term result)
        (substitution lw.slots term) (substitution rw.slots term) ⦄ := by
  have verified := Rows.check_composition_rows nodes left right result middle lw rw arena
  rw [accepted, WP.spec_ok] at verified
  obtain ⟨leftAt, rightAt⟩ := verified rfl
  exact WP.spec_mono (check_guard_coverage_spec result lw.guards rw.guards backlinks)
    fun _ coverage yes => ⟨leftAt, rightAt, exact_guards (result := result)
      (leftOutput := {result with right := middle}) (rightOutput := {result with left := middle})
      rfl rfl leftAt rightAt (coverage yes)⟩

end RwLogVerified.GuardCoverage
