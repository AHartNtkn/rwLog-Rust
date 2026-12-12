import RwLogVerified.Images
import RwLog.Trusted.Semantics

open Aeneas Aeneas.Std Result RwLog rwlog_certificate

namespace RwLogVerified.Rows

open Images (Node ArenaAt substitution)

/-- Interpret a raw span through the same term arena used by its witness. -/
def decode (term : Usize → Pat) (row : rows.Span) : RwLog.Span :=
  ⟨term row.left, term row.right, row.guards.val.map term⟩

private theorem slice_get {α : Type} (xs : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) xs i =
      .ok xs.val[i.val]? := rfl

private theorem read_index {α : Type} (xs : Slice α) (i : Usize) (inside : i.val < xs.val.length) :
    Slice.index_usize xs i ⦃ item => xs.val[i.val]? = some item ⦄ :=
  WP.spec_mono (Slice.index_usize_spec xs i inside) (fun _ same =>
    List.getElem?_eq_some_iff.mpr ⟨inside, same.symm⟩)

private def ImageAt (images : Slice Image) (index template output : Usize) : Prop :=
  ∃ image, images.val[index.val]? = some image ∧ image.template = template ∧ image.output = output

private theorem matches_image_spec (images : Slice Image) (i source target : Usize) :
    rows.matches_image images i source target ⦃ accepted =>
      accepted = true → ImageAt images i source target ⦄ := by
  unfold rows.matches_image ImageAt
  simp only [slice_get, Std.bind_ok]
  cases read : images.val[i.val]? with
  | none => simp [WP.spec_ok]
  | some image =>
    by_cases same : image.template = source <;> simp [WP.spec_ok, same]

private def GuardAt (premise output : Slice Usize) (images : Slice Image)
    (links : Slice rows.GuardImage) (i : Nat) : Prop :=
  ∃ source link target, premise.val[i]? = some source ∧ links.val[i]? = some link ∧
    output.val[link.result_guard.val]? = some target ∧ ImageAt images link.image source target

private def GuardPrefix (premise output : Slice Usize) (images : Slice Image)
    (links : Slice rows.GuardImage) (endIndex : Nat) : Prop :=
  ∀ i < endIndex, GuardAt premise output images links i

private theorem guard_loop_spec (premise output : Slice Usize) (images : Slice Image)
    (links : Slice rows.GuardImage) (count : links.val.length = premise.val.length) :
    rows.check_row_loop premise output images links 0#usize ⦃ accepted =>
      accepted = true → GuardPrefix premise output images links premise.val.length ⦄ := by
  unfold rows.check_row_loop
  apply loop.spec_decr_nat (fun i : Usize => premise.val.length - i.val)
    (fun i => i.val ≤ premise.val.length ∧ GuardPrefix premise output images links i.val)
  · intro i ⟨bounded, earlier⟩
    unfold rows.check_row_loop.body
    dsimp only
    split
    · have inside : i.val < premise.val.length := by scalar_tac
      refine WP.spec_bind (read_index links i (count.symm ▸ inside)) fun link foundLink => ?_
      rw [slice_get, Std.bind_ok]
      cases foundTarget : output.val[link.result_guard.val]? with
      | none => simp [WP.spec_ok]
      | some target =>
        refine WP.spec_bind (read_index premise i inside) fun source foundSource => ?_
        refine WP.spec_bind (matches_image_spec images link.image source target) fun accepted established => ?_
        cases accepted with
        | false => simp [WP.spec_ok]
        | true =>
          simp only [ite_true]
          step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, advanced⟩
          refine ⟨by omega, ?_, by omega⟩
          intro j beforeNext
          by_cases earlierIndex : j < i.val
          · exact earlier j earlierIndex
          · have equal : j = i.val := by omega
            subst j
            exact ⟨source, link, target, foundSource, foundLink, foundTarget, established rfl⟩
    · have last : i.val = premise.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [last] using earlier)
  · exact ⟨by simp, by simp [GuardPrefix]⟩

/-- The exact checked effect of a row witness. A guard link identifies both the
premise and result occurrences and their symbolic substitution equality. -/
structure RowAt (term : Usize → Pat) (premise output : rows.Span) (witness : rows.RowImages) : Prop where
  left : term output.left = (term premise.left).bind (substitution witness.slots term)
  right : term output.right = (term premise.right).bind (substitution witness.slots term)
  guardCount : witness.guards.val.length = premise.guards.val.length
  guardAt : ∀ (i : Nat) (link : rows.GuardImage), witness.guards.val[i]? = some link →
    ∃ source target, premise.guards.val[i]? = some source ∧
      output.guards.val[link.result_guard.val]? = some target ∧
      term target = (term source).bind (substitution witness.slots term)
  support : ∀ source ∈ premise.left :: premise.right :: premise.guards.val,
    Images.Supports witness.images witness.slots term source

theorem RowAt.guards {term : Usize → Pat} {premise output : rows.Span} {witness : rows.RowImages}
    (checked : RowAt term premise output witness) (source : Usize) (present : source ∈ premise.guards.val) :
    ∃ target ∈ output.guards.val, term target = (term source).bind (substitution witness.slots term) := by
  obtain ⟨i, sourceAt⟩ := List.mem_iff_getElem?.mp present
  have inside := (List.getElem?_eq_some_iff.mp sourceAt).1
  have bounded : i < witness.guards.val.length := by rwa [checked.guardCount]
  obtain ⟨recorded, target, read, found, image⟩ := checked.guardAt i _ (List.getElem?_eq_getElem bounded)
  have same := Option.some.inj (read.symm.trans sourceAt)
  subst recorded
  exact ⟨target, List.mem_of_getElem? found, image⟩

theorem check_row_spec (nodes : Slice Node) (premise output : rows.Span) (witness : rows.RowImages)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : ArenaAt nodes spell term) :
    rows.check_row nodes premise output witness ⦃ accepted =>
      accepted = true → RowAt term premise output witness ⦄ := by
  unfold rows.check_row
  refine WP.spec_bind (Images.check_images_with_support nodes witness.slots witness.images arena) fun accepted checked => ?_
  cases accepted with
  | false => simp [WP.spec_ok]
  | true =>
    simp only [ite_true]
    refine WP.spec_bind (matches_image_spec witness.images witness.left premise.left output.left) fun left matchedLeft => ?_
    cases left with
    | false => simp [WP.spec_ok]
    | true =>
      simp only [ite_true]
      refine WP.spec_bind (matches_image_spec witness.images witness.right premise.right output.right) fun right matchedRight => ?_
      cases right with
      | false => simp [WP.spec_ok]
      | true =>
        simp only [ite_true]
        by_cases size : premise.guards.len = witness.guards.len
        · simp only [size, bne_self_eq_false, Bool.false_eq_true, ite_false]
          have count : witness.guards.val.length = premise.guards.val.length := by
            simpa only [Slice.len_val] using congrArg (fun length : Usize => length.val) size.symm
          refine WP.spec_mono (guard_loop_spec premise.guards output.guards witness.images witness.guards count) ?_
          have image (i source target : Usize) (atIndex : ImageAt witness.images i source target) :
              term target = (term source).bind (substitution witness.slots term) ∧
                Images.Supports witness.images witness.slots term source := by
            obtain ⟨raw, found, exactSource, exactOutput⟩ := atIndex
            rw [← exactSource, ← exactOutput]
            exact checked rfl i.val raw found
          intro _ linked yes
          have left := image _ _ _ (matchedLeft rfl)
          have right := image _ _ _ (matchedRight rfl)
          refine ⟨left.1, right.1, count, ?_, ?_⟩
          · intro i link observed
            have inside := (List.getElem?_eq_some_iff.mp observed).1
            rw [count] at inside
            obtain ⟨source, chosen, target, read, sameLink, foundTarget, checkedImage⟩ :=
              linked yes i inside
            have same := Option.some.inj (sameLink.symm.trans observed)
            subst chosen
            exact ⟨source, target, read, foundTarget, (image _ _ _ checkedImage).1⟩
          · intro source present
            simp only [List.mem_cons] at present
            rcases present with rfl | rfl | present
            · exact left.2
            · exact right.2
            · obtain ⟨i, sourceAt⟩ := List.mem_iff_getElem?.mp present
              obtain ⟨guard, _, _, read, _, _, checkedImage⟩ :=
                linked yes i (List.getElem?_eq_some_iff.mp sourceAt).1
              have same := Option.some.inj (read.symm.trans sourceAt)
              subst guard
              exact (image _ _ _ checkedImage).2
        · simp [size, WP.spec_ok]

private theorem decode_member {M : Interp} {term : Usize → Pat} {row : rows.Span} {pair : GTerm × GTerm} :
    pair ∈ (decode term row).denAt M ↔
      ∃ values : Nat → GTerm, pair.1 = (term row.left).bind values ∧
        pair.2 = (term row.right).bind values ∧ ∀ guard ∈ row.guards.val, (term guard).bind values ∈ M := by
  constructor
  · rintro ⟨values, left, right, holds⟩
    exact ⟨values, left, right, fun guard present => holds _ (List.mem_map.mpr ⟨guard, present, rfl⟩)⟩
  · rintro ⟨values, left, right, holds⟩
    refine ⟨values, left, right, ?_⟩
    intro guard present
    obtain ⟨id, member, rfl⟩ := List.mem_map.mp present
    exact holds id member

/-- Grounding an admitted row instance realizes the premise using the composed
substitution. Each required guard comes from the result's asserted store. -/
private theorem RowAt.realize {term : Usize → Pat} {premise output : rows.Span} {witness : rows.RowImages}
    (verified : RowAt term premise output witness) (M : Interp) (values : Nat → GTerm)
    (holds : ∀ guard ∈ output.guards.val, (term guard).bind values ∈ M) :
    ((term output.left).bind values, (term output.right).bind values) ∈ (decode term premise).denAt M := by
  apply decode_member.mpr
  refine ⟨fun slot => (substitution witness.slots term slot).bind values, ?_, ?_, ?_⟩
  · change (term output.left).bind values = _
    rw [verified.left, Term.bind_bind]
  · change (term output.right).bind values = _
    rw [verified.right, Term.bind_bind]
  · intro source present
    obtain ⟨target, found, exactImage⟩ := verified.guards source present
    simpa only [exactImage, Term.bind_bind] using holds target found

private theorem RowAt.included {term : Usize → Pat} {premise output : rows.Span} {witness : rows.RowImages}
    (verified : RowAt term premise output witness) (M : Interp) :
    (decode term output).denAt M ⊆ (decode term premise).denAt M := by
  rintro ⟨left, right⟩ member
  obtain ⟨values, exactLeft, exactRight, holds⟩ := decode_member.mp member
  change left = _ at exactLeft
  change right = _ at exactRight
  subst left right
  exact verified.realize M values holds

/-- Accepted native subsumption certifies inclusion in the general span. -/
theorem check_subsumption_spec (nodes : Slice Node) (general result : rows.Span) (witness : rows.RowImages)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : ArenaAt nodes spell term) (M : Interp) :
    rows.check_subsumption nodes general result witness ⦃ accepted => accepted = true →
      (decode term result).denAt M ⊆ (decode term general).denAt M ⦄ :=
  WP.spec_mono (check_row_spec nodes general result witness arena) fun _ verified yes => (verified yes).included M

private theorem checked_both (nodes : Slice Node) (left right leftOutput rightOutput : rows.Span)
    (leftWitness rightWitness : rows.RowImages)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : ArenaAt nodes spell term) :
    (Std.bind (rows.check_row nodes left leftOutput leftWitness) fun accepted =>
      if accepted then rows.check_row nodes right rightOutput rightWitness else .ok false) ⦃ accepted =>
      accepted = true → RowAt term left leftOutput leftWitness ∧ RowAt term right rightOutput rightWitness ⦄ := by
  refine WP.spec_bind (check_row_spec nodes left leftOutput leftWitness arena) fun accepted leftSound => ?_
  cases accepted with
  | false => simp [WP.spec_ok]
  | true =>
    simp only [ite_true]
    apply WP.spec_mono (check_row_spec nodes right rightOutput rightWitness arena)
    intro _ rightSound yes
    exact ⟨leftSound rfl, rightSound yes⟩

theorem check_intersection_rows (nodes : Slice Node) (left right result : rows.Span)
    (leftWitness rightWitness : rows.RowImages)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : ArenaAt nodes spell term) :
    rows.check_intersection nodes left right result leftWitness rightWitness ⦃ accepted => accepted = true →
      RowAt term left result leftWitness ∧ RowAt term right result rightWitness ⦄ :=
  checked_both nodes left right result result leftWitness rightWitness arena

theorem check_composition_rows (nodes : Slice Node) (left right result : rows.Span) (middle : Usize)
    (leftWitness rightWitness : rows.RowImages)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : ArenaAt nodes spell term) :
    rows.check_composition nodes left right result middle leftWitness rightWitness ⦃ accepted => accepted = true →
      RowAt term left {result with right := middle} leftWitness ∧
        RowAt term right {result with left := middle} rightWitness ⦄ :=
  checked_both nodes left right {result with right := middle} {result with left := middle}
    leftWitness rightWitness arena

/-- Both independently checked instances contain the same result endpoints. -/
theorem check_intersection_spec (nodes : Slice Node) (left right result : rows.Span)
    (leftWitness rightWitness : rows.RowImages)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : ArenaAt nodes spell term) (M : Interp) :
    rows.check_intersection nodes left right result leftWitness rightWitness ⦃ accepted => accepted = true →
      (decode term result).denAt M ⊆ (decode term left).denAt M ∩ (decode term right).denAt M ⦄ := by
  apply WP.spec_mono (check_intersection_rows nodes left right result leftWitness rightWitness arena)
  intro _ checked yes _ member
  obtain ⟨leftAt, rightAt⟩ := checked yes
  exact ⟨leftAt.included M member, rightAt.included M member⟩

/-- Independent substitutions realize the two premises at one shared ground
middle value, obtained from the result valuation. -/
theorem check_composition_spec (nodes : Slice Node) (left right result : rows.Span) (middle : Usize)
    (leftWitness rightWitness : rows.RowImages)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : ArenaAt nodes spell term) (M : Interp) :
    rows.check_composition nodes left right result middle leftWitness rightWitness ⦃ accepted => accepted = true →
      (decode term result).denAt M ⊆ PRel.comp ((decode term left).denAt M) ((decode term right).denAt M) ⦄ := by
  apply WP.spec_mono (check_composition_rows nodes left right result middle leftWitness rightWitness arena)
  intro _ checked yes pair member
  obtain ⟨leftAt, rightAt⟩ := checked yes
  obtain ⟨values, exactLeft, exactRight, holds⟩ := decode_member.mp member
  refine ⟨(term middle).bind values, ?_, ?_⟩
  · rw [exactLeft]
    exact leftAt.realize M values holds
  · rw [exactRight]
    exact rightAt.realize M values holds

end RwLogVerified.Rows
