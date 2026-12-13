import Mathlib.Data.Set.Card
import RwLogVerified.FamilyCertificate

/-! Cardinality laws for the relations carried by checked family entries. -/
namespace RwLogVerified.FamilyExtentLaws

open RwLog
open RwLog.Optimized.Recurrence (tower)

theorem converse_encard (relation : PRel) : relation.inv.encard = relation.encard := by
  have swapped : relation.inv = Prod.swap '' relation := by
    ext point
    constructor
    · intro member
      exact ⟨point.swap, member, Prod.swap_swap point⟩
    · rintro ⟨original, member, rfl⟩
      exact member
  have injective : Function.Injective (Prod.swap : GTerm × GTerm → GTerm × GTerm) := by
    intro first second equal
    simpa only [Prod.swap_swap] using congrArg Prod.swap equal
  exact swapped ▸ injective.encard_image relation

/-- A join of two relations fixed at the same middle term is a Cartesian
product of their outer endpoints. The endpoint projections are injective. -/
theorem fixed_join_encard {left right : PRel} {middle : GTerm}
    (leftFixed : ∀ pair ∈ left, pair.2 = middle)
    (rightFixed : ∀ pair ∈ right, pair.1 = middle) :
    ({pair | (pair.1, middle) ∈ left ∧ (middle, pair.2) ∈ right} : PRel).encard =
      left.encard * right.encard := by
  have leftProj : Set.InjOn Prod.fst left := by
    intro a first b second same
    exact Prod.ext same ((leftFixed a first).trans (leftFixed b second).symm)
  have rightProj : Set.InjOn Prod.snd right := by
    intro a first b second same
    exact Prod.ext ((rightFixed a first).trans (rightFixed b second).symm) same
  have product :
      ({pair | (pair.1, middle) ∈ left ∧ (middle, pair.2) ∈ right} : PRel) =
        (Prod.fst '' left) ×ˢ (Prod.snd '' right) := by
    ext pair
    constructor
    · rintro ⟨first, second⟩
      exact ⟨⟨(pair.1, middle), first, rfl⟩, ⟨(middle, pair.2), second, rfl⟩⟩
    · rintro ⟨⟨a, first, outerLeft⟩, ⟨b, second, outerRight⟩⟩
      have leftAt : a = (pair.1, middle) := Prod.ext outerLeft (leftFixed a first)
      have rightAt : b = (middle, pair.2) := Prod.ext (rightFixed b second) outerRight
      exact ⟨leftAt ▸ first, rightAt ▸ second⟩
  rw [product, Set.encard_prod, leftProj.encard_image, rightProj.encard_image]

private theorem tower_size (successor : Sym) (base : GTerm) (depth : Nat) :
    (tower successor depth base).size = base.size + 2 * depth := by
  induction depth with
  | zero => simp [tower]
  | succ depth ih =>
    simp only [tower, Term.size, ih]
    omega

theorem recurrence_encard (base : GTerm) (successor : Sym) :
    (FamilyCertificate.recurrenceAt base successor).encard = ⊤ := by
  apply Set.encard_eq_top_iff.mpr
  refine Set.infinite_of_injective_forall_mem
    (f := fun depth => (base, tower successor depth base)) ?_ ?_
  · intro first second same
    have sizes := congrArg (fun pair : GTerm × GTerm => pair.2.size) same
    simp only [tower_size] at sizes
    omega
  · intro depth
    exact ⟨rfl, depth, rfl⟩

theorem disjoint_fixed_endpoint (endpoint : GTerm × GTerm → GTerm)
    {left right : PRel} {leftKey rightKey : GTerm} (different : leftKey ≠ rightKey)
    (leftFixed : ∀ pair ∈ left, endpoint pair = leftKey)
    (rightFixed : ∀ pair ∈ right, endpoint pair = rightKey) : Disjoint left right := by
  apply Set.disjoint_left.mpr
  intro pair first second
  exact different ((leftFixed pair first).symm.trans (rightFixed pair second))

theorem union_encard_top {left right : PRel}
    (infinite : left.encard = ⊤ ∨ right.encard = ⊤) : (left ∪ right).encard = ⊤ := by
  apply top_unique
  rcases infinite with first | second
  · simpa only [first] using
      (Set.encard_mono (Set.subset_union_left : left ⊆ left ∪ right))
  · simpa only [second] using
      (Set.encard_mono (Set.subset_union_right : right ⊆ left ∪ right))

end RwLogVerified.FamilyExtentLaws
