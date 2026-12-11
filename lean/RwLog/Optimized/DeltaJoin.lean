import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Unique ownership for finite delta joins

A new premise tuple belongs to its earliest new position. Earlier factors
use the previous rows, that position uses the delta, and later factors use
the current rows. This assigns combinations with several new premises
without scanning or rechecking an all-old tuple.
-/

namespace RwLog.Optimized.DeltaJoin

open scoped BigOperators

variable {Fact : Type} [DecidableEq Fact] {arity : Nat}

abbrev Rows (arity : Nat) (Fact : Type) := Fin arity → Finset Fact

def factors (old current : Rows arity Fact) (owner : Fin arity) : Rows arity Fact :=
  fun i => if i < owner then old i else if i = owner then current i \ old i else current i

def owned (old current : Rows arity Fact) (owner : Fin arity) : Finset (Fin arity → Fact) :=
  Fintype.piFinset (factors old current owner)

def owners (old current : Rows arity Fact) : Finset (Fin arity → Fact) :=
  Finset.univ.biUnion (owned old current)

def New (old current : Rows arity Fact) (values : Fin arity → Fact) : Prop :=
  (∀ i, values i ∈ current i) ∧ ∃ i, values i ∉ old i

theorem mem_owned (old current : Rows arity Fact) (owner : Fin arity)
    (values : Fin arity → Fact) :
    values ∈ owned old current owner ↔
      (∀ i, i < owner → values i ∈ old i) ∧
      (values owner ∈ current owner ∧ values owner ∉ old owner) ∧
      (∀ i, owner < i → values i ∈ current i) := by
  rw [owned, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [factors, hi] using h i,
      by simpa [factors] using h owner,
      fun i hi => by simpa [factors, not_lt_of_gt hi, ne_of_gt hi] using h i⟩
  · rintro ⟨previous, here, later⟩ i
    rcases lt_trichotomy i owner with hi | rfl | hi
    · simpa [factors, hi] using previous i hi
    · simpa [factors] using here
    · simpa [factors, not_lt_of_gt hi, ne_of_gt hi] using later i hi

theorem owned_disjoint (old current : Rows arity Fact) {i j : Fin arity} (hne : i ≠ j) :
    Disjoint (owned old current i) (owned old current j) := by
  apply Finset.disjoint_left.mpr
  intro values hi hj
  have hleft := (mem_owned old current i values).mp hi
  have hright := (mem_owned old current j values).mp hj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hleft.2.1.2 (hright.1 i hlt)
  · exact hright.2.1.2 (hleft.1 j hgt)

theorem owners_exact {old current : Rows arity Fact} (includes : ∀ i, old i ⊆ current i)
    (values : Fin arity → Fact) : values ∈ owners old current ↔ New old current values := by
  classical
  constructor
  · intro h
    obtain ⟨owner, _, howner⟩ := Finset.mem_biUnion.mp h
    obtain ⟨prior, here, later⟩ := (mem_owned old current owner values).mp howner
    refine ⟨fun i => ?_, owner, here.2⟩
    rcases lt_trichotomy i owner with hi | rfl | hi
    · exact includes _ (prior _ hi)
    · exact here.1
    · exact later _ hi
  · rintro ⟨hcurrent, ⟨i, hnew⟩⟩
    let fresh := Finset.univ.filter (fun j => values j ∉ old j)
    have hfresh : fresh.Nonempty := ⟨i, by simp [fresh, hnew]⟩
    let owner := fresh.min' hfresh
    have present : values owner ∉ old owner :=
      (Finset.mem_filter.mp (Finset.min'_mem fresh hfresh)).2
    refine Finset.mem_biUnion.mpr ⟨owner, Finset.mem_univ _, (mem_owned old current owner values).mpr ?_⟩
    refine ⟨fun j hj => ?_, ⟨hcurrent _, present⟩, fun j _ => hcurrent j⟩
    by_contra hmiss
    have hmem : j ∈ fresh := by simp [fresh, hmiss]
    exact (not_le_of_gt hj) (Finset.min'_le fresh j hmem)

theorem owners_disjoint_history {before first next after : Rows arity Fact}
    (growsFirst : ∀ i, before i ⊆ first i) (retains : ∀ i, first i ⊆ next i)
    (growsAfter : ∀ i, next i ⊆ after i) :
    Disjoint (owners before first) (owners next after) := by
  apply Finset.disjoint_left.mpr
  intro tuple had arrived
  have firstRows := ((owners_exact growsFirst tuple).mp had).1
  obtain ⟨index, fresh⟩ := ((owners_exact growsAfter tuple).mp arrived).2
  exact fresh (retains index (firstRows index))

def attempts (old current : Rows arity Fact) : Nat :=
  ∑ owner : Fin arity, ∏ i : Fin arity, (factors old current owner i).card

theorem attempts_exact (old current : Rows arity Fact) :
    (owners old current).card = attempts old current := by
  unfold owners
  rw [Finset.card_biUnion]
  · simp [owned, attempts]
  · intro i _ j _ hne
    exact owned_disjoint old current hne

theorem attempts_le_cartesian {old current : Rows arity Fact} (includes : ∀ i, old i ⊆ current i) :
    attempts old current ≤ ∏ i : Fin arity, (current i).card := by
  rw [← attempts_exact, ← Fintype.card_piFinset]
  apply Finset.card_le_card
  intro values member
  exact Fintype.mem_piFinset.mpr ((owners_exact includes values).mp member).1

theorem attempts_le_uniform {old current : Rows arity Fact} (includes : ∀ i, old i ⊆ current i)
    (maxRows : Nat) (bounded : ∀ i, (current i).card ≤ maxRows) :
    attempts old current ≤ maxRows ^ arity := by
  refine (attempts_le_cartesian includes).trans ?_
  calc
    (∏ i : Fin arity, (current i).card) ≤ ∏ _ : Fin arity, maxRows :=
      Finset.prod_le_prod (fun i _ => bounded i)
    _ = maxRows ^ arity := by simp

def prefixRows (current : Rows arity Fact) (level : Fin (arity + 1)) (i : Fin level.val) :
    Finset Fact :=
  current ⟨i.val, by have := i.isLt; have := level.isLt; omega⟩

def rulePrefixes (current : Rows arity Fact) (level : Fin (arity + 1)) :
    Finset (Fin level.val → Fact) :=
  Fintype.piFinset (prefixRows current level)

omit [DecidableEq Fact] in
theorem mem_rulePrefixes (current : Rows arity Fact) (level : Fin (arity + 1))
    (values : Fin level.val → Fact) :
    values ∈ rulePrefixes current level ↔ ∀ i, values i ∈ prefixRows current level i :=
  Fintype.mem_piFinset

def prefixProbes (current : Rows arity Fact) : Nat :=
  ∑ level : Fin (arity + 1), ∏ i : Fin level.val, (prefixRows current level i).card

omit [DecidableEq Fact] in
theorem prefixProbes_exact (current : Rows arity Fact) :
    prefixProbes current = ∑ level : Fin (arity + 1), (rulePrefixes current level).card := by
  simp [prefixProbes, rulePrefixes, Fintype.card_piFinset]

omit [DecidableEq Fact] in
theorem prefixProbes_le_uniform (current : Rows arity Fact) (maxRows : Nat)
    (bounded : ∀ i, (current i).card ≤ maxRows) :
    prefixProbes current ≤ ∑ level : Fin (arity + 1), maxRows ^ level.val := by
  apply Finset.sum_le_sum
  intro level _
  calc
    (∏ i : Fin level.val, (prefixRows current level i).card) ≤ ∏ _ : Fin level.val, maxRows :=
      Finset.prod_le_prod (fun i _ => bounded ⟨i.val, by have := i.isLt; have := level.isLt; omega⟩)
    _ = maxRows ^ level.val := by simp

/-- Execute a membership or rule test on the newly eligible combinations.
The attempt ledger counts both accepted and rejected combinations. -/
def evaluate (old current : Rows arity Fact) (admit : (Fin arity → Fact) → Bool) :
    Finset (Fin arity → Fact) × Nat :=
  let candidates := owners old current
  (candidates.filter fun values => admit values, candidates.card)

theorem evaluate_exact {old current : Rows arity Fact} (includes : ∀ i, old i ⊆ current i)
    (admit : (Fin arity → Fact) → Bool) (values : Fin arity → Fact) :
    values ∈ (evaluate old current admit).1 ↔ New old current values ∧ admit values = true := by
  simp only [evaluate, Finset.mem_filter, owners_exact includes]

theorem evaluate_attempts (old current : Rows arity Fact) (admit : (Fin arity → Fact) → Bool) :
    (evaluate old current admit).2 = attempts old current :=
  attempts_exact old current

private def oldFixture : Rows 3 Nat := fun _ => {0}
private def newFixture : Rows 3 Nat := fun _ => {0, 1}

#guard attempts oldFixture newFixture == 7
#guard (evaluate oldFixture newFixture (fun tuple => tuple 0 == 1 && tuple 2 == 1)).1.card == 2
#guard (evaluate oldFixture newFixture (fun _ => false)).2 == 7
#guard prefixProbes newFixture == 15

end RwLog.Optimized.DeltaJoin
