import RwLogVerified.FamilyCardinality

/-! Physical readout of the native shapes that admit positive finite ranks. -/
namespace RwLogVerified.FamilyRankPlan

open Aeneas Aeneas.Std Result rwlog_certificate
open SourceCertificate (returnedBind)
open family_cardinality (Cardinality)

def FiniteAt (sizes : Slice Cardinality) (child : Usize) (count : U128) : Prop :=
  sizes.val[child.val]? = some (.Finite count)

/-- Evidence for the branches of a finished positive native count. -/
def Plan (claim : family.FamilyClaim) (sizes : Slice Cardinality) (count : U128) :
    family.FamilyNode → Prop
  | .Pair _ _ => count.val = 1
  | .Table demand => ∃ snapshot rows, claim.table = some snapshot ∧
      table.rows snapshot demand = .ok (some rows) ∧ rows.val.length = count.val
  | .Alias child | .Converse child => FiniteAt sizes child count
  | .Meet left right => left = right ∧ FiniteAt sizes left count
  | .Union left right =>
      (left = right ∧ FiniteAt sizes left count) ∨
      (left ≠ right ∧ ∃ leftEntry rightEntry a b,
        claim.entries.val[left.val]? = some leftEntry ∧
        claim.entries.val[right.val]? = some rightEntry ∧
        FiniteAt sizes left a ∧ FiniteAt sizes right b ∧ count.val = a.val + b.val ∧
        (a.val = 0 ∨ b.val = 0 ∨ family_cardinality.disjoint leftEntry rightEntry = .ok true))
  | .Join _ _ none => False
  | .Join left right (some middle) => ∃ leftEntry rightEntry a b,
      claim.entries.val[left.val]? = some leftEntry ∧
      claim.entries.val[right.val]? = some rightEntry ∧
      FiniteAt sizes left a ∧ FiniteAt sizes right b ∧
      leftEntry.keys.right = some middle ∧ rightEntry.keys.left = some middle ∧
      count.val = a.val * b.val
  | .Empty | .Span _ | .Recurrence _ _ => False

private theorem finite_read {sizes : Slice Cardinality} {child : Usize}
    {actual : Cardinality} {count : U128} (read : sizes.val[child.val]? = some actual)
    (same : actual = .Finite count) : FiniteAt sizes child count := by
  simpa only [FiniteAt, same] using read

private theorem zero_impossible {count : U128} (positive : 0 < count.val)
    (ran : (ok (.Finite 0#u128) : Result Cardinality) = .ok (.Finite count)) : False := by
  have same := Cardinality.Finite.inj (Result.ok_injective ran)
  have zero : count.val = 0 := by rw [← same]; rfl
  omega

private theorem union_of_finite {left right : Cardinality} {disjoint : Bool} {count : U128}
    (ran : family_cardinality.union left right disjoint = .ok (.Finite count)) :
    ∃ a b, left = .Finite a ∧ right = .Finite b ∧ count.val = a.val + b.val ∧
      (a.val = 0 ∨ b.val = 0 ∨ disjoint = true) := by
  cases left <;> cases right <;> simp only [family_cardinality.union] at ran
  case Finite.Finite a b =>
    split at ran
    · have equal := Cardinality.Finite.inj (Result.ok_injective ran)
      exact ⟨0#u128, b, rfl, rfl, by rw [← equal]; exact (Nat.zero_add _).symm, .inl rfl⟩
    · split at ran
      · have equal := Cardinality.Finite.inj (Result.ok_injective ran)
        exact ⟨a, 0#u128, rfl, rfl, by rw [← equal]; exact (Nat.add_zero _).symm, .inr (.inl rfl)⟩
      · cases disjoint with
        | false => cases Result.ok_injective ran
        | true =>
          simp only [ite_true, lift, bind_ok] at ran
          cases computed : U128.checked_add a b with
          | none =>
            rw [computed] at ran
            cases Result.ok_injective ran
          | some total =>
            rw [computed] at ran
            have same := Cardinality.Finite.inj (Result.ok_injective ran)
            have exactSum := U128.checked_add_bv_spec a b
            rw [computed] at exactSum
            exact ⟨a, b, rfl, rfl, same ▸ exactSum.2.1, .inr (.inr rfl)⟩
  case Finite.Unknown | Unknown.Finite =>
    split at ran <;> cases Result.ok_injective ran
  all_goals cases Result.ok_injective ran

private theorem product_of_positive {left right : Cardinality} {count : U128}
    (positive : 0 < count.val)
    (ran : family_cardinality.product left right = .ok (.Finite count)) :
    ∃ a b, left = .Finite a ∧ right = .Finite b ∧ count.val = a.val * b.val := by
  cases left with
  | Finite a =>
    simp only [family_cardinality.product] at ran
    split at ran
    · exact (zero_impossible positive ran).elim
    · cases right with
      | Finite b =>
        dsimp only at ran
        split at ran
        · exact (zero_impossible positive ran).elim
        · simp only [lift, bind_ok] at ran
          cases computed : U128.checked_mul a b with
          | none =>
            rw [computed] at ran
            cases Result.ok_injective ran
          | some total =>
            rw [computed] at ran
            have same := Cardinality.Finite.inj (Result.ok_injective ran)
            have exactProd := U128.checked_mul_bv_spec a b
            rw [computed] at exactProd
            exact ⟨a, b, rfl, rfl, same ▸ exactProd.2.1⟩
      | Infinite | Unknown => cases Result.ok_injective ran
  | Infinite =>
    cases right with
    | Finite _ =>
      simp only [family_cardinality.product] at ran
      split at ran
      · exact (zero_impossible positive ran).elim
      · cases Result.ok_injective ran
    | Infinite | Unknown => cases Result.ok_injective ran
  | Unknown =>
    cases right with
    | Finite _ =>
      simp only [family_cardinality.product] at ran
      split at ran
      · exact (zero_impossible positive ran).elim
      · cases Result.ok_injective ran
    | Infinite | Unknown => cases Result.ok_injective ran


private theorem both_operands {claim : family.FamilyClaim} {sizes : Slice Cardinality}
    {left right : Usize} {count : U128}
    {finish : (family.ClaimEntry × Cardinality) → (family.ClaimEntry × Cardinality) → Result Cardinality}
    (ran : (do
      let first ← family_cardinality.operand claim sizes left
      match first with
      | none => ok Cardinality.Unknown
      | some a =>
        let second ← family_cardinality.operand claim sizes right
        match second with
        | none => ok Cardinality.Unknown
        | some b => finish a b) = .ok (.Finite count)) :
    ∃ first second, claim.entries.val[left.val]? = some first.1 ∧
      sizes.val[left.val]? = some first.2 ∧ claim.entries.val[right.val]? = some second.1 ∧
      sizes.val[right.val]? = some second.2 ∧ finish first second = .ok (.Finite count) := by
  obtain ⟨first, inspected, next⟩ := returnedBind ran
  cases first with
  | none => cases Result.ok_injective next
  | some a =>
    obtain ⟨second, lookedUp, rest⟩ := returnedBind next
    cases second with
    | none => cases Result.ok_injective rest
    | some b =>
      obtain ⟨firstAt, countFirst⟩ := FamilyCardinality.operand_of_ok inspected
      obtain ⟨secondAt, countSecond⟩ := FamilyCardinality.operand_of_ok lookedUp
      exact ⟨a, b, firstAt, countFirst, secondAt, countSecond, rest⟩

/-- Inversion of the actual size step at a positive finite result. The
physical cache equations ensure the ranks refer to these same operands. -/
theorem positive_of_ok {claim : family.FamilyClaim} {sizes : Slice Cardinality}
    {node : family.FamilyNode} {count : U128} (positive : 0 < count.val)
    (ran : family_cardinality.size_at claim sizes node = .ok (.Finite count)) :
    Plan claim sizes count node := by
  cases node
  case Empty => exact zero_impossible positive ran
  case Pair _ _ =>
    have same := Cardinality.Finite.inj (Result.ok_injective ran)
    rw [← same]
    rfl
  case Span _ | Recurrence _ _ => cases Result.ok_injective ran
  case Table demand =>
    simp only [family_cardinality.size_at] at ran
    cases stored : claim.table with
    | none =>
      rw [stored] at ran
      cases Result.ok_injective ran
    | some snapshot =>
      rw [stored] at ran
      obtain ⟨selected, queried, counted⟩ := returnedBind ran
      cases selected with
      | none => cases Result.ok_injective counted
      | some rows =>
        obtain ⟨physical, widened, returned⟩ := returnedBind counted
        have same := Cardinality.Finite.inj (Result.ok_injective returned)
        have fit : rows.len.val ≤ UScalar.max .U128 := by
          have maxWide : Usize.max ≤ U128.max := by
            rcases Usize.bounds_eq with bound | bound <;>
              simp [bound, U32.max_eq, U64.max_eq, U128.max_eq]
          rw [show UScalar.max .U128 = U128.max by simp [U128.max, U128.numBits]]
          exact (by scalar_tac : rows.len.val ≤ Usize.max).trans maxWide
        have exactWidth := UScalar.cast_inBounds_spec .U128 rows.len fit
        rw [widened, WP.spec_ok] at exactWidth
        refine ⟨snapshot, rows, stored, queried, ?_⟩
        rw [← same, exactWidth, Slice.len_val]
  case Alias child | Converse child =>
    simp only [family_cardinality.size_at, TableScan.read_slice, bind_ok] at ran
    cases read : sizes.val[child.val]? with
    | none =>
      rw [read] at ran
      cases Result.ok_injective ran
    | some result =>
      rw [read] at ran
      have same : result = .Finite count := Result.ok_injective ran
      exact finite_read read same
  case Union left right =>
    simp only [family_cardinality.size_at] at ran
    obtain ⟨first, second, firstAt, firstSize, secondAt, secondSize, continued⟩ :=
      both_operands (left := left) (right := right) ran
    by_cases same : left = right
    · subst right
      rcases second with ⟨_, _⟩
      simp only at continued
      have selected : first.2 = .Finite count := Result.ok_injective continued
      exact .inl ⟨rfl, finite_read firstSize selected⟩
    · simp only [same, ite_false] at continued
      obtain ⟨disjoint, tested, decided⟩ := returnedBind continued
      obtain ⟨a, b, exactL, exactR, sum, lawful⟩ := union_of_finite decided
      refine .inr ⟨same, first.1, second.1, a, b, firstAt, secondAt,
        finite_read firstSize exactL, finite_read secondSize exactR, sum, ?_⟩
      rcases lawful with zero | zero | separate
      · exact .inl zero
      · exact .inr (.inl zero)
      · exact .inr (.inr (separate ▸ tested))
  case Meet left right =>
    simp only [family_cardinality.size_at] at ran
    obtain ⟨first, second, _, firstSize, _, _, continued⟩ :=
      both_operands (left := left) (right := right) ran
    by_cases same : left = right
    · subst right
      rcases second with ⟨_, _⟩
      simp only at continued
      have selected : first.2 = .Finite count := Result.ok_injective continued
      exact ⟨rfl, finite_read firstSize selected⟩
    · simp only [same, ite_false] at continued
      obtain ⟨disjoint, _, decided⟩ := returnedBind continued
      cases disjoint with
      | true => exact (zero_impossible positive decided).elim
      | false =>
        obtain ⟨zeroL, _, rest⟩ := returnedBind decided
        cases zeroL with
        | true => exact (zero_impossible positive rest).elim
        | false =>
          obtain ⟨zeroR, _, done⟩ := returnedBind rest
          cases zeroR with
          | true => exact (zero_impossible positive done).elim
          | false => cases Result.ok_injective done
  case Join left right middle =>
    cases middle
    · cases Result.ok_injective ran
    rename_i middle
    simp only [family_cardinality.size_at] at ran
    obtain ⟨first, second, firstAt, firstSize, secondAt, secondSize, continued⟩ :=
      both_operands (left := left) (right := right) ran
    obtain ⟨mismatchL, _, checkedL⟩ := returnedBind continued
    cases mismatchL with
    | true => exact (zero_impossible positive checkedL).elim
    | false =>
      obtain ⟨mismatchR, _, checkedR⟩ := returnedBind checkedL
      cases mismatchR with
      | true => exact (zero_impossible positive checkedR).elim
      | false =>
        obtain ⟨zeroL, _, leftDone⟩ := returnedBind checkedR
        cases zeroL with
        | true => exact (zero_impossible positive leftDone).elim
        | false =>
          obtain ⟨zeroR, _, rightDone⟩ := returnedBind leftDone
          cases zeroR with
          | true => exact (zero_impossible positive rightDone).elim
          | false =>
            obtain ⟨fixedL, observedL, still⟩ := returnedBind rightDone
            cases fixedL with
            | false => cases Result.ok_injective still
            | true =>
              obtain ⟨fixedR, observedR, finished⟩ := returnedBind still
              cases fixedR with
              | false => cases Result.ok_injective finished
              | true =>
                obtain ⟨a, b, exactL, exactR, product⟩ := product_of_positive positive finished
                exact ⟨first.1, second.1, a, b, firstAt, secondAt, finite_read firstSize exactL,
                  finite_read secondSize exactR, FamilyCardinality.fixed_of_ok observedL,
                  FamilyCardinality.fixed_of_ok observedR, product⟩

end RwLogVerified.FamilyRankPlan
