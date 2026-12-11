import Mathlib.Data.List.Basic

/-!
# Independent finite factors

Each factor represents the finite domain of one coordinate. Assignments to
different coordinates are independent, so the stored domains denote their
Cartesian product. Leading restrictions and masks follow the same coordinate
order. The representation stores the factors independently of their enumeration.
-/

namespace RwLog.Optimized

abbrev FiniteFactors (α : Type) := List (List α)

namespace FiniteFactors

variable {α : Type}

/-- One value from every factor, in coordinate order. -/
inductive Accepts : FiniteFactors α → List α → Prop
  | nil : Accepts [] []
  | cons {factor : List α} {rest : FiniteFactors α} {value : α} {values : List α} :
      value ∈ factor → Accepts rest values → Accepts (factor :: rest) (value :: values)

@[simp] theorem nil_accepts {values : List α} :
    Accepts [] values ↔ values = [] := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .nil

@[simp] theorem cons_accepts_nil {factor : List α} {rest : FiniteFactors α} :
    ¬ Accepts (factor :: rest) [] := by
  intro h
  cases h

@[simp] theorem cons_accepts_cons {factor : List α} {rest : FiniteFactors α}
    {value : α} {values : List α} :
    Accepts (factor :: rest) (value :: values) ↔ value ∈ factor ∧ Accepts rest values := by
  constructor
  · intro h
    cases h with
    | cons hv ht => exact ⟨hv, ht⟩
  · exact fun ⟨hv, ht⟩ => .cons hv ht

theorem Accepts.length_eq {factors : FiniteFactors α} {values : List α}
    (h : Accepts factors values) : values.length = factors.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Materialize the Cartesian product when tuples are requested. -/
def enumerate : FiniteFactors α → List (List α)
  | [] => [[]]
  | factor :: rest =>
    let suffixes := enumerate rest
    factor.flatMap fun value => suffixes.map (List.cons value)

@[simp] theorem mem_enumerate {factors : FiniteFactors α} {values : List α} :
    values ∈ enumerate factors ↔ Accepts factors values := by
  induction factors generalizing values with
  | nil => simp [enumerate]
  | cons factor rest ih =>
    cases values <;> simp [enumerate, List.mem_flatMap, List.mem_map, ih]

/-- Every coordinate has a value to choose. -/
def isSat (factors : FiniteFactors α) : Bool :=
  factors.all fun factor => !factor.isEmpty

@[simp] theorem isSat_iff_exists (factors : FiniteFactors α) :
    isSat factors = true ↔ ∃ values, Accepts factors values := by
  induction factors with
  | nil =>
    exact ⟨fun _ => ⟨[], .nil⟩, fun _ => rfl⟩
  | cons factor rest ih =>
    change (!factor.isEmpty && isSat rest) = true ↔ _
    rw [Bool.and_eq_true_iff, ih]
    constructor
    · rintro ⟨hfactor, values, hvalues⟩
      cases factor with
      | nil => simp at hfactor
      | cons value tail => exact ⟨value :: values, .cons (by simp) hvalues⟩
    · rintro ⟨values, h⟩
      cases h with
      | cons hfactor hvalues =>
        constructor
        · cases factor <;> simp_all
        · exact ⟨_, hvalues⟩

/-- An optional restriction fixes its aligned coordinate when it is present.
Missing restrictions leave the trailing coordinates unrestricted. Entries
past the end of a tuple impose no condition on that tuple. -/
def Respects : List (Option α) → List α → Prop
  | [], _ | _, [] => True
  | none :: filters, _ :: values => Respects filters values
  | some required :: filters, actual :: values => actual = required ∧ Respects filters values

/-- One inspection is charged for every factor with a corresponding mask
entry. A fixed value also charges one equality check per stored candidate.
The output contains narrowed factors and the count accumulated by the same
traversal. No tuple is materialized. -/
def restrict [DecidableEq α] :
    FiniteFactors α → List (Option α) → FiniteFactors α × Nat
  | factors, [] => (factors, 0)
  | [], _ :: _ => ([], 0)
  | factor :: rest, none :: filters =>
    let (tail, work) := restrict rest filters
    (factor :: tail, work + 1)
  | factor :: rest, some required :: filters =>
    let (tail, work) := restrict rest filters
    (factor.filter (fun actual => actual = required) :: tail, work + factor.length + 1)

/-- The narrowed product keeps exactly the accepted tuples obeying the
coordinate restrictions. -/
theorem accepts_restrict [DecidableEq α] (factors : FiniteFactors α)
    (filters : List (Option α)) (values : List α) :
    Accepts (restrict factors filters).1 values ↔
      Accepts factors values ∧ Respects filters values := by
  induction factors generalizing filters values with
  | nil =>
    cases filters <;> cases values <;> simp [restrict, Respects]
  | cons factor rest ih =>
    cases filters with
    | nil => simp [restrict, Respects]
    | cons filter filters =>
      cases filter <;> cases values <;> simp [restrict, Respects, ih, and_assoc, and_left_comm]

/-- Select the coordinates marked true. Missing flags mean drop and extra
flags have no corresponding coordinate to select. The same operation acts
on both a product's factor list and a tuple's value list. -/
def select : List Bool → List α → List α
  | [], _ | _, [] => []
  | true :: mask, value :: rest => value :: select mask rest
  | false :: mask, _ :: rest => select mask rest

@[simp] theorem select_nil (mask : List Bool) : select mask ([] : List α) = [] := by
  cases mask <;> rfl

/-- Projection keeps the selected factors, provided there is a witness for
every omitted coordinate. An unsatisfiable product projects to the empty
relation even when it projects away all its coordinates. -/
def project (mask : List Bool) (factors : FiniteFactors α) : Option (FiniteFactors α) :=
  if isSat factors then some (select mask factors) else none

private theorem select_accepts (mask : List Bool) {factors : FiniteFactors α}
    {values : List α} (h : Accepts factors values) :
    Accepts (select mask factors) (select mask values) := by
  induction h generalizing mask with
  | nil => simp
  | cons hv ht ih =>
    cases mask with
    | nil => exact .nil
    | cons flag tail =>
      cases flag with
      | false => exact ih tail
      | true => exact .cons hv (ih tail)

private theorem lift_select (mask : List Bool) {factors : FiniteFactors α}
    {witness : List α} (hs : Accepts factors witness) {values : List α}
    (h : Accepts (select mask factors) values) :
    ∃ input, Accepts factors input ∧ select mask input = values := by
  induction hs generalizing mask values with
  | nil =>
    have he : values = [] := by simpa using h
    exact ⟨[], .nil, by simp [he]⟩
  | @cons factor rest value witness hv ht ih =>
    cases mask with
    | nil => exact ⟨value :: witness, .cons hv ht, (nil_accepts.mp h).symm⟩
    | cons flag tail =>
      cases flag with
      | false =>
        obtain ⟨input, hi, he⟩ := ih tail h
        exact ⟨value :: input, .cons hv hi, he⟩
      | true =>
        cases h with
        | cons hx ht' =>
          obtain ⟨input, hi, he⟩ := ih tail ht'
          exact ⟨_ :: input, .cons hx hi, by simp [select, he]⟩

/-- A projected tuple has exactly the original witnesses that extend it.
In particular, projecting an empty relation onto zero coordinates yields
an empty relation, while projecting a nonempty relation yields the unit. -/
theorem project_exact (mask : List Bool) (factors : FiniteFactors α) (values : List α) :
    (∃ output, project mask factors = some output ∧ Accepts output values) ↔
      ∃ input, Accepts factors input ∧ select mask input = values := by
  unfold project
  cases hs : isSat factors with
  | false =>
    have hnone : ¬ ∃ input, Accepts factors input := fun h =>
      Bool.false_ne_true (hs.symm.trans ((isSat_iff_exists factors).2 h))
    constructor
    · rintro ⟨output, he, _⟩
      simp at he
    · rintro ⟨input, hi, _⟩
      exact (hnone ⟨input, hi⟩).elim
  | true =>
    obtain ⟨witness, hw⟩ := (isSat_iff_exists factors).1 hs
    constructor
    · rintro ⟨output, he, ho⟩
      have hx : select mask factors = output := by simpa using he
      subst output
      exact lift_select mask hw ho
    · rintro ⟨input, hi, he⟩
      exact ⟨select mask factors, rfl, he ▸ select_accepts mask hi⟩

/-- Count one record per factor and one record per stored candidate. -/
def records : FiniteFactors α → Nat
  | [] => 0
  | factor :: rest => records rest + factor.length + 1

theorem records_select_le (mask : List Bool) (factors : FiniteFactors α) :
    records (select mask factors) ≤ records factors := by
  induction factors generalizing mask with
  | nil => simp
  | cons factor rest ih =>
    cases mask with
    | nil => simp [select, records]
    | cons flag mask =>
      have h := ih mask
      cases flag <;> simp only [select, records] <;> omega

/-- Projection cannot increase the number of factor or candidate records. -/
theorem records_project_le {mask : List Bool} {factors output : FiniteFactors α}
    (h : project mask factors = some output) : records output ≤ records factors := by
  unfold project at h
  split at h
  · cases h
    exact records_select_le _ _
  · cases h

/-- The product of `n` independent Boolean coordinates. -/
def booleanProduct (n : Nat) : FiniteFactors Bool :=
  List.replicate n [false, true]

theorem booleanProduct_succ (n : Nat) :
    booleanProduct (n + 1) = [false, true] :: booleanProduct n :=
  List.replicate_succ

theorem booleanProduct_accepts_iff (n : Nat) (values : List Bool) :
    Accepts (booleanProduct n) values ↔ values.length = n := by
  induction n generalizing values with
  | zero => simp [booleanProduct]
  | succ n ih =>
    cases values with
    | nil => simp [booleanProduct_succ]
    | cons value values =>
      cases value <;> simp [booleanProduct_succ, ih]

theorem booleanProduct_enumerate_length (n : Nat) :
    (enumerate (booleanProduct n)).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [booleanProduct_succ]
    simp [enumerate, ih, Nat.pow_succ, Nat.mul_two]

theorem booleanProduct_enumerate_nodup (n : Nat) :
    (enumerate (booleanProduct n)).Nodup := by
  induction n with
  | zero => simp [enumerate, booleanProduct]
  | succ n ih =>
    have prefixNodup (bit : Bool) : ((enumerate (booleanProduct n)).map (List.cons bit)).Nodup :=
      List.Pairwise.map (List.cons bit) (fun _ _ different same =>
        different (List.cons.inj same).2) ih
    simp only [booleanProduct_succ, enumerate, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.nodup_append]
    refine ⟨prefixNodup false, prefixNodup true, ?_⟩
    intro left hl right hr h
    obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hl
    obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hr
    cases (List.cons.inj h).1

theorem booleanProduct_records (n : Nat) :
    records (booleanProduct n) = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [booleanProduct_succ]
    simp [records, ih, Nat.mul_succ]

/-- Fixing all coordinates narrows each Boolean factor to one value and
charges exactly two candidate checks and one factor inspection per
coordinate. The operation does no Cartesian enumeration. -/
theorem booleanProduct_restrict_all (values : List Bool) :
    restrict (booleanProduct values.length) (values.map some) =
      (values.map List.singleton, 3 * values.length) := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    cases value <;> simp [booleanProduct_succ, restrict, ih, Nat.mul_succ, Nat.add_assoc, List.singleton]

/-- The fully fixed product has a linear record count. -/
theorem booleanProduct_restrict_records (values : List Bool) :
    records (restrict (booleanProduct values.length) (values.map some)).1 =
      2 * values.length := by
  rw [booleanProduct_restrict_all]
  induction values with
  | nil => rfl
  | cons value values ih => simp [records, ih, Nat.mul_succ, Nat.add_assoc, List.singleton]

/-- The restricted product enumerates the chosen tuple and nothing else. -/
theorem booleanProduct_restrict_singleton (values : List Bool) :
    enumerate (restrict (booleanProduct values.length) (values.map some)).1 = [values] := by
  rw [booleanProduct_restrict_all]
  induction values with
  | nil => rfl
  | cons value values ih => simp [enumerate, ih, List.singleton]

end FiniteFactors

end RwLog.Optimized
