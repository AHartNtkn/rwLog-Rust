import RwLog.Optimized.FiniteJoinPlan

/-! A recursive composition whose derived pairs must also belong to a
fixed ground relation. Seeds bypass the guard. -/

namespace RwLog.Optimized.GuardedClosure

/-- The least relation closed under guarded composition. -/
inductive Derives {Term : Type} (seed guard : Set (Term × Term)) : Term × Term → Prop where
  | seed {pair} : pair ∈ seed → Derives seed guard pair
  | join {x y z} : Derives seed guard (x, y) → Derives seed guard (y, z) →
      (x, z) ∈ guard → Derives seed guard (x, z)

theorem Derives.least {Term : Type} {seed guard candidate : Set (Term × Term)}
    (hSeed : seed ⊆ candidate)
    (hJoin : ∀ x y z, (x, y) ∈ candidate → (y, z) ∈ candidate →
      (x, z) ∈ guard → (x, z) ∈ candidate) {pair : Term × Term} :
    Derives seed guard pair → pair ∈ candidate := by
  intro hp
  induction hp with
  | seed h => exact hSeed h
  | join _ _ hg il ir => exact hJoin _ _ _ il ir hg

theorem Derives.carrier {Term : Type} {seed guard : Set (Term × Term)} {U : Set Term}
    (h : ∀ pair ∈ seed, pair.1 ∈ U ∧ pair.2 ∈ U) {pair : Term × Term}
    (hp : Derives seed guard pair) : pair.1 ∈ U ∧ pair.2 ∈ U := by
  induction hp with
  | seed hSeed => exact h _ hSeed
  | join _ _ _ left right => exact ⟨left.1, right.2⟩

def Body (key : Name) (seed guard : Rel) : Rel :=
  .or seed (.and (.seq (.call key) (.call key)) guard)

open FiniteJoinPlan (GroundRows readRows readRows_denote rowPairs)

def Recognized (P : Program) (query : Rel) (seed guard : GroundRows) : Prop :=
  ∃ key base filter, query = .call key ∧ P.body key = Body key base filter ∧
    readRows base = some seed ∧ readRows filter = some guard

/-- Both recursive premises are interpreted in the original least fixed
point, and the guard denotes the exact finite ground filter. -/
theorem source_exact {P : Program} {query : Rel} {seed guard : GroundRows}
    (h : Recognized P query seed guard) :
    P.pairs query = {pair | Derives (rowPairs seed) (rowPairs guard) pair} := by
  obtain ⟨key, base, filter, rfl, hBody, hSeed, hGuard⟩ := h
  let M := P.sorts.interp
  let S := rowPairs seed
  let G := rowPairs guard
  have hDenote (ρ : Name → PRel) : denoteAt M ρ (P.body key) =
      S ∪ ((ρ key).comp (ρ key) ∩ G) := by
    rw [hBody]
    simp only [Body, denoteAt, readRows_denote hSeed, readRows_denote hGuard, S, G]
  have hFixed : P.meaningAt M key =
      S ∪ ((P.meaningAt M key).comp (P.meaningAt M key) ∩ G) :=
    (P.meaningAt_eq M key).trans (hDenote _)
  change P.meaningAt M key = {pair | Derives S G pair}
  apply le_antisymm
  · let candidate : Name → PRel := fun name => if name = key then {pair | Derives S G pair} else Set.univ
    have hKey : candidate key = {pair | Derives S G pair} := ite_eq_left rfl
    have hClosed : P.stepAt M candidate ≤ candidate := by
      intro name pair hp
      by_cases he : name = key
      · subst name
        change pair ∈ denoteAt M candidate (P.body key) at hp
        rw [hDenote, hKey] at hp
        rw [hKey]
        rcases hp with hSeed' | ⟨⟨y, hLeft, hRight⟩, hGuard'⟩
        · exact .seed hSeed'
        · exact .join hLeft hRight hGuard'
      · simp [candidate, he]
    rw [← hKey]
    exact OrderHom.lfp_le _ hClosed key
  · rintro pair (hp : Derives S G pair)
    apply Derives.least (candidate := P.meaningAt M key) ?_ ?_ hp
    · rw [hFixed]
      exact Set.subset_union_left
    · intro x y z hLeft hRight hGuard'
      rw [hFixed]
      exact Or.inr ⟨⟨y, hLeft, hRight⟩, hGuard'⟩

end RwLog.Optimized.GuardedClosure
