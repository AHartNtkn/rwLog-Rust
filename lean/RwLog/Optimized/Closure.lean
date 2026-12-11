import RwLog.Optimized.Table
import RwLog.Trusted.Semantics

/-!
# Finite right-linear recursive closure

A definition `r = seed ∪ (r ; edge)` whose seed and edge are call-free
denotes exactly the pairs reachable from the seed by finitely many right
extensions. If the seed and edge are finite, this relation is computed by
semi-naive saturation of a finite carrier.
-/

namespace RwLog.Optimized.Closure

abbrev GroundPair := GTerm × GTerm

/-- Calls are the only places where changing the name environment can
change an expression's denotation. -/
theorem denoteAt_congr_calls (M : Interp) (q : Rel) {ρ σ : Name → PRel}
    (h : ∀ n ∈ q.calls, ρ n = σ n) : denoteAt M ρ q = denoteAt M σ q := by
  induction q with
  | zero => rfl
  | span => rfl
  | or a b ha hb | and a b ha hb | seq a b ha hb =>
    simp only [RelOf.calls, List.mem_append] at h
    rw [denoteAt, denoteAt, ha (fun n hn => h n (Or.inl hn)), hb (fun n hn => h n (Or.inr hn))]
  | conv a ha =>
    simp only [denoteAt]
    rw [ha (fun n hn => h n hn)]
  | call n =>
    exact h n (List.mem_singleton_self n)

theorem denoteAt_callFree {q : Rel} (hq : q.CallFree) (M : Interp) (ρ σ : Name → PRel) :
    denoteAt M ρ q = denoteAt M σ q := by
  apply denoteAt_congr_calls
  intro n hn
  have hcalls : q.calls = [] := hq
  rw [hcalls] at hn
  exact False.elim (List.not_mem_nil hn)

/-- A pair is a seed or an extension by finitely many edge pairs. -/
inductive Reach (seed edge : PRel) : GroundPair → Prop where
  | seed {p : GroundPair} : p ∈ seed → Reach seed edge p
  | step {x y z : GTerm} : Reach seed edge (x, y) → (y, z) ∈ edge → Reach seed edge (x, z)

/-- No other definition affects this recursive relation, even when other
definitions call it. -/
theorem pairs_call_eq_reach {P : Program} {name : Name} {seed edge : Rel}
    (hbody : P.body name = .or seed (.seq (.call name) edge))
    (hseed : seed.CallFree) (hedge : edge.CallFree) :
    P.pairs (.call name) = {p | Reach (P.pairs seed) (P.pairs edge) p} := by
  let M := P.sorts.interp
  let reached : PRel := {p | Reach (P.pairs seed) (P.pairs edge) p}
  have eq_body (ρ : Name → PRel) :
      denoteAt M ρ (P.body name) = P.pairs seed ∪ (ρ name).comp (P.pairs edge) := by
    rw [hbody]
    simp only [denoteAt]
    rw [denoteAt_callFree hseed M ρ (P.meaningAt M),
        denoteAt_callFree hedge M ρ (P.meaningAt M)]
    rfl
  have heq : P.meaningAt M name = P.pairs seed ∪ (P.meaningAt M name).comp (P.pairs edge) :=
    (P.meaningAt_eq M name).trans (eq_body (P.meaningAt M))
  change P.meaningAt M name = reached
  apply le_antisymm
  · classical
    let candidate : Name → PRel := fun n => if n = name then reached else Set.univ
    have hfixed : P.stepAt M candidate ≤ candidate := by
      intro n p hp
      by_cases hn : n = name
      · subst n
        change p ∈ denoteAt M candidate (P.body name) at hp
        rw [eq_body] at hp
        have hname : candidate name = reached := ite_eq_left rfl
        rw [hname] at hp ⊢
        rcases hp with hs | ⟨y, hxy, hyz⟩
        · exact .seed hs
        · exact Reach.step hxy hyz
      · have hname : candidate n = Set.univ := ite_eq_right hn
        rw [hname]
        exact Set.mem_univ p
    have hname : candidate name = reached := ite_eq_left rfl
    rw [← hname]
    exact OrderHom.lfp_le _ hfixed name
  · intro p hp
    induction hp with
    | seed h =>
      rw [heq]
      exact Or.inl h
    | step _ he ih =>
      rw [heq]
      exact Or.inr ⟨_, ih, he⟩

/-- Encode a closed source term as a pattern. -/
def groundPattern (t : GTerm) : Pat := t.rename Empty.elim

@[simp] theorem groundPattern_bind (t : GTerm) (σ : Nat → GTerm) :
    (groundPattern t).bind σ = t := by
  induction t with
  | var v => exact v.elim
  | sym => rfl
  | app t u ht hu =>
    change Term.app ((groundPattern t).bind σ) ((groundPattern u).bind σ) = Term.app t u
    rw [ht, hu]

/-- Finite ground input syntax. No constraints or variable instantiations
are required to represent its pairs. -/
def groundRelation : List GroundPair → Rel
  | [] => .zero
  | (x, y) :: ps => .or (.span ⟨groundPattern x, groundPattern y, []⟩) (groundRelation ps)

@[simp] theorem groundRelation_callFree (ps : List GroundPair) : (groundRelation ps).CallFree := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    simpa only [RelOf.CallFree, groundRelation, RelOf.calls, List.nil_append] using ih

theorem denoteAt_groundRelation (M : Interp) (ρ : Name → PRel) (ps : List GroundPair) :
    denoteAt M ρ (groundRelation ps) = {p | p ∈ ps} := by
  induction ps with
  | nil =>
    ext p
    simp [groundRelation, denoteAt]
  | cons p ps ih =>
    obtain ⟨x, y⟩ := p
    rw [groundRelation, denoteAt, ih]
    ext ⟨a, b⟩
    change (∃ σ : Nat → GTerm, a = (groundPattern x).bind σ ∧ b = (groundPattern y).bind σ ∧
        ∀ c ∈ ([] : Store), c.bind σ ∈ M) ∨ (a, b) ∈ ps ↔ (a, b) ∈ (x, y) :: ps
    simp only [groundPattern_bind, List.not_mem_nil, false_implies, implies_true, and_true,
      List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨_, h⟩ | h)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl ⟨fun _ => Term.sym "", h⟩
      · exact Or.inr h

theorem pairs_groundRelation (P : Program) (ps : List GroundPair) :
    P.pairs (groundRelation ps) = (ps.toFinset : Set GroundPair) := by
  change denoteAt P.sorts.interp (P.meaningAt P.sorts.interp) (groundRelation ps) = _
  rw [denoteAt_groundRelation]
  ext p
  simp

/-- Outgoing products can be supplied by any index whose lookup is exact.
Each pending pair fixes the left coordinate and reads the adjacency row of
its right coordinate. -/
def next (lookup : GTerm → Finset GTerm) (p : GroundPair) : Finset GroundPair :=
  (lookup p.2).image fun y => (p.1, y)

theorem mem_next {lookup : GTerm → Finset GTerm} {p q : GroundPair} :
    q ∈ next lookup p ↔ q.1 = p.1 ∧ q.2 ∈ lookup p.2 := by
  obtain ⟨px, py⟩ := p
  obtain ⟨qx, qy⟩ := q
  simp only [next, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hy, hx, rfl⟩
    exact ⟨hx.symm, hy⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨qy, hy, rfl, rfl⟩

/-- Adjacency read from an explicit finite edge relation. -/
def edgeLookup (edge : Finset GroundPair) (x : GTerm) : Finset GTerm :=
  (edge.filter fun p => p.1 = x).image Prod.snd

@[simp] theorem mem_edgeLookup {edge : Finset GroundPair} {x y : GTerm} :
    y ∈ edgeLookup edge x ↔ (x, y) ∈ edge := by
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, hv, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨huv, rfl⟩ := Finset.mem_filter.mp hv
    exact huv
  · intro h
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

/-- No recursive derivation changes its seed's first coordinate. Its second
coordinate comes from the seed or an edge target. -/
def carrier (seed edge : Finset GroundPair) : Finset GroundPair :=
  (seed.image Prod.fst) ×ˢ ((seed ∪ edge).image Prod.snd)

theorem carrier_closed {seed edge : Finset GroundPair} {lookup : GTerm → Finset GTerm}
    (hlookup : ∀ {x y}, y ∈ lookup x → (x, y) ∈ edge) :
    Table.Closed (SemiNaive.unary (next lookup)) seed (carrier seed edge) := by
  constructor
  · intro p hp
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ (Finset.mem_union_left _ hp)⟩
  · intro q hq
    change q ∈ (carrier seed edge).biUnion (next lookup) at hq
    obtain ⟨p, hp, hpq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hp₁, _⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := mem_next.mp hpq
    have he : (p.2, q.2) ∈ edge := hlookup hq₂
    exact Finset.mem_product.mpr
      ⟨hq₁ ▸ hp₁, Finset.mem_image.mpr ⟨(p.2, q.2), Finset.mem_union_right _ he, rfl⟩⟩

/-- Saturate using the caller's adjacency lookup. An exact lookup makes this
delegate's result independent of the index's representation. -/
def saturate (seed edge : Finset GroundPair) (lookup : GTerm → Finset GTerm) :
    Finset GroundPair :=
  (Table.saturate (SemiNaive.unary (next lookup)) seed (carrier seed edge)).known

theorem mem_saturate_iff_reach {seed edge : Finset GroundPair}
    {lookup : GTerm → Finset GTerm} (hlookup : ∀ x y, y ∈ lookup x ↔ (x, y) ∈ edge)
    (p : GroundPair) : p ∈ saturate seed edge lookup ↔
      Reach (seed : Set GroundPair) (edge : Set GroundPair) p := by
  rw [saturate, SemiNaive.unary_saturate_iff_reach (carrier_closed (fun h => (hlookup _ _).1 h))]
  constructor
  · intro h
    induction h with
    | seed hf => exact .seed hf
    | @step f g _ hstep ih =>
      obtain ⟨hf, hg⟩ := mem_next.mp hstep
      obtain ⟨fx, fy⟩ := f
      obtain ⟨gx, gy⟩ := g
      change gx = fx at hf
      subst gx
      exact .step ih ((hlookup fy gy).1 hg)
  · intro h
    induction h with
    | seed hf => exact .seed hf
    | step _ he ih => exact .step ih (mem_next.mpr ⟨rfl, (hlookup _ _).2 he⟩)

/-- An exact finite table for a source definition with certified finite
call-free seed and edge denotations. -/
theorem pairs_eq_saturate_of_finite {P : Program} {name : Name} {seed edge : Rel}
    {seedFacts edgeFacts : Finset GroundPair} {lookup : GTerm → Finset GTerm}
    (hbody : P.body name = .or seed (.seq (.call name) edge))
    (hseed : seed.CallFree) (hedge : edge.CallFree)
    (hs : P.pairs seed = (seedFacts : Set GroundPair))
    (he : P.pairs edge = (edgeFacts : Set GroundPair))
    (hlookup : ∀ x y, y ∈ lookup x ↔ (x, y) ∈ edgeFacts) :
    P.pairs (.call name) = (saturate seedFacts edgeFacts lookup : Set GroundPair) := by
  rw [pairs_call_eq_reach hbody hseed hedge, hs, he]
  ext p
  exact (mem_saturate_iff_reach hlookup p).symm

/-- A source-level instance of the finite specialization with an executable
adjacency read over the explicit edge relation. -/
theorem pairs_eq_saturate {P : Program} {name : Name} (seed edge : List GroundPair)
    (hbody : P.body name = .or (groundRelation seed) (.seq (.call name) (groundRelation edge))) :
    P.pairs (.call name) =
      (saturate seed.toFinset edge.toFinset (edgeLookup edge.toFinset) : Set GroundPair) :=
  pairs_eq_saturate_of_finite hbody (groundRelation_callFree seed) (groundRelation_callFree edge)
    (pairs_groundRelation P seed) (pairs_groundRelation P edge) (fun _ _ => mem_edgeLookup)

end RwLog.Optimized.Closure
