import Mathlib.Data.List.FinRange
import Mathlib.Logic.Relation

/-!
# Finite equivalence partitions

A dense vector stores one representative per vertex. An edge merges the
classes of its endpoints by redirecting the larger representative to the
smaller one. The vector denotes the least equivalence closure of the edges.
-/

namespace RwLog.Optimized.EquivalencePartition

abbrev Edge (n : Nat) := Fin n × Fin n
abbrev Partition (n : Nat) := Vector (Fin n) n

variable {n : Nat}

/-- This is equivalence closure on explicit edges, including both directions
of each edge and all reflexive pairs on the carrier. -/
def Equivalent (edges : List (Edge n)) : Fin n → Fin n → Prop :=
  Relation.EqvGen fun a b => (a, b) ∈ edges

abbrev Same (partition : Partition n) (a b : Fin n) : Prop := partition[a] = partition[b]

def sameClass (partition : Partition n) (a b : Fin n) : Bool := decide (Same partition a b)

@[simp] theorem sameClass_exact (partition : Partition n) (a b : Fin n) :
    sameClass partition a b = true ↔ Same partition a b := by
  simp [sameClass]

def singleton (n : Nat) : Partition n := Vector.ofFn id

@[simp] theorem singleton_get (vertex : Fin n) : (singleton n)[vertex] = vertex := by
  simp [singleton]

/-- Change just the representative of the merged-away class. -/
def redirect (partition : Partition n) (old replacement : Fin n) : Partition n :=
  partition.map fun r => if r = old then replacement else r

@[simp] theorem redirect_get (partition : Partition n) (old replacement vertex : Fin n) :
    (redirect partition old replacement)[vertex] = (if partition[vertex] = old then replacement else partition[vertex]) := by
  simp [redirect]

/-- A redundant edge does not scan the representative vector. -/
def merge (partition : Partition n) (edge : Edge n) : Partition n :=
  let a := partition[edge.1]
  let b := partition[edge.2]
  if a = b then partition else
    if a < b then redirect partition b a else redirect partition a b

private theorem redirect_value_eq (a b old replacement : Fin n) :
    (if a = old then replacement else a) = (if b = old then replacement else b) ↔
      a = b ∨ (a = old ∧ b = replacement) ∨ (a = replacement ∧ b = old) := by
  by_cases ha : a = old <;> by_cases hb : b = old
  · subst a
    subst b
    simp
  · subst a
    rw [ite_eq_left rfl, ite_eq_right hb]
    constructor
    · exact fun h => Or.inr (Or.inl ⟨rfl, h.symm⟩)
    · rintro (h | ⟨_, h⟩ | ⟨_, h⟩)
      · exact (hb h.symm).elim
      · exact h.symm
      · exact (hb h).elim
  · subst b
    rw [ite_eq_right ha, ite_eq_left rfl]
    constructor
    · exact fun h => Or.inr (Or.inr ⟨h, rfl⟩)
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · exact (ha h).elim
      · exact (ha h).elim
      · exact h
  · rw [ite_eq_right ha, ite_eq_right hb]
    constructor
    · exact Or.inl
    · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
      · exact h
      · exact (ha h).elim
      · exact (hb h).elim

private theorem redirect_eq (partition : Partition n) (old replacement x y : Fin n) :
    Same (redirect partition old replacement) x y ↔ Same partition x y ∨
      (partition[x] = old ∧ partition[y] = replacement) ∨
      (partition[x] = replacement ∧ partition[y] = old) := by
  unfold Same
  rw [redirect_get, redirect_get]
  exact redirect_value_eq _ _ _ _

private theorem merge_preserves {partition : Partition n} {edge : Edge n} {a b : Fin n}
    (h : Same partition a b) : Same (merge partition edge) a b := by
  unfold merge
  dsimp only
  split
  · exact h
  · split <;> exact (redirect_eq _ _ _ _ _).mpr (Or.inl h)

private theorem merge_contains (partition : Partition n) (edge : Edge n) :
    Same (merge partition edge) edge.1 edge.2 := by
  unfold merge
  dsimp only
  split
  · assumption
  · split
    · exact (redirect_eq _ _ _ _ _).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact (redirect_eq _ _ _ _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))

private theorem merge_sound {r : Fin n → Fin n → Prop} (hr : Equivalence r)
    (partition : Partition n) (edge : Edge n) (old : ∀ a b, Same partition a b → r a b)
    (hedge : r edge.1 edge.2) (a b : Fin n) (h : Same (merge partition edge) a b) : r a b := by
  unfold merge at h
  dsimp only at h
  split at h
  · exact old _ _ h
  · split at h
    · rcases (redirect_eq _ _ _ _ _).mp h with same | ⟨hax, hby⟩ | ⟨hax, hby⟩
      · exact old _ _ same
      · exact hr.trans (old _ _ hax) (hr.trans (hr.symm hedge) (old _ _ hby.symm))
      · exact hr.trans (old _ _ hax) (hr.trans hedge (old _ _ hby.symm))
    · rcases (redirect_eq _ _ _ _ _).mp h with same | ⟨hax, hby⟩ | ⟨hax, hby⟩
      · exact old _ _ same
      · exact hr.trans (old _ _ hax) (hr.trans hedge (old _ _ hby.symm))
      · exact hr.trans (old _ _ hax) (hr.trans (hr.symm hedge) (old _ _ hby.symm))

structure Build (n : Nat) where
  partition : Partition n
  work : Nat

/-- One edge visit, plus one scan of the carrier when two classes merge. -/
def visit (build : Build n) (edge : Edge n) : Build n :=
  ⟨merge build.partition edge, build.work + 1 + (if Same build.partition edge.1 edge.2 then 0 else n)⟩

def compileCounted (edges : List (Edge n)) : Build n :=
  edges.foldl visit ⟨singleton n, n⟩

def compile (edges : List (Edge n)) : Partition n := (compileCounted edges).partition

private theorem all_merges_sound {r : Fin n → Fin n → Prop} (hr : Equivalence r)
    (edges : List (Edge n)) (initial : Build n)
    (old : ∀ a b, Same initial.partition a b → r a b)
    (hedge : ∀ edge ∈ edges, r edge.1 edge.2) :
    ∀ a b, Same (edges.foldl visit initial).partition a b → r a b := by
  induction edges generalizing initial with
  | nil => exact old
  | cons edge rest ih =>
    exact ih (visit initial edge)
      (merge_sound hr initial.partition edge old (hedge edge (List.mem_cons_self)))
      (fun next h => hedge next (List.mem_cons_of_mem edge h))

private theorem all_merges_preserve (edges : List (Edge n)) (initial : Build n) {a b : Fin n}
    (h : Same initial.partition a b) : Same (edges.foldl visit initial).partition a b := by
  induction edges generalizing initial with
  | nil => exact h
  | cons edge rest ih => exact ih (visit initial edge) (merge_preserves h)

private theorem all_edges_present (edges : List (Edge n)) (initial : Build n) {edge : Edge n} (h : edge ∈ edges) :
    Same (edges.foldl visit initial).partition edge.1 edge.2 := by
  induction edges generalizing initial with
  | nil => contradiction
  | cons next rest ih =>
    rcases List.mem_cons.mp h with rfl | hrest
    · exact all_merges_preserve rest (visit initial edge) (merge_contains initial.partition edge)
    · exact ih (visit initial next) hrest

/-- Equality of compiled representatives is exact for the least
reflexive, symmetric, transitive relation containing the input edges. -/
theorem same_exact (edges : List (Edge n)) (a b : Fin n) :
    Same (compile edges) a b ↔ Equivalent edges a b := by
  constructor
  · have hr : Equivalence (Equivalent edges) :=
      ⟨fun x => .refl x, fun h => .symm _ _ h, fun h₁ h₂ => .trans _ _ _ h₁ h₂⟩
    exact all_merges_sound hr edges ⟨singleton n, n⟩
      (fun x y hxy => by
        change (singleton n)[x] = (singleton n)[y] at hxy
        rw [singleton_get, singleton_get] at hxy
        cases hxy
        exact .refl _)
      (fun edge he => .rel _ _ he) a b
  · intro h
    induction h with
    | rel x y he => exact all_edges_present edges ⟨singleton n, n⟩ (edge := (x, y)) he
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

theorem compile_membership (edges : List (Edge n)) (a b : Fin n) :
    sameClass (compile edges) a b = true ↔ Equivalent edges a b :=
  (sameClass_exact _ _ _).trans (same_exact _ _ _)

theorem compileCounted_append_edge (edges : List (Edge n)) (edge : Edge n) :
    compileCounted (edges ++ [edge]) = visit (compileCounted edges) edge := by
  simp [compileCounted, List.foldl_append]

/-- Each representative belongs to its own class and is no larger than
any vertex assigned to it. -/
structure Canonical (partition : Partition n) : Prop where
  fixed : ∀ x : Fin n, partition.get (partition.get x) = partition.get x
  below : ∀ x : Fin n, partition.get x ≤ x

private theorem redirect_canonical {partition : Partition n} (h : Canonical partition)
    (old replacement : Fin n) (hRep : partition.get replacement = replacement) (hLower : replacement < old) :
    Canonical (redirect partition old replacement) := by
  have get_redirect (vertex : Fin n) : (redirect partition old replacement).get vertex =
      (if partition.get vertex = old then replacement else partition.get vertex) :=
    redirect_get partition old replacement vertex
  constructor
  · intro x
    by_cases hx : partition.get x = old
    · rw [get_redirect x, ite_eq_left hx, get_redirect replacement, hRep, ite_eq_right hLower.ne]
    · rw [get_redirect x, ite_eq_right hx, get_redirect (partition.get x), h.fixed x, ite_eq_right hx]
  · intro x
    rw [get_redirect x]
    split
    · rename_i hx
      exact hLower.le.trans (hx ▸ h.below x)
    · exact h.below x

private theorem merge_canonical (partition : Partition n) (edge : Edge n) (h : Canonical partition) :
    Canonical (merge partition edge) := by
  unfold merge
  dsimp only
  split
  · exact h
  · rename_i hDifferent
    split
    · rename_i hLower
      exact redirect_canonical h _ _ (h.fixed edge.1) hLower
    · rename_i hNotLower
      exact redirect_canonical h _ _ (h.fixed edge.2) (lt_of_le_of_ne (le_of_not_gt hNotLower) (Ne.symm hDifferent))

private theorem fold_canonical (edges : List (Edge n)) (initial : Build n) (h : Canonical initial.partition) :
    Canonical (edges.foldl visit initial).partition := by
  induction edges generalizing initial with
  | nil => exact h
  | cons edge rest ih => exact ih (visit initial edge) (merge_canonical initial.partition edge h)

theorem compile_canonical (edges : List (Edge n)) : Canonical (compile edges) := by
  refine fold_canonical edges ⟨singleton n, n⟩ ⟨?_, ?_⟩
  · intro x
    exact singleton_get ((singleton n)[x])
  · intro x
    calc
      (singleton n).get x = x := singleton_get x
      _ ≤ x := le_rfl

theorem representative_minimum (edges : List (Edge n)) (root : Fin n) :
    Equivalent edges root (compile edges)[root] ∧
      ∀ member, Equivalent edges root member → (compile edges)[root] ≤ member := by
  have hc := compile_canonical edges
  constructor
  · exact (same_exact edges root _).mp (hc.fixed root).symm
  · intro member h
    rw [(same_exact _ _ _).mpr h]
    exact hc.below member

private theorem fold_work (edges : List (Edge n)) (initial : Build n) :
    (edges.foldl visit initial).work ≤ initial.work + edges.length * (n + 1) := by
  induction edges generalizing initial with
  | nil => simp
  | cons edge rest ih =>
    have hs : (visit initial edge).work ≤ initial.work + (n + 1) := by
      dsimp only [visit]
      split <;> omega
    change (rest.foldl visit (visit initial edge)).work ≤ initial.work + (rest.length + 1) * (n + 1)
    have hh := ih (visit initial edge)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Initialization scans `n` slots. Each edge adds at most one visit and
one scan of those `n` slots. -/
theorem compile_work (edges : List (Edge n)) :
    (compileCounted edges).work ≤ n + edges.length * (n + 1) :=
  fold_work edges ⟨singleton n, n⟩

/-- Enumerate the part of the selected class that satisfies `keep`. -/
def membersWhere (partition : Partition n) (root : Fin n) (keep : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter fun y => sameClass partition root y && keep y

def members (partition : Partition n) (root : Fin n) : List (Fin n) :=
  membersWhere partition root (fun _ => true)

@[simp] theorem mem_membersWhere (partition : Partition n) (root y : Fin n) (keep : Fin n → Bool) :
    y ∈ membersWhere partition root keep ↔ Same partition root y ∧ keep y = true := by
  simp [membersWhere, List.mem_finRange]

@[simp] theorem mem_members (partition : Partition n) (root y : Fin n) :
    y ∈ members partition root ↔ Same partition root y := by
  simp [members]

theorem member_projection_exact (edges : List (Edge n)) (root y : Fin n) (keep : Fin n → Bool) :
    y ∈ membersWhere (compile edges) root keep ↔ Equivalent edges root y ∧ keep y = true := by
  rw [mem_membersWhere, same_exact]

theorem members_nodup (partition : Partition n) (root : Fin n) : (members partition root).Nodup :=
  (List.nodup_finRange n).filter _

/-- The member scan tests one vertex at each carrier position. -/
theorem member_scan_length (n : Nat) : (List.finRange n).length = n := List.length_finRange

end RwLog.Optimized.EquivalencePartition
