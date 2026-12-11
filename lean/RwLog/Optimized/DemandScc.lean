import RwLog.Optimized.Table
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Relation

/-!
# Completion for finite unary demand components

Finite dependency rows are compiled into mutual-reachability components.
A component can close empty when its members have no seed and every
outgoing dependency already has an exact empty report. Dependencies
inside the component share the pending completion obligation.
-/

namespace RwLog.Optimized.DemandScc

open Relation

abbrev Key (size : Nat) := Fin size
abbrev Edges (size : Nat) := Key size → Finset (Key size)

variable {size : Nat}

def Edge (edges : Edges size) (goal dependency : Key size) : Prop :=
  dependency ∈ edges goal

def reachable (edges : Edges size) (goal : Key size) : Finset (Key size) :=
  (Table.saturate (SemiNaive.unary edges) {goal} Finset.univ).known

theorem reachable_exact (edges : Edges size) (goal dependency : Key size) :
    dependency ∈ reachable edges goal ↔ ReflTransGen (Edge edges) goal dependency := by
  have closed : Table.Closed (SemiNaive.unary edges) {goal} Finset.univ := by
    simp [Table.Closed]
  rw [reachable, SemiNaive.unary_saturate_iff_reach closed]
  constructor
  · intro h
    induction h with
    | seed hs =>
      have he := Finset.mem_singleton.mp hs
      rw [he]
    | step _ edge ih => exact ih.tail edge
  · intro h
    induction h with
    | refl => exact .seed (Finset.mem_singleton_self _)
    | tail _ edge ih => exact .step ih edge

def reachRows (edges : Edges size) : Vector (Finset (Key size)) size :=
  Vector.ofFn (reachable edges)

def component (rows : Vector (Finset (Key size)) size) (goal : Key size) : Finset (Key size) :=
  rows[goal].filter (fun dep => goal ∈ rows[dep])

theorem component_exact (edges : Edges size) (goal dependency : Key size) :
    dependency ∈ component (reachRows edges) goal ↔
      ReflTransGen (Edge edges) goal dependency ∧ ReflTransGen (Edge edges) dependency goal := by
  rw [component, Finset.mem_filter]
  simp [reachRows, reachable_exact]

theorem component_contains_goal (edges : Edges size) (goal : Key size) :
    goal ∈ component (reachRows edges) goal :=
  (component_exact edges goal goal).mpr ⟨.refl, .refl⟩

theorem component_same (edges : Edges size) {goal dependency : Key size}
    (member : dependency ∈ component (reachRows edges) goal) :
    component (reachRows edges) dependency = component (reachRows edges) goal := by
  ext endpoint
  simp only [component_exact] at member ⊢
  exact ⟨fun ⟨first, back⟩ => ⟨member.1.trans first, back.trans member.2⟩,
    fun ⟨first, back⟩ => ⟨member.2.trans first, back.trans member.1⟩⟩

def Productive (edges : Edges size) (seeded : Finset (Key size)) (goal : Key size) : Prop :=
  ∃ source ∈ seeded, ReflTransGen (Edge edges) goal source

theorem productive_unfold (edges : Edges size) (seeded : Finset (Key size)) (goal : Key size) :
    Productive edges seeded goal ↔ goal ∈ seeded ∨
      ∃ dependency ∈ edges goal, Productive edges seeded dependency := by
  constructor
  · rintro ⟨source, hs, path⟩
    rcases path.cases_head with he | ⟨dependency, edge, rest⟩
    · exact Or.inl (he ▸ hs)
    · exact Or.inr ⟨dependency, edge, source, hs, rest⟩
  · rintro (seed | ⟨dependency, edge, source, seed, path⟩)
    · exact ⟨goal, seed, .refl⟩
    · exact ⟨source, seed, path.head edge⟩

def closeEmpty (edges : Edges size) (rows : Vector (Finset (Key size)) size)
    (seeded closed : Finset (Key size)) (goal : Key size) : Bool :=
  let members := component rows goal
  decide (∀ member ∈ members, member ∉ seeded ∧
    ∀ dep ∈ edges member, dep ∈ members ∨ dep ∈ closed)

theorem closeEmpty_check (edges : Edges size) (rows : Vector (Finset (Key size)) size)
    (seeded closed : Finset (Key size)) (goal : Key size) :
    closeEmpty edges rows seeded closed goal = true ↔
      ∀ member ∈ component rows goal, member ∉ seeded ∧
        ∀ dep ∈ edges member, dep ∈ component rows goal ∨ dep ∈ closed := by
  simp [closeEmpty]

/-- An accepted component can be completed as one empty operation,
including when any member's individual dependency list has a cycle. -/
theorem closeEmpty_sound (edges : Edges size) (seeded closed : Finset (Key size))
    (goal : Key size) (outsideSound : ∀ k ∈ closed, ¬ Productive edges seeded k)
    (checked : closeEmpty edges (reachRows edges) seeded closed goal = true) :
    ∀ member ∈ component (reachRows edges) goal, ¬ Productive edges seeded member := by
  have localCheck := (closeEmpty_check edges (reachRows edges) seeded closed goal).mp checked
  intro member hmember productive
  obtain ⟨source, hs, path⟩ := productive
  have pathClosed :
      ∀ endpoint, ReflTransGen (Edge edges) member endpoint →
        endpoint ∈ component (reachRows edges) goal ∨ ¬ Productive edges seeded endpoint := by
    intro endpoint run
    induction run with
    | refl => exact Or.inl hmember
    | @tail before next _ edge ih =>
      rcases ih with earlier | impossible
      · have frontier := (localCheck before earlier).2 next edge
        exact frontier.imp_right (outsideSound next)
      · exact Or.inr fun ⟨final, hf, rest⟩ => impossible ⟨final, hf, rest.head edge⟩
  rcases pathClosed source path with internal | impossible
  · exact (localCheck source internal).1 hs
  · exact impossible ⟨source, hs, .refl⟩

theorem closeEmpty_goal (edges : Edges size) (seeded closed : Finset (Key size))
    (goal : Key size) (outsideSound : ∀ k ∈ closed, ¬ Productive edges seeded k)
    (checked : closeEmpty edges (reachRows edges) seeded closed goal = true) :
    ¬ Productive edges seeded goal :=
  closeEmpty_sound edges seeded closed goal outsideSound checked goal (component_contains_goal edges goal)

structure Compiled (edges : Edges size) where
  rows : Vector (Finset (Key size)) size
  exact : rows = reachRows edges

def compile (edges : Edges size) : Compiled edges :=
  ⟨reachRows edges, rfl⟩

def Compiled.tryEmpty {edges : Edges size} (compiled : Compiled edges)
    (seeded closed : Finset (Key size)) (goal : Key size) : Bool :=
  closeEmpty edges compiled.rows seeded closed goal

theorem Compiled.tryEmpty_sound {edges : Edges size} (compiled : Compiled edges)
    (seeded closed : Finset (Key size)) (goal : Key size)
    (outsideSound : ∀ k ∈ closed, ¬ Productive edges seeded k)
    (checked : compiled.tryEmpty seeded closed goal = true) :
    ¬ Productive edges seeded goal := by
  apply closeEmpty_goal edges seeded closed goal outsideSound
  simpa only [Compiled.tryEmpty, compiled.exact] using checked

private def twoCycle : Edges 2 := fun key => {if key = 0 then 1 else 0}
private def outsideCycle : Edges 3 := fun key =>
  if key = 0 then {1, 2} else if key = 1 then {0} else ∅

#guard (component (reachRows twoCycle) 0).card == 2
#guard closeEmpty twoCycle (reachRows twoCycle) ∅ ∅ 0
#guard !(closeEmpty twoCycle (reachRows twoCycle) {1} ∅ 0)
#guard !(closeEmpty outsideCycle (reachRows outsideCycle) ∅ ∅ 0)
#guard closeEmpty outsideCycle (reachRows outsideCycle) ∅ {2} 0
#guard (compile twoCycle).tryEmpty ∅ ∅ 0

end RwLog.Optimized.DemandScc
