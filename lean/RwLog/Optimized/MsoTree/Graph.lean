import RwLog.Optimized.MsoTree.Formula
import RwLog.Optimized.Table
import Mathlib.Data.Fintype.Prod

/-!
# Checked ranked output of a finite MSO interpretation

Validation checks label, arity, edge position, parent and root constraints.
A finite worklist certifies that every labeled copy is reachable from the root.
-/

namespace RwLog.Optimized.MsoTree

abbrev Vertex (copies size : Nat) := Fin copies × Fin size

namespace Relations

variable {labels copies slots size : Nat} (graph : Relations labels copies slots size)

abbrev Active (node : Vertex copies size) : Prop := ∃ label, graph.label node label = true

abbrev Edge (parent child : Vertex copies size) : Prop := ∃ slot, graph.child slot parent child = true

inductive Reach (root : Vertex copies size) : Vertex copies size → Prop where
  | start : Reach root root
  | extend {parent child : Vertex copies size} (previous : Reach root parent) (edge : graph.Edge parent child) : Reach root child

private def successors (source : Finset (Vertex copies size)) : Finset (Vertex copies size) :=
  source.biUnion fun parent => Finset.univ.filter (graph.Edge parent)

private theorem mem_successors {source : Finset (Vertex copies size)} {child : Vertex copies size} :
    child ∈ graph.successors source ↔ ∃ parent ∈ source, graph.Edge parent child := by
  simp [successors]

private def transition : SemiNaive (Vertex copies size) where
  full := graph.successors
  delta := fun _ fresh => graph.successors fresh
  mono h := by
    intro child found
    obtain ⟨parent, source, edge⟩ := graph.mem_successors.mp found
    exact graph.mem_successors.mpr ⟨parent, h source, edge⟩
  exact_delta := by
    intro old fresh
    ext child
    simp only [Finset.mem_union, graph.mem_successors]
    constructor
    · rintro ⟨parent, mem | mem, edge⟩
      · exact Or.inl ⟨parent, mem, edge⟩
      · exact Or.inr ⟨parent, mem, edge⟩
    · rintro (⟨parent, mem, edge⟩ | ⟨parent, mem, edge⟩)
      · exact ⟨parent, Or.inl mem, edge⟩
      · exact ⟨parent, Or.inr mem, edge⟩

def reachable (root : Vertex copies size) : Finset (Vertex copies size) :=
  (Table.saturate graph.transition {root} Finset.univ).known

theorem mem_reachable (root node : Vertex copies size) :
    node ∈ graph.reachable root ↔ graph.Reach root node := by
  unfold reachable
  have carrier : Table.Closed graph.transition {root} Finset.univ :=
    ⟨Finset.subset_univ _, Finset.subset_univ _⟩
  refine Table.mem_saturate_iff carrier (graph.Reach root) ?_ ?_ ?_ node
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact .start
  · intro nodes hm x found
    obtain ⟨parent, source, edge⟩ := graph.mem_successors.mp found
    exact .extend (hm parent source) edge
  · intro closed h x reach
    induction reach with
    | start => exact h.1 (Finset.mem_singleton_self root)
    | extend _ edge ih => exact h.2 (graph.mem_successors.mpr ⟨_, ih, edge⟩)

abbrev Local (arity : Fin labels → Nat) : Prop :=
  (∀ x a b, graph.label x a = true → graph.label x b = true → a = b) ∧
  (∀ x a, graph.label x a = true → arity a ≤ slots ∧
    ∀ slot : Fin slots, (slot.val < arity a → ∃ y, graph.child slot x y = true)) ∧
  (∀ slot x y, graph.child slot x y = true → graph.Active x ∧ graph.Active y ∧
    ∀ a, graph.label x a = true → slot.val < arity a) ∧
  (∀ slot x y z, graph.child slot x y = true → graph.child slot x z = true → y = z) ∧
  ∀ slot other x y z, graph.child slot x z = true → graph.child other y z = true → x = y ∧ slot = other

abbrev Root (candidate : Vertex copies size) : Prop :=
  graph.Active candidate ∧ ∀ parent slot, graph.child slot parent candidate = false

structure Ranked (arity : Fin labels → Nat) (root : Vertex copies size) : Prop where
  localRules : graph.Local arity
  rootRules : graph.Root root
  connected : ∀ node, graph.Active node → graph.Reach root node

private def rootCheck (candidate : Vertex copies size) : Bool :=
  decide (graph.Root candidate ∧ ∀ node, graph.Active node → node ∈ graph.reachable candidate)

private def vertices (copies size : Nat) : List (Vertex copies size) :=
  (List.finRange copies).flatMap fun c => (List.finRange size).map fun x => (c, x)

set_option synthInstance.maxSize 512 in
private instance localDecidable (arity : Fin labels → Nat) : Decidable (graph.Local arity) := by
  unfold Local
  infer_instance

def check (arity : Fin labels → Nat) : Option (Vertex copies size) :=
  if graph.Local arity then (vertices copies size).find? graph.rootCheck else none

theorem check_sound (arity : Fin labels → Nat) {root : Vertex copies size} (returned : graph.check arity = some root) :
    graph.Ranked arity root := by
  unfold check at returned
  split at returned
  · rename_i localRules
    have passes : graph.rootCheck root = true := List.find?_some returned
    have valid : graph.Root root ∧ ∀ node, graph.Active node → node ∈ graph.reachable root := of_decide_eq_true passes
    obtain ⟨rootRules, connected⟩ := valid
    exact ⟨localRules, rootRules, fun node active => (graph.mem_reachable root node).mp (connected node active)⟩
  · simp at returned

theorem check_some_iff (arity : Fin labels → Nat) :
    (∃ root, graph.check arity = some root) ↔ ∃ root, graph.Ranked arity root := by
  constructor
  · rintro ⟨root, result⟩
    exact ⟨root, graph.check_sound arity result⟩
  · rintro ⟨root, localRules, rootRules, connected⟩
    rw [check, ite_eq_left localRules]
    have runs : graph.rootCheck root = true := decide_eq_true ⟨rootRules,
      fun node active => (graph.mem_reachable root node).mpr (connected node active)⟩
    cases result : (vertices copies size).find? graph.rootCheck with
    | none =>
      have absent := (List.find?_eq_none.mp result) root (by cases root; simp [vertices])
      exact False.elim (absent runs)
    | some answer => exact ⟨answer, rfl⟩

inductive PathLength (root : Vertex copies size) : Vertex copies size → Nat → Prop where
  | start : PathLength root root 0
  | extend {parent child : Vertex copies size} {length : Nat}
      (path : PathLength root parent length) (edge : graph.Edge parent child) : PathLength root child (length + 1)

private theorem path_length {root node : Vertex copies size} (path : graph.Reach root node) :
    ∃ length, graph.PathLength root node length := by
  induction path with
  | start => exact ⟨0, .start⟩
  | extend _ edge ih =>
    obtain ⟨length, prefixPath⟩ := ih
    exact ⟨length + 1, .extend prefixPath edge⟩

private theorem append_path {root middle last : Vertex copies size} {first second : Nat}
    (prefixPath : graph.PathLength root middle first) (suffixPath : graph.PathLength middle last second) :
    graph.PathLength root last (first + second) := by
  induction suffixPath with
  | start => exact prefixPath
  | extend _ edge ih => exact .extend ih edge

private theorem no_edge_to_root {root parent : Vertex copies size} (isRoot : graph.Root root)
    (edge : graph.Edge parent root) : False := by
  obtain ⟨position, present⟩ := edge
  rw [isRoot.2 parent position] at present
  contradiction

theorem Ranked.path_length_unique {arity : Fin labels → Nat} {root node : Vertex copies size}
    (ranked : graph.Ranked arity root) {first second : Nat}
    (left : graph.PathLength root node first) (right : graph.PathLength root node second) : first = second := by
  induction left generalizing second with
  | start =>
    cases right with
    | start => rfl
    | extend _ edge => exact False.elim (graph.no_edge_to_root ranked.rootRules edge)
  | @extend parent child length path edge ih =>
    cases right with
    | start => exact False.elim (graph.no_edge_to_root ranked.rootRules edge)
    | @extend other _ otherLength otherPath otherEdge =>
      obtain ⟨slot, he⟩ := edge
      obtain ⟨otherSlot, ho⟩ := otherEdge
      have parents := (ranked.localRules.2.2.2.2 slot otherSlot parent other child he ho).1
      subst other
      exact congrArg (· + 1) (ih otherPath)

/-- Every active vertex has a unique depth from its root and lies on no positive cycle. -/
theorem Ranked.no_cycle {arity : Fin labels → Nat} {root node : Vertex copies size}
    (ranked : graph.Ranked arity root) (active : graph.Active node) {length : Nat}
    (cycle : graph.PathLength node node length) : length = 0 := by
  obtain ⟨depth, fromRoot⟩ := graph.path_length (ranked.connected node active)
  have same := Ranked.path_length_unique graph ranked fromRoot (graph.append_path fromRoot cycle)
  omega

theorem Ranked.root_unique {arity : Fin labels → Nat} {root other : Vertex copies size}
    (ranked : graph.Ranked arity root) (candidate : graph.Root other) : root = other := by
  obtain ⟨depth, path⟩ := graph.path_length (ranked.connected other candidate.1)
  cases path with
  | start => rfl
  | extend _ edge => exact False.elim (graph.no_edge_to_root candidate edge)

end Relations

end RwLog.Optimized.MsoTree
