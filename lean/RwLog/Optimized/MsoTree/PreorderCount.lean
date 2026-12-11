import RwLog.Optimized.MsoTree.PreorderIndexed
import Mathlib.Order.Interval.Finset.Fin

/-! Reduce ranked output mismatches to label disagreements at equal predecessor counts. -/

namespace RwLog.Optimized.MsoTree.Relations

open MacroTree

variable {labels copies slots size : Nat} (graph : Relations labels copies slots size)

/-- The active vertices satisfying the MSO preorder formula before a given vertex. -/
noncomputable def preorderPredecessors (node : Vertex copies size) : Finset (Vertex copies size) := by
  classical
  exact Finset.univ.filter fun candidate => graph.Active candidate ∧
    (Formula.preorderBefore (Symbol := Fin labels) (sets := 0) slots (0 : Fin 2) 1).HoldsOn graph.structure
      (Fin.cons candidate (Fin.cons node Fin.elim0)) Fin.elim0

theorem reconstruct_predecessor_count {arity : Fin labels → Nat} {tree : Tree arity} {root : Vertex copies size}
    (checked : graph.check arity = some root) (reconstructed : graph.reconstruct arity = some tree)
    (index : Fin tree.addresses.length) :
    (graph.preorderPredecessors (graph.atIndex root tree index)).card = index.val := by
  classical
  have ranked := graph.check_sound arity checked
  have built := reconstructed
  rw [reconstruct, checked, Option.bind_some] at built
  have view := Ranked.buildAt_finiteView graph ranked built
  have positions (candidate : Fin tree.addresses.length) : candidate ∈ Finset.Iio index ↔
      graph.atIndex root tree candidate ∈ graph.preorderPredecessors (graph.atIndex root tree index) := by
    have active : graph.Active (graph.atIndex root tree candidate) := view.active candidate
    simp only [Finset.mem_Iio, preorderPredecessors, Finset.mem_filter, Finset.mem_univ,
      graph.reconstruct_preorder_index checked reconstructed, active, true_and]
    rfl
  have same : (Finset.Iio index).card = (graph.preorderPredecessors (graph.atIndex root tree index)).card := by
    apply Finset.card_nbij (graph.atIndex root tree)
    · exact fun j member => (positions j).mp member
    · exact view.unique.injOn
    · intro node member
      have active : graph.Active node := (Finset.mem_filter.mp member).2.1
      obtain ⟨j, rfl⟩ := view.covers node active
      exact ⟨j, (positions j).mpr member, rfl⟩
  exact same.symm.trans (Fin.card_Iio index)

private theorem reconstructed_label {arity : Fin labels → Nat} {tree : Tree arity} {root : Vertex copies size}
    (checked : graph.check arity = some root) (reconstructed : graph.reconstruct arity = some tree)
    (i : Fin tree.addresses.length) (name : Fin labels) :
    tree.preorderWord[i.val]'(by rw [tree.preorderWord_length]; exact i.isLt) = name ↔
      graph.label (graph.atIndex root tree i) name = true := by
  obtain ⟨another, hRoot, atIndex⟩ := graph.reconstruct_preorder_label reconstructed
  obtain rfl : another = root := Option.some.inj (hRoot.symm.trans checked)
  exact atIndex i name

variable {copies₂ slots₂ size₂ : Nat} (other : Relations labels copies₂ slots₂ size₂)

theorem reconstruct_difference {arity : Fin labels → Nat} {first second : Tree arity}
    {leftRoot : Vertex copies size} {rightRoot : Vertex copies₂ size₂}
    (leftChecked : graph.check arity = some leftRoot) (rightChecked : other.check arity = some rightRoot)
    (leftBuilt : graph.reconstruct arity = some first) (rightBuilt : other.reconstruct arity = some second) : first ≠ second ↔
      first.addresses.length ≠ second.addresses.length ∨
      ∃ (i : Fin first.addresses.length) (j : Fin second.addresses.length) (a b : Fin labels),
        (graph.preorderPredecessors (graph.atIndex leftRoot first i)).card =
          (other.preorderPredecessors (other.atIndex rightRoot second j)).card ∧
        graph.label (graph.atIndex leftRoot first i) a = true ∧ other.label (other.atIndex rightRoot second j) b = true ∧ a ≠ b := by
  rw [Tree.preorderWord_difference]
  simp only [Tree.preorderWord_length, graph.reconstruct_predecessor_count leftChecked leftBuilt,
    other.reconstruct_predecessor_count rightChecked rightBuilt]
  apply or_congr_right
  constructor
  · rintro ⟨position, inFirst, inSecond, differs⟩
    let i : Fin first.addresses.length := ⟨position, inFirst⟩
    let j : Fin second.addresses.length := ⟨position, inSecond⟩
    refine ⟨i, j, _, _, rfl, ?_, ?_, differs⟩
    · exact (graph.reconstructed_label leftChecked leftBuilt i _).mp rfl
    · exact (other.reconstructed_label rightChecked rightBuilt j _).mp rfl
  · rintro ⟨i, j, a, b, position, label₁, label₂, differs⟩
    obtain ⟨position₁, inFirst⟩ := i
    obtain ⟨position₂, inSecond⟩ := j
    change position₁ = position₂ at position
    subst position₂
    refine ⟨position₁, inFirst, inSecond, ?_⟩
    have left := (graph.reconstructed_label leftChecked leftBuilt ⟨position₁, inFirst⟩ a).mpr label₁
    have right := (other.reconstructed_label rightChecked rightBuilt ⟨position₁, inSecond⟩ b).mpr label₂
    intro labels
    exact differs (left.symm.trans (labels.trans right))

end RwLog.Optimized.MsoTree.Relations
