import RwLog.Optimized.MacroTree.PreorderWord
import RwLog.Optimized.MsoTree.Reconstruction

/-! Preorder label words agree with the finite indices of reconstructed trees. -/

namespace RwLog.Optimized.MacroTree.Tree

variable {Label : Type} {arity : Label → Nat}

private theorem preorderWord_addresses (tree : Tree arity) :
    tree.preorderWord = tree.addresses.map (fun path => (tree.atAddress path).getD tree.rootLabel) := by
  induction tree with
  | node label children ih =>
    rw [preorderWord_node, Tree.addresses, Tree.markedPaths_node]
    change label :: (List.ofFn fun i => (children i).preorderWord).flatten =
      (([] : List Nat) :: (List.finRange (arity label)).flatMap
        (fun index => ((children index).addresses).map (index.val :: ·))).map
          (fun path => ((Tree.node label children).atAddress path).getD label)
    rw [List.map_cons, List.map_flatMap, List.ofFn_eq_map, List.flatMap_def]
    congr 2
    apply List.map_congr_left
    intro index _
    rw [List.map_map, ih index]
    apply List.map_congr_left
    intro path active
    obtain ⟨name, known, _⟩ := (Tree.mem_markedPaths (fun _ => true) (children index) path).mp active
    simp only [Function.comp_def, Tree.atAddress, dite_eq_left index.isLt, known, Option.getD_some]

theorem preorderWord_flatten (tree : Tree arity) : tree.preorderWord = List.ofFn tree.flatten.label := by
  rw [preorderWord_addresses]
  exact (List.ofFn_getElem_eq_map tree.addresses (fun path => (tree.atAddress path).getD tree.rootLabel)).symm

theorem preorderWord_length (tree : Tree arity) : tree.preorderWord.length = tree.addresses.length := by
  rw [preorderWord_flatten, List.length_ofFn]

end RwLog.Optimized.MacroTree.Tree

namespace RwLog.Optimized.MsoTree.Relations

open MacroTree

variable {labels copies slots size : Nat} (graph : Relations labels copies slots size)

/-- Reconstruction assigns the raw graph the preorder labels of the checked ordered tree. -/
theorem reconstruct_preorder_label {arity : Fin labels → Nat} {tree : Tree arity}
    (reconstructed : graph.reconstruct arity = some tree) :
    ∃ root, graph.check arity = some root ∧ ∀ (i : Fin tree.addresses.length) (name : Fin labels),
      tree.preorderWord[i.val]'(by rw [tree.preorderWord_length]; exact i.isLt) = name ↔
        graph.label (graph.atIndex root tree i) name = true := by
  obtain ⟨root, checked, view⟩ := graph.reconstruct_finiteView reconstructed
  refine ⟨root, checked, fun i name => ?_⟩
  have words := tree.preorderWord_flatten
  have read : tree.preorderWord[i.val]'(by rw [tree.preorderWord_length]; exact i.isLt) = tree.flatten.label i := by
    have checkIndex (lists : List (Fin labels)) (same : tree.preorderWord = lists) :
        tree.preorderWord[i.val]'(by rw [tree.preorderWord_length]; exact i.isLt) =
          lists[i.val]'(same ▸ (by rw [tree.preorderWord_length]; exact i.isLt)) := by cases same; rfl
    rw [checkIndex _ words, List.getElem_ofFn]
  rw [read]
  exact view.label i name

end RwLog.Optimized.MsoTree.Relations
