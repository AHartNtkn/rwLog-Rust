import RwLog.Optimized.MsoTree.Reconstruction.Build
import RwLog.Optimized.MsoTree.Preimage

/-! Reconstruct the checked output of an MSO interpretation as an ordered ranked tree. -/

namespace RwLog.Optimized.MsoTree

open MacroTree

namespace Relations

variable {labels copies slots size : Nat} (graph : Relations labels copies slots size)

/-- Check the graph before reconstructing; its vertex count bounds every root path. -/
def reconstruct (arity : Fin labels → Nat) : Option (Tree arity) :=
  (graph.check arity).bind (graph.buildAt arity (copies * size))

/-- Map a reconstructed tree index to its vertex by following its ordered address. -/
def atIndex {arity : Fin labels → Nat} (root : Vertex copies size) (tree : Tree arity)
    (i : Fin tree.addresses.length) : Vertex copies size :=
  (graph.follow root (tree.coordinate i)).getD root

theorem Ranked.buildAt_finiteView {arity : Fin labels → Nat} {root : Vertex copies size}
    (ranked : graph.Ranked arity root) {fuel : Nat} {tree : Tree arity}
    (built : graph.buildAt arity fuel root = some tree) :
    FiniteView graph.structure tree.flatten (graph.atIndex root tree) := by
  have atAddress := graph.buildAt_address ranked.localRules built
  have coordinate (i : Fin tree.addresses.length) :
      graph.follow root (tree.coordinate i) = some (graph.atIndex root tree i) := by
    obtain ⟨name, hName⟩ := tree.flatten_exact.active i
    change tree.atAddress (tree.coordinate i) = some name at hName
    rw [atAddress] at hName
    obtain ⟨node, followed, _⟩ := Option.bind_eq_some_iff.mp hName
    simp [atIndex, followed]
  have labels_at (i : Fin tree.addresses.length) :
      tree.atAddress (tree.coordinate i) = graph.readLabel (graph.atIndex root tree i) := by
    rw [atAddress, coordinate, Option.bind_some]
  constructor
  · intro index
    obtain ⟨name, read⟩ := tree.flatten_exact.active index
    change tree.atAddress (tree.coordinate index) = some name at read
    rw [labels_at] at read
    exact ⟨name, graph.readLabel_sound read⟩
  · intro node active
    obtain ⟨path, followed⟩ := Ranked.exists_follow graph ranked active
    obtain ⟨name, name_at⟩ := active
    have present : tree.structure.active path := by
      exact ⟨name, by rw [atAddress, followed, Option.bind_some,
        graph.readLabel_complete ranked.localRules name_at]⟩
    obtain ⟨index, address⟩ := tree.flatten_exact.covers path present
    exact ⟨index, by simp [atIndex, address, followed]⟩
  · intro first second equal
    apply tree.flatten_exact.unique
    exact Ranked.follow_injective graph ranked (coordinate first) ((coordinate second).trans (congrArg some equal.symm))
  · intro index name
    have checked := tree.flatten_exact.label index name
    change tree.flatten.label index = name ↔ (tree.atAddress (tree.coordinate index) = some name) at checked
    rw [checked, labels_at]
    exact graph.readLabel_exact ranked.localRules
  · intro position parent node
    change decide (tree.coordinate node = tree.coordinate parent ++ [position]) = true ↔ _
    rw [decide_eq_true_eq]
    exact Ranked.follow_edge_exact graph ranked (coordinate parent) (coordinate node)

theorem reconstruct_checked {arity : Fin labels → Nat} {root : Vertex copies size}
    (checked : graph.check arity = some root) :
    ∃ tree, graph.reconstruct arity = some tree ∧
      FiniteView graph.structure tree.flatten (graph.atIndex root tree) := by
  have ranked := graph.check_sound arity checked
  obtain ⟨tree, built⟩ := Ranked.buildAt_exists graph ranked .start ranked.rootRules.1 (by rw [Nat.zero_add])
  exact ⟨tree, by simpa only [reconstruct, checked, Option.bind_some] using built,
    Ranked.buildAt_finiteView graph ranked built⟩

theorem reconstruct_finiteView {arity : Fin labels → Nat} {tree : Tree arity}
    (returned : graph.reconstruct arity = some tree) :
    ∃ root, graph.check arity = some root ∧
      FiniteView graph.structure tree.flatten (graph.atIndex root tree) := by
  obtain ⟨root, checked, built⟩ := Option.bind_eq_some_iff.mp returned
  exact ⟨root, checked, Ranked.buildAt_finiteView graph (graph.check_sound arity checked) built⟩

end Relations

/-- Run the interpretation, then validate and reconstruct its ordered ranked output. -/
def Interpretation.evaluateTree {Symbol : Type} [DecidableEq Symbol] {labels copies slots : Nat}
    {inputArity : Symbol → Nat} (spec : Interpretation Symbol labels copies slots)
    (outputArity : Fin labels → Nat) (inputTree : Tree inputArity) : Option (Tree outputArity) :=
  (spec.evaluate inputTree.flatten).bind fun graph => graph.reconstruct outputArity

theorem Interpretation.compilePreimage_reconstructed_exact {Symbol : Type} [DecidableEq Symbol]
    {labels copies slots width : Nat} {inputArity : Symbol → Nat} {outputArity : Fin labels → Nat}
    (spec : Interpretation Symbol labels copies slots) (machine : BottomUp outputArity (Fin width))
    (bounds : ∀ label, outputArity label ≤ slots) (inputTree : Tree inputArity) {outputTree : Tree outputArity}
    {graph : Relations labels copies slots inputTree.addresses.length}
    (result : spec.evaluate inputTree.flatten = some graph)
    (built : graph.reconstruct outputArity = some outputTree) :
    (spec.compilePreimage (inputArity := inputArity) machine).accepts inputTree = true ↔
      machine.accepts outputTree = true := by
  obtain ⟨_, _, view⟩ := graph.reconstruct_finiteView built
  exact spec.compilePreimage_exact machine bounds inputTree outputTree result view


theorem Interpretation.compilePreimage_evaluateTree_exact {Symbol : Type} [DecidableEq Symbol]
    {labels copies slots width : Nat} {inputArity : Symbol → Nat} {outputArity : Fin labels → Nat}
    (spec : Interpretation Symbol labels copies slots) (machine : BottomUp outputArity (Fin width))
    (bounds : ∀ label, outputArity label ≤ slots) (inputTree : Tree inputArity) {outputTree : Tree outputArity}
    (built : spec.evaluateTree outputArity inputTree = some outputTree) :
    (spec.compilePreimage (inputArity := inputArity) machine).accepts inputTree = true ↔
      machine.accepts outputTree = true := by
  obtain ⟨graph, result, reconstructed⟩ := Option.bind_eq_some_iff.mp built
  exact spec.compilePreimage_reconstructed_exact machine bounds inputTree result reconstructed

section Examples

private def exampleArity (name : Fin 3) : Nat :=
  if name == 0 then 2 else 0

private def exampleGraph (shareChild : Bool) : Relations 3 2 2 2 where
  label node name :=
    (node == (1, 1) && name == 0) || (node == (0, 1) && name == 1) ||
      (node == (1, 0) && name == 2)
  child pos parent node :=
    parent == (1, 1) && node == (if pos == 0 || shareChild then (0, 1) else (1, 0))

-- Slot order is independent of copy/index order. One vertex is inactive.
#guard ((exampleGraph false).reconstruct exampleArity).map (fun tree =>
  [tree.atAddress [], tree.atAddress [0], tree.atAddress [1], tree.atAddress [0, 0]]) ==
    some [some 0, some 1, some 2, none]

-- A shared child has no unique ordered address.
#guard ((exampleGraph true).reconstruct exampleArity).isNone

end Examples

end RwLog.Optimized.MsoTree
