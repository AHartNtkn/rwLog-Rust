import RwLog.Optimized.MsoTree.PreorderView
import Mathlib.Data.List.Sort

/-! Ranked tree addresses are listed in lexicographic child order. -/

namespace RwLog.Optimized.MacroTree.Tree

variable {Label : Type} {arity : Label → Nat}

theorem addresses_ordered (tree : Tree arity) : tree.addresses.Pairwise (List.Lex (· < ·)) := by
  induction tree with
  | node label children ih =>
    rw [Tree.addresses, Tree.markedPaths_node]
    change ((([] : List Nat) :: (List.finRange (arity label)).flatMap
      (fun i => (children i).addresses.map (i.val :: ·)))).Pairwise (List.Lex (· < ·))
    rw [List.pairwise_cons, List.pairwise_flatMap]
    constructor
    · intro address member
      obtain ⟨index, _, member⟩ := List.mem_flatMap.mp member
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
      exact .nil
    · refine ⟨fun i _ => List.Pairwise.map (i.val :: ·) (fun _ _ ordered => List.Lex.cons ordered) (ih i), ?_⟩
      apply (List.pairwise_lt_finRange (arity label)).imp
      intro i j ordered left inLeft right inRight
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp inLeft
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp inRight
      exact .rel ordered

theorem coordinate_before (tree : Tree arity) (i j : Fin tree.addresses.length) :
    List.Lex (· < ·) (tree.coordinate i) (tree.coordinate j) ↔ i.val < j.val := by
  have byIndex (first second : Fin tree.addresses.length) (order : first.val < second.val) :
      List.Lex (· < ·) (tree.coordinate first) (tree.coordinate second) :=
    (List.pairwise_iff_getElem.mp tree.addresses_ordered) first.val second.val first.isLt second.isLt order
  constructor
  · intro earlier
    rcases lt_trichotomy i.val j.val with left | equal | right
    · exact left
    · obtain rfl : i = j := Fin.ext equal
      exact (List.lex_irrefl Nat.lt_irrefl _ earlier).elim
    · exact (List.lex_asymm (fun step => Nat.lt_asymm step) earlier (byIndex j i right)).elim
  · exact byIndex i j

end RwLog.Optimized.MacroTree.Tree
