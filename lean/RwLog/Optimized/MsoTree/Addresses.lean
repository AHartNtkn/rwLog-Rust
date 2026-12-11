import RwLog.Optimized.MsoTree.Structure
import RwLog.Optimized.MacroTree.NodeTests

/-! Node addresses connect ranked-tree algorithms to the relational graph semantics. -/

namespace RwLog.Optimized.MacroTree

variable {Label : Type} {arity : Label → Nat}

def Tree.atAddress (tree : Tree arity) : List Nat → Option Label
  | [] => some tree.rootLabel
  | position :: path =>
    match tree with
    | .node label children =>
      if index : position < arity label then (children ⟨position, index⟩).atAddress path else none

def Tree.structure (tree : Tree arity) : MsoTree.RelationalStructure Label (List Nat) where
  active path := ∃ label, tree.atAddress path = some label
  labeled label path := tree.atAddress path = some label
  child position parent node := node = parent ++ [position] ∧
    (∃ label, tree.atAddress parent = some label) ∧ ∃ label, tree.atAddress node = some label

theorem Tree.all_iff_atAddress (tree : Tree arity) (predicate : Label → Prop) :
    tree.All predicate ↔ ∀ path label, tree.atAddress path = some label → predicate label := by
  induction tree with
  | node label children ih =>
    rw [Tree.all_node_iff]
    constructor
    · rintro ⟨root, rest⟩ path value found
      cases path with
      | nil => exact (Option.some.inj found) ▸ root
      | cons position path =>
        by_cases within : position < arity label
        · simp only [Tree.atAddress, dite_eq_left within] at found
          exact (ih _).mp (rest ⟨position, within⟩) _ _ found
        · simp [Tree.atAddress, within] at found
    · intro every
      refine ⟨every [] label rfl, fun i => (ih i).mpr ?_⟩
      intro path value found
      apply every (i.val :: path) value
      simp only [Tree.atAddress, dite_eq_left i.isLt]
      exact found

theorem Tree.markedEdge_iff_atAddress (tree : Tree arity) (parent child : Label → Bool) (position : Nat) :
    tree.MarkedEdge parent child position ↔ ∃ path first second,
      tree.atAddress path = some first ∧ tree.atAddress (path ++ [position]) = some second ∧
        parent first = true ∧ child second = true := by
  induction tree with
  | node label children ih =>
    constructor
    · intro hasEdge
      cases hasEdge with
      | here within atParent atChild =>
        refine ⟨[], label, (children ⟨position, within⟩).rootLabel, rfl, ?_, atParent, atChild⟩
        simp only [List.nil_append, Tree.atAddress, dite_eq_left within]
      | descendant index hasEdge =>
        obtain ⟨path, first, second, firstAt, secondAt, atParent, atChild⟩ := (ih index).mp hasEdge
        refine ⟨index.val :: path, first, second, ?_, ?_, atParent, atChild⟩
        · simp only [Tree.atAddress, dite_eq_left index.isLt, firstAt]
        · simp only [List.cons_append, Tree.atAddress, dite_eq_left index.isLt, secondAt]
    · rintro ⟨path, first, second, firstAt, secondAt, atParent, atChild⟩
      cases path with
      | nil =>
        have root : label = first := Option.some.inj firstAt
        subst first
        simp only [List.nil_append, Tree.atAddress] at secondAt
        split at secondAt
        · rename_i within
          obtain rfl : (children ⟨position, within⟩).rootLabel = second := Option.some.inj secondAt
          exact .here within atParent atChild
        · contradiction
      | cons i path =>
        by_cases within : i < arity label
        · simp only [Tree.atAddress, dite_eq_left within] at firstAt
          refine .descendant ⟨i, within⟩ ((ih ⟨i, within⟩).mpr ⟨path, first, second, firstAt, ?_, atParent, atChild⟩)
          simpa only [List.cons_append, Tree.atAddress, dite_eq_left within] using secondAt
        · simp [Tree.atAddress, within] at firstAt

end RwLog.Optimized.MacroTree
