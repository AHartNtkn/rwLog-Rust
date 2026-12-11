import RwLog.Optimized.MsoTree.Addresses

/-! Exact ranked-tree subtree lookup by a finite address. -/

namespace RwLog.Optimized.MacroTree

variable {Label : Type} {arity : Label → Nat}

def Tree.subtreeAt (tree : Tree arity) : List Nat → Option (Tree arity)
  | [] => some tree
  | position :: path => match tree with
    | .node label children => if within : position < arity label then (children ⟨position, within⟩).subtreeAt path else none

theorem Tree.atAddress_subtree (tree : Tree arity) (path : List Nat) :
    tree.atAddress path = (tree.subtreeAt path).map Tree.rootLabel := by
  induction path generalizing tree with
  | nil => simp only [atAddress, subtreeAt, Option.map_some]
  | cons index path ih =>
    cases tree with
    | node label children => by_cases within : index < arity label <;> simp [atAddress, subtreeAt, within, ih]

theorem Tree.subtreeAt_append (tree : Tree arity) (parent suffix : List Nat) :
    tree.subtreeAt (parent ++ suffix) = (tree.subtreeAt parent).bind (fun root => root.subtreeAt suffix) := by
  induction parent generalizing tree with
  | nil => simp only [List.nil_append, subtreeAt, Option.bind_some]
  | cons index path ih =>
    cases tree with
    | node label children => by_cases within : index < arity label <;> simp [subtreeAt, within, ih]

theorem Tree.subtreeAt_child {tree : Tree arity} {path : List Nat}
    {label : Label} {children : Fin (arity label) → Tree arity} (root : tree.subtreeAt path = some (.node label children))
    (index : Fin (arity label)) : tree.subtreeAt (path ++ [index.val]) = some (children index) := by
  rw [subtreeAt_append, root]
  simp only [Option.bind_some, subtreeAt, dite_eq_left index.isLt]

theorem Tree.active_child {tree : Tree arity} {path : List Nat} {position : Nat}
    (child : tree.structure.active (path ++ [position])) :
    ∃ label, tree.atAddress path = some label ∧ position < arity label := by
  obtain ⟨value, found⟩ := child
  rw [atAddress_subtree, subtreeAt_append] at found
  cases parent : tree.subtreeAt path with
  | none => simp [parent] at found
  | some node =>
    cases node with
    | node label children =>
      have below : position < arity label := by
        by_contra! invalid
        simp [parent, subtreeAt, Nat.not_lt_of_ge invalid] at found
      exact ⟨label, by simp [atAddress_subtree, parent, rootLabel], below⟩

end RwLog.Optimized.MacroTree
