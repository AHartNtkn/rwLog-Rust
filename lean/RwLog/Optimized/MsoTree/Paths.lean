import RwLog.Optimized.MsoTree.Addresses
import RwLog.Optimized.MacroTree.Projection
import RwLog.Optimized.MacroTree.Relabel

/-! Construct or recover node markings from ranked-tree address assignments. -/

namespace RwLog.Optimized.MacroTree

variable {Label Mark : Type} {arity : Label → Nat}

theorem Tree.ext_atAddress {first second : Tree arity} (same : ∀ path, first.atAddress path = second.atAddress path) :
    first = second := by
  induction first generalizing second with
  | node label children ih =>
    cases second with
    | node other replacements =>
      have root : label = other := Option.some.inj (same [])
      subst other
      apply congrArg (Tree.node label)
      funext i
      apply ih i
      intro path
      simpa only [Tree.atAddress, dite_eq_left i.isLt] using same (i.val :: path)

def Tree.decoratePaths (tree : Tree arity) (marks : List Nat → Mark) (basePath : List Nat) :
    Tree (decoratedArity arity Mark) :=
  Tree.fold (Result := List Nat → Tree (decoratedArity arity Mark))
    (fun label children path => .node (label, marks path) (fun i => children i (path ++ [i.val]))) tree basePath

theorem Tree.decoratePaths_node (marks : List Nat → Mark) (basePath : List Nat)
    (label : Label) (children : Fin (arity label) → Tree arity) :
    (.node label children : Tree arity).decoratePaths marks basePath =
      .node (label, marks basePath) (fun i => (children i).decoratePaths marks (basePath ++ [i.val])) := by
  simp only [decoratePaths, fold_node]

theorem Tree.decoratePaths_atAddress (tree : Tree arity) (marks : List Nat → Mark) (basePath path : List Nat) :
    (tree.decoratePaths marks basePath).atAddress path = (tree.atAddress path).map (fun label => (label, marks (basePath ++ path))) := by
  induction path generalizing tree basePath with
  | nil =>
    cases tree
    simp [decoratePaths_node, atAddress, rootLabel]
  | cons position path ih =>
    cases tree with
    | node label children =>
      rw [decoratePaths_node]
      simp only [atAddress]
      by_cases within : position < arity label
      · simp only [dite_eq_left within, ih, List.append_assoc, List.singleton_append]
      · simp [within]

theorem Tree.relabel_atAddress {Other : Type} {otherArity : Other → Nat}
    (tree : Tree arity) (rename : Label → Other) (same : ∀ label, otherArity (rename label) = arity label) (path : List Nat) :
    (tree.relabel rename same).atAddress path = (tree.atAddress path).map rename := by
  induction path generalizing tree with
  | nil => cases tree; simp [relabel, atAddress, rootLabel]
  | cons position path ih =>
    cases tree with
    | node label children =>
      simp only [relabel, fold_node, atAddress]
      by_cases within : position < arity label
      · have otherWithin : position < otherArity (rename label) := same label ▸ within
        rw [dite_eq_left within, dite_eq_left otherWithin]
        exact ih (children ⟨position, within⟩)
      · have otherOutside : ¬ position < otherArity (rename label) := same label ▸ within
        rw [dite_eq_right within, dite_eq_right otherOutside]
        rfl

theorem Tree.unmark_atAddress (tree : Tree (decoratedArity arity Mark)) (path : List Nat) :
    tree.unmark.atAddress path = (tree.atAddress path).map Prod.fst := by
  have same : tree.unmark = tree.relabel Prod.fst (fun _ => rfl) := by
    induction tree with
    | node p children ih => simp only [unmark, relabel, fold_node, Fin.cast_eq_self]
  rw [same, relabel_atAddress]

theorem Tree.unmark_decoratePaths (tree : Tree arity) (marks : List Nat → Mark) (basePath : List Nat) :
    (tree.decoratePaths marks basePath).unmark = tree := by
  apply Tree.ext_atAddress
  intro path
  rw [unmark_atAddress, decoratePaths_atAddress, Option.map_map]
  cases tree.atAddress path <;> rfl

end RwLog.Optimized.MacroTree
