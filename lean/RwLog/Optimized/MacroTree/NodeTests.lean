import RwLog.Optimized.MacroTreeEmpty

/-! Ranked automata for local tests and ordered child edges between marked nodes. -/

namespace RwLog.Optimized.MacroTree

variable {Label : Type} {arity : Label → Nat}

def Tree.rootLabel : Tree arity → Label
  | .node label _ => label

inductive Tree.All (predicate : Label → Prop) : Tree arity → Prop where
  | node {label : Label} {children : Fin (arity label) → Tree arity} (root : predicate label)
      (below : ∀ i, All predicate (children i)) : All predicate (.node label children)

theorem Tree.all_node_iff {predicate : Label → Prop} {label : Label} {children : Fin (arity label) → Tree arity} :
    (.node label children : Tree arity).All predicate ↔ predicate label ∧ ∀ i, (children i).All predicate := by
  exact ⟨fun h => by cases h with | node root below => exact ⟨root, below⟩, fun h => .node h.1 h.2⟩

def allNodes (predicate : Label → Bool) : BottomUp arity Bool where
  transition label children := predicate label && (List.ofFn children).all id
  accepting := id

theorem allNodes_accepts (predicate : Label → Bool) (tree : Tree arity) :
    (allNodes predicate).accepts tree = true ↔ tree.All (fun label => predicate label = true) := by
  induction tree with
  | node label children ih =>
    simp only [BottomUp.accepts, BottomUp.run, Tree.fold_node, allNodes, id_eq] at ih ⊢
    simp only [Bool.and_eq_true, Tree.all_node_iff, List.all_eq_true]
    constructor
    · rintro ⟨root, below⟩
      exact ⟨root, fun i => (ih i).mp (below _ (List.mem_ofFn.mpr ⟨i, rfl⟩))⟩
    · rintro ⟨root, below⟩
      refine ⟨root, fun child membership => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp membership
      exact (ih i).mpr (below i)

inductive Tree.MarkedEdge {Label : Type} {arity : Label → Nat} (parent child : Label → Bool) (position : Nat) : Tree arity → Prop where
  | here {label : Label} {children : Fin (arity label) → Tree arity} (within : position < arity label)
      (atParent : parent label = true) (atChild : child (children ⟨position, within⟩).rootLabel = true) :
      MarkedEdge parent child position (.node label children)
  | descendant {label : Label} {children : Fin (arity label) → Tree arity} (i : Fin (arity label))
      (subtree : MarkedEdge parent child position (children i)) : MarkedEdge parent child position (.node label children)

def markedEdge (parent child : Label → Bool) (position : Nat) : BottomUp arity (Bool × Bool) where
  transition label children := (child label,
    (List.ofFn children).any Prod.snd ||
    (parent label && if within : position < arity label then (children ⟨position, within⟩).1 else false))
  accepting := Prod.snd

@[simp] theorem markedEdge_run_label (parent child : Label → Bool) (position : Nat) (tree : Tree arity) :
    ((markedEdge parent child position).run tree).1 = child tree.rootLabel := by
  cases tree
  simp [BottomUp.run, markedEdge, Tree.rootLabel]

theorem markedEdge_accepts (parent child : Label → Bool) (position : Nat) (tree : Tree arity) :
    (markedEdge parent child position).accepts tree = true ↔ tree.MarkedEdge parent child position := by
  induction tree with
  | node label children ih =>
    have equation : (markedEdge parent child position).run (.node label children) =
        (markedEdge parent child position).transition label (fun i => (markedEdge parent child position).run (children i)) :=
      Tree.fold_node _ _ _
    unfold BottomUp.accepts
    rw [equation]
    simp only [markedEdge, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_ofFn]
    constructor
    · rintro (⟨state, ⟨i, rfl⟩, witnessed⟩ | ⟨atParent, atChild⟩)
      · exact .descendant i ((ih i).mp witnessed)
      · split at atChild
        · rename_i within
          exact .here within atParent ((markedEdge_run_label parent child position _).symm ▸ atChild)
        · contradiction
    · intro witnessed
      cases witnessed with
      | here within atParent atChild =>
        refine Or.inr ⟨atParent, ?_⟩
        rw [dite_eq_left within]
        exact (markedEdge_run_label parent child position _).trans atChild
      | descendant i subtree => exact Or.inl ⟨_, ⟨i, rfl⟩, (ih i).mpr subtree⟩

end RwLog.Optimized.MacroTree
