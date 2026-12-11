import RwLog.Optimized.MsoTree.MarkedPaths

/-! Finite node indices preserve the logical structure of ranked trees. -/

namespace RwLog.Optimized.MsoTree

open MacroTree

structure FiniteView {Symbol Node : Type} {size : Nat} (graph : RelationalStructure Symbol Node) (input : Input Symbol size)
    (atIndex : Fin size → Node) : Prop where
  active : ∀ index, graph.active (atIndex index)
  covers : ∀ node, graph.active node → ∃ index, atIndex index = node
  unique : Function.Injective atIndex
  label : ∀ index symbol, input.label index = symbol ↔ graph.labeled symbol (atIndex index)
  child : ∀ position parent node, input.child position parent node = true ↔ graph.child position (atIndex parent) (atIndex node)

theorem FiniteView.holds_exact {Symbol Node : Type} {size nodes sets : Nat}
    {graph : RelationalStructure Symbol Node} {input : Input Symbol size} {atIndex : Fin size → Node}
    (view : FiniteView graph input atIndex) (formula : Formula Symbol nodes sets) (values : Fin nodes → Fin size)
    (finiteMasks : Fin sets → Fin size → Bool) (masks : Fin sets → Node → Bool)
    (same : ∀ set index, finiteMasks set index = masks set (atIndex index)) :
    formula.Holds input values finiteMasks ↔ formula.HoldsOn graph (atIndex ∘ values) masks := by
  induction formula with
  | truth => rfl
  | labeled symbol node => exact view.label (values node) symbol
  | child position parent node => exact view.child position (values parent) (values node)
  | same left right =>
    change values left = values right ↔ atIndex (values left) = atIndex (values right)
    exact ⟨congrArg atIndex, fun equal => view.unique equal⟩
  | member node set =>
    change finiteMasks set (values node) = true ↔ masks set (atIndex (values node)) = true
    rw [same]
  | negate _ ih => simp only [Formula.Holds, Formula.HoldsOn, ih _ _ _ same]
  | both _ _ ihLeft ihRight => simp only [Formula.Holds, Formula.HoldsOn, ihLeft _ _ _ same, ihRight _ _ _ same]
  | chooseNode body ih =>
    simp only [Formula.Holds, Formula.HoldsOn]
    have extend (i : Fin size) : atIndex ∘ Fin.cons i values = Fin.cons (atIndex i) (atIndex ∘ values) := by
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    constructor
    · rintro ⟨i, holds⟩
      exact ⟨atIndex i, view.active i, extend i ▸ (ih _ _ _ same).mp holds⟩
    · rintro ⟨node, active, holds⟩
      obtain ⟨i, rfl⟩ := view.covers node active
      exact ⟨i, (ih _ _ _ same).mpr ((extend i).symm ▸ holds)⟩
  | chooseSet body ih =>
    simp only [Formula.Holds, Formula.HoldsOn]
    constructor
    · rintro ⟨mask, holds⟩
      classical
      let lift := fun node => if existsAt : ∃ index, atIndex index = node then mask (Classical.choose existsAt) else false
      have aligned : ∀ set index, (Fin.cons (α := fun _ => Fin size → Bool) mask finiteMasks) set index = (Fin.cons (α := fun _ => Node → Bool) lift masks) set (atIndex index) := by
        intro set index
        refine Fin.cases ?_ (fun j => ?_) set
        · simp only [Fin.cons_zero, lift]
          have existsAt : ∃ i, atIndex i = atIndex index := ⟨index, rfl⟩
          rw [dite_eq_left existsAt, view.unique (Classical.choose_spec existsAt)]
        · simpa only [Fin.cons_succ] using same j index
      exact ⟨lift, (ih _ _ _ aligned).mp holds⟩
    · rintro ⟨mask, holds⟩
      have aligned : ∀ set index, (Fin.cons (α := fun _ => Fin size → Bool) (mask ∘ atIndex) finiteMasks) set index =
          (Fin.cons (α := fun _ => Node → Bool) mask masks) set (atIndex index) := by
        intro set index
        refine Fin.cases rfl (fun j => ?_) set
        simpa only [Fin.cons_succ] using same j index
      exact ⟨mask ∘ atIndex, (ih _ _ _ aligned).mpr holds⟩

def _root_.RwLog.Optimized.MacroTree.Tree.addresses {Symbol : Type} {arity : Symbol → Nat} (tree : Tree arity) : List (List Nat) :=
  tree.markedPaths (fun _ => true)

def _root_.RwLog.Optimized.MacroTree.Tree.coordinate {Symbol : Type} {arity : Symbol → Nat} (tree : Tree arity) :
    Fin tree.addresses.length → List Nat := tree.addresses.get

def _root_.RwLog.Optimized.MacroTree.Tree.flatten {Symbol : Type} {arity : Symbol → Nat} (tree : Tree arity) :
    Input Symbol tree.addresses.length where
  label index := (tree.atAddress (tree.coordinate index)).getD tree.rootLabel
  child position parent node := decide (tree.coordinate node = tree.coordinate parent ++ [position])

theorem _root_.RwLog.Optimized.MacroTree.Tree.flatten_exact {Symbol : Type} {arity : Symbol → Nat} (tree : Tree arity) :
    FiniteView tree.structure tree.flatten tree.coordinate := by
  have live (path : List Nat) : path ∈ tree.addresses ↔ tree.structure.active path := by
    simp only [Tree.addresses, Tree.mem_markedPaths, and_true, Tree.structure]
  have active (index : Fin tree.addresses.length) : tree.structure.active (tree.coordinate index) :=
    (live _).mp (List.get_mem _ _)
  refine ⟨active, ?_, ?_, ?_, ?_⟩
  · intro node present
    obtain ⟨index, bounds, equals⟩ := List.getElem_of_mem ((live _).mpr present)
    exact ⟨⟨index, bounds⟩, equals⟩
  · exact (tree.markedPaths_nodup _).injective_get
  · intro index symbol
    obtain ⟨name, found⟩ := active index
    change (tree.atAddress (tree.coordinate index)).getD tree.rootLabel = symbol ↔ _
    change _ ↔ tree.atAddress (tree.coordinate index) = some symbol
    rw [found]
    simp
  · intro position parent node
    change decide (tree.coordinate node = tree.coordinate parent ++ [position]) = true ↔ _
    rw [decide_eq_true_eq]
    exact ⟨fun edge => ⟨edge, active parent, active node⟩, fun relation => relation.1⟩

theorem Formula.holds_flatten {Symbol : Type} {arity : Symbol → Nat} (tree : Tree arity) (formula : Formula Symbol 0 0) :
    formula.Holds tree.flatten Fin.elim0 Fin.elim0 ↔ formula.HoldsOn tree.structure Fin.elim0 Fin.elim0 := by
  have aligned : ∀ (set : Fin 0) (i : Fin tree.addresses.length),
      (Fin.elim0 : Fin 0 → Fin tree.addresses.length → Bool) set i =
      (Fin.elim0 : Fin 0 → List Nat → Bool) set (tree.coordinate i) :=
    fun set => set.elim0
  have paths : tree.coordinate ∘ (Fin.elim0 : Fin 0 → Fin tree.addresses.length) = Fin.elim0 := funext fun i => i.elim0
  rw [← paths]
  exact tree.flatten_exact.holds_exact formula Fin.elim0 Fin.elim0 Fin.elim0 aligned

end RwLog.Optimized.MsoTree
