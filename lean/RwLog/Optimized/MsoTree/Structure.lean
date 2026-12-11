import RwLog.Optimized.MsoTree.Checked
import RwLog.Optimized.MsoTree.Renaming

/-! MSO semantics on an interpretation's labeled copies. -/

namespace RwLog.Optimized.MsoTree

structure RelationalStructure (Symbol Node : Type) where
  active : Node → Prop
  labeled : Symbol → Node → Prop
  child : Nat → Node → Node → Prop

def Input.structure {Symbol : Type} {size : Nat} (input : Input Symbol size) : RelationalStructure Symbol (Fin size) where
  active _ := True
  labeled symbol node := input.label node = symbol
  child position parent node := input.child position parent node = true

def Relations.structure {labels copies slots size : Nat} (graph : Relations labels copies slots size) :
    RelationalStructure (Fin labels) (Vertex copies size) where
  active := graph.Active
  labeled symbol node := graph.label node symbol = true
  child position parent node := ∃ slot : Fin slots, slot.val = position ∧ graph.child slot parent node = true

def Formula.HoldsOn {Symbol Node : Type} (graph : RelationalStructure Symbol Node) :
    {nodes sets : Nat} → Formula Symbol nodes sets → (Fin nodes → Node) → (Fin sets → Node → Bool) → Prop
  | _, _, .truth, _, _ => True
  | _, _, .labeled symbol node, values, _ => graph.labeled symbol (values node)
  | _, _, .child position parent node, values, _ => graph.child position (values parent) (values node)
  | _, _, .same left right, values, _ => values left = values right
  | _, _, .member node set, values, masks => masks set (values node) = true
  | _, _, .negate body, values, masks => ¬ HoldsOn graph body values masks
  | _, _, .both left right, values, masks => HoldsOn graph left values masks ∧ HoldsOn graph right values masks
  | _, _, .chooseNode body, values, masks => ∃ node, graph.active node ∧ HoldsOn graph body (Fin.cons node values) masks
  | _, _, .chooseSet body, values, masks => ∃ mask, HoldsOn graph body values (Fin.cons mask masks)

theorem Formula.holdsOn_input {Symbol : Type} {size nodes sets : Nat} (input : Input Symbol size)
    (formula : Formula Symbol nodes sets) (values : Fin nodes → Fin size) (masks : Fin sets → Fin size → Bool) :
    formula.HoldsOn input.structure values masks ↔ formula.Holds input values masks := by
  induction formula with
  | truth | labeled | child | same | member => rfl
  | negate _ ih => simp only [HoldsOn, Holds, ih]
  | both _ _ ihLeft ihRight => simp only [HoldsOn, Holds, ihLeft, ihRight]
  | chooseNode _ ih =>
    simp only [HoldsOn, Holds, ih]
    exact exists_congr (fun _ => ⟨And.right, fun evidence => ⟨trivial, evidence⟩⟩)
  | chooseSet _ ih => simp only [HoldsOn, Holds, ih]

theorem Formula.holdsOn_rename {Symbol Node : Type} {nodes sets newNodes newSets : Nat}
    (graph : RelationalStructure Symbol Node) (formula : Formula Symbol nodes sets)
    (nodeMap : Fin nodes → Fin newNodes) (setMap : Fin sets → Fin newSets)
    (values : Fin newNodes → Node) (masks : Fin newSets → Node → Bool) :
    (formula.rename nodeMap setMap).HoldsOn graph values masks ↔
      formula.HoldsOn graph (values ∘ nodeMap) (masks ∘ setMap) := by
  induction formula generalizing newNodes newSets with
  | truth | labeled | child | same | member => rfl
  | negate _ ih => simp only [rename, HoldsOn, ih]
  | both _ _ ihLeft ihRight => simp only [rename, HoldsOn, ihLeft, ihRight]
  | chooseNode _ ih => simp only [rename, HoldsOn, ih, cons_comp_lift]
  | chooseSet _ ih => simp only [rename, HoldsOn, ih, cons_comp_lift]

end RwLog.Optimized.MsoTree
