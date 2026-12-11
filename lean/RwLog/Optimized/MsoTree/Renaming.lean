import RwLog.Optimized.MsoTree.Formula

/-! Capture-avoiding substitution of node and set indices in MSO formulas. -/

namespace RwLog.Optimized.MsoTree

def liftIndex {before after : Nat} (map : Fin before → Fin after) : Fin (before + 1) → Fin (after + 1) :=
  Fin.cases 0 (fun i => (map i).succ)

theorem cons_comp_lift {A : Type} {before after : Nat} (map : Fin before → Fin after)
    (head : A) (tail : Fin after → A) :
    (Fin.cons head tail) ∘ liftIndex map = Fin.cons head (tail ∘ map) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [liftIndex]

def Formula.rename {Symbol : Type} : {nodes sets : Nat} → Formula Symbol nodes sets → {newNodes newSets : Nat} →
    (Fin nodes → Fin newNodes) → (Fin sets → Fin newSets) → Formula Symbol newNodes newSets
  | _, _, .truth, _, _, _, _ => .truth
  | _, _, .labeled symbol node, _, _, nodes, _ => .labeled symbol (nodes node)
  | _, _, .child position parent node, _, _, nodes, _ => .child position (nodes parent) (nodes node)
  | _, _, .same left right, _, _, nodes, _ => .same (nodes left) (nodes right)
  | _, _, .member node set, _, _, nodes, sets => .member (nodes node) (sets set)
  | _, _, .negate body, _, _, nodes, sets => .negate (body.rename nodes sets)
  | _, _, .both left right, _, _, nodes, sets => .both (left.rename nodes sets) (right.rename nodes sets)
  | _, _, .chooseNode body, _, _, nodes, sets => .chooseNode (body.rename (liftIndex nodes) sets)
  | _, _, .chooseSet body, _, _, nodes, sets => .chooseSet (body.rename nodes (liftIndex sets))

theorem Formula.holds_rename {Symbol : Type} {size nodes sets newNodes newSets : Nat} (input : Input Symbol size)
    (formula : Formula Symbol nodes sets) (nodeMap : Fin nodes → Fin newNodes) (setMap : Fin sets → Fin newSets)
    (values : Fin newNodes → Fin size) (masks : Fin newSets → Fin size → Bool) :
    (formula.rename nodeMap setMap).Holds input values masks ↔ formula.Holds input (values ∘ nodeMap) (masks ∘ setMap) := by
  induction formula generalizing newNodes newSets with
  | truth | labeled | child | same | member => rfl
  | negate _ ih => simp only [rename, Holds, ih]
  | both _ _ ihLeft ihRight => simp only [rename, Holds, ihLeft, ihRight]
  | chooseNode _ ih => simp only [rename, Holds, ih, cons_comp_lift]
  | chooseSet _ ih => simp only [rename, Holds, ih, cons_comp_lift]

theorem Formula.evaluate_rename {Symbol : Type} [DecidableEq Symbol] {size nodes sets newNodes newSets : Nat}
    (input : Input Symbol size) (formula : Formula Symbol nodes sets)
    (nodeMap : Fin nodes → Fin newNodes) (setMap : Fin sets → Fin newSets)
    (values : Fin newNodes → Fin size) (masks : Fin newSets → Fin size → Bool) :
    (formula.rename nodeMap setMap).evaluate input values masks = formula.evaluate input (values ∘ nodeMap) (masks ∘ setMap) := by
  apply Bool.eq_iff_iff.mpr
  rw [Formula.evaluate_iff, Formula.evaluate_iff, Formula.holds_rename]

end RwLog.Optimized.MsoTree
