import RwLog.Optimized.MacroTreeEmpty

/-! Inverse ranked relabeling preserves the exact execution of a bottom-up machine. -/

namespace RwLog.Optimized.MacroTree

variable {Input Output State : Type} {inputArity : Input → Nat} {outputArity : Output → Nat}

def Tree.relabel (label : Input → Output) (arityEq : ∀ f, outputArity (label f) = inputArity f)
    (tree : Tree inputArity) : Tree outputArity :=
  tree.fold fun f children => .node (label f) (fun i => children (i.cast (arityEq f)))

def BottomUp.relabel (machine : BottomUp outputArity State) (label : Input → Output)
    (arityEq : ∀ f, outputArity (label f) = inputArity f) : BottomUp inputArity State where
  transition f children := machine.transition (label f) (fun i => children (i.cast (arityEq f)))
  accepting := machine.accepting

theorem BottomUp.relabel_run (machine : BottomUp outputArity State) (label : Input → Output)
    (arityEq : ∀ f, outputArity (label f) = inputArity f) (tree : Tree inputArity) :
    (machine.relabel label arityEq).run tree = machine.run (tree.relabel label arityEq) := by
  induction tree with
  | node f children ih =>
    simp only [BottomUp.run, Tree.relabel, Tree.fold_node, BottomUp.relabel] at ih ⊢
    congr 1
    exact funext fun i => ih (i.cast (arityEq f))

theorem BottomUp.relabel_accepts (machine : BottomUp outputArity State) (label : Input → Output)
    (arityEq : ∀ f, outputArity (label f) = inputArity f) (tree : Tree inputArity) :
    (machine.relabel label arityEq).accepts tree = machine.accepts (tree.relabel label arityEq) := by
  unfold BottomUp.accepts
  rw [BottomUp.relabel_run]
  rfl

end RwLog.Optimized.MacroTree
