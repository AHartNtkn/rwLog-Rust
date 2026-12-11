import RwLog.Optimized.MsoTree.MarkedSemantics

/-! Fold Boolean constants before constructing projected state spaces. -/

namespace RwLog.Optimized.MsoTree.Formula

variable {Symbol : Type} {nodes sets : Nat}

private def rootConstant : Formula Symbol nodes sets → Option Bool
  | .truth => some true
  | .negate .truth => some false
  | _ => none

private theorem rootConstant_exact {Node : Type} (graph : RelationalStructure Symbol Node)
    (formula : Formula Symbol nodes sets) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool)
    {constant : Bool} (known : rootConstant formula = some constant) :
    formula.HoldsOn graph values masks ↔ constant = true := by
  cases formula with
  | truth =>
    obtain rfl : constant = true := (Option.some.inj known).symm
    simp [HoldsOn]
  | negate body =>
    cases body <;> simp [rootConstant] at known
    subst constant
    simp [HoldsOn]
  | labeled | child | same | member | both | chooseNode | chooseSet => simp [rootConstant] at known

private def negateSmart : Formula Symbol nodes sets → Formula Symbol nodes sets
  | .negate body => body
  | other => .negate other

private theorem holdsOn_negateSmart {Node : Type} (graph : RelationalStructure Symbol Node)
    (formula : Formula Symbol nodes sets) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    (negateSmart formula).HoldsOn graph values masks ↔ ¬ formula.HoldsOn graph values masks := by
  classical
  cases formula <;> simp [negateSmart, HoldsOn]

private def bothSmart (left right : Formula Symbol nodes sets) : Formula Symbol nodes sets :=
  if rootConstant left = some false ∨ rootConstant right = some false then .negate .truth
  else if rootConstant left = some true then right
  else if rootConstant right = some true then left
  else .both left right

private theorem holdsOn_bothSmart {Node : Type} (graph : RelationalStructure Symbol Node)
    (left right : Formula Symbol nodes sets) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    (bothSmart left right).HoldsOn graph values masks ↔
      left.HoldsOn graph values masks ∧ right.HoldsOn graph values masks := by
  unfold bothSmart
  split
  · rename_i known
    rcases known with falseLeft | falseRight
    · simp [rootConstant_exact graph left values masks falseLeft, HoldsOn]
    · simp [rootConstant_exact graph right values masks falseRight, HoldsOn]
  · split
    · rename_i trueLeft
      simp only [rootConstant_exact graph left values masks trueLeft, true_and]
    · split
      · rename_i trueRight
        simp only [rootConstant_exact graph right values masks trueRight, and_true]
      · rfl

private def chooseNodeSmart (body : Formula Symbol (nodes + 1) sets) : Formula Symbol nodes sets :=
  if rootConstant body = some false then .negate .truth else .chooseNode body

private theorem holdsOn_chooseNodeSmart {Node : Type} (graph : RelationalStructure Symbol Node)
    (body : Formula Symbol (nodes + 1) sets) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    (chooseNodeSmart body).HoldsOn graph values masks ↔ (chooseNode body).HoldsOn graph values masks := by
  unfold chooseNodeSmart
  split
  · rename_i falseBody
    simp [HoldsOn, rootConstant_exact graph body _ masks falseBody]
  · rfl

private def chooseSetSmart (body : Formula Symbol nodes (sets + 1)) : Formula Symbol nodes sets :=
  match rootConstant body with
  | some true => .truth
  | some false => .negate .truth
  | none => .chooseSet body

private theorem holdsOn_chooseSetSmart {Node : Type} (graph : RelationalStructure Symbol Node)
    (body : Formula Symbol nodes (sets + 1)) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    (chooseSetSmart body).HoldsOn graph values masks ↔ (chooseSet body).HoldsOn graph values masks := by
  unfold chooseSetSmart
  split
  · rename_i trueBody
    simp only [HoldsOn, rootConstant_exact graph body values _ trueBody]
    exact ⟨fun _ => ⟨fun _ => false, trivial⟩, fun _ => trivial⟩
  · rename_i falseBody
    simp [HoldsOn, rootConstant_exact graph body values _ falseBody]
  · rfl

/-- Eliminate constant gates and quantifiers whose results are already forced. -/
def simplify : {nodes sets : Nat} → Formula Symbol nodes sets → Formula Symbol nodes sets
  | _, _, .negate body => negateSmart (simplify body)
  | _, _, .both left right => bothSmart (simplify left) (simplify right)
  | _, _, .chooseNode body => chooseNodeSmart (simplify body)
  | _, _, .chooseSet body => chooseSetSmart (simplify body)
  | _, _, other => other

theorem simplify_exact {Node : Type} (graph : RelationalStructure Symbol Node)
    (formula : Formula Symbol nodes sets) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    formula.simplify.HoldsOn graph values masks ↔ formula.HoldsOn graph values masks := by
  induction formula with
  | truth | labeled | child | same | member => rfl
  | negate _ ih => simp only [simplify, holdsOn_negateSmart, HoldsOn, ih]
  | both _ _ ihLeft ihRight => simp only [simplify, holdsOn_bothSmart, HoldsOn, ihLeft, ihRight]
  | chooseNode _ ih => simp only [simplify, holdsOn_chooseNodeSmart, HoldsOn, ih]
  | chooseSet _ ih => simp only [simplify, holdsOn_chooseSetSmart, HoldsOn, ih]

def compileSimplified [DecidableEq Symbol] (arity : Symbol → Nat) (formula : Formula Symbol 0 0) : FiniteMachine arity :=
  formula.simplify.compileClosed arity

theorem compileSimplified_exact [DecidableEq Symbol] {arity : Symbol → Nat} (formula : Formula Symbol 0 0)
    (tree : MacroTree.Tree arity) : (formula.compileSimplified arity).accepts tree = true ↔
      formula.HoldsOn tree.structure Fin.elim0 Fin.elim0 := by
  rw [compileSimplified, compileClosed_exact, simplify_exact]

theorem compileSimplified_agrees [DecidableEq Symbol] {arity : Symbol → Nat} (formula : Formula Symbol 0 0)
    (tree : MacroTree.Tree arity) :
    (formula.compileSimplified arity).accepts tree = (formula.compileClosed arity).accepts tree :=
  Bool.eq_iff_iff.2 ((formula.compileSimplified_exact tree).trans (formula.compileClosed_exact tree).symm)

end RwLog.Optimized.MsoTree.Formula
