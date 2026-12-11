import RwLog.Optimized.MacroTree

/-! A ranked tree is determined by its preorder label word. -/

namespace RwLog.Optimized.MacroTree.Tree

variable {Label : Type} {arity : Label → Nat}

def preorderWord (tree : Tree arity) : List Label :=
  tree.fold fun label children => label :: (List.ofFn children).flatten

@[simp] theorem preorderWord_node (label : Label) (children : Fin (arity label) → Tree arity) :
    (Tree.node label children).preorderWord = label :: (List.ofFn fun i => (children i).preorderWord).flatten :=
  Tree.fold_node _ _ _

private theorem cancelForest {n : Nat} (first second : Fin n → Tree arity) (pad₁ pad₂ : List Label)
    (cancel : ∀ i other before after,
      (first i).preorderWord ++ before = other.preorderWord ++ after → first i = other ∧ before = after)
    (words : (List.ofFn fun i => (first i).preorderWord).flatten ++ pad₁ =
      (List.ofFn fun i => (second i).preorderWord).flatten ++ pad₂) : first = second ∧ pad₁ = pad₂ := by
  induction n with
  | zero => exact ⟨funext fun i => i.elim0, by simpa using words⟩
  | succ n ih =>
    simp only [List.ofFn_succ, List.flatten_cons, List.append_assoc] at words
    obtain ⟨head, tail⟩ := cancel 0 _ _ _ words
    obtain ⟨children, pads⟩ := ih (fun i => first i.succ) (fun i => second i.succ) (fun i => cancel i.succ) tail
    exact ⟨funext fun i => Fin.cases head (congrFun children) i, pads⟩

/-- One ranked tree can be read from the front of a word without consuming any suffix. -/
theorem preorderWord_cancel (first second : Tree arity) (pad₁ pad₂ : List Label)
    (combined : first.preorderWord ++ pad₁ = second.preorderWord ++ pad₂) :
    first = second ∧ pad₁ = pad₂ := by
  induction first generalizing second pad₁ pad₂ with
  | node label children ih =>
    cases second with
    | node other rest =>
      simp only [preorderWord_node, List.cons_append, List.cons.injEq] at combined
      obtain ⟨rfl, tails⟩ := combined
      obtain ⟨same, pads⟩ := cancelForest children rest pad₁ pad₂ ih tails
      exact ⟨congrArg (Tree.node label) same, pads⟩

theorem preorderWord_injective : Function.Injective (preorderWord (arity := arity)) := by
  intro first second equal
  exact (preorderWord_cancel first second [] [] (congrArg (· ++ []) equal)).1

theorem preorderWord_difference (first second : Tree arity) : first ≠ second ↔
    first.preorderWord.length ≠ second.preorderWord.length ∨
      ∃ (position : Nat) (inFirst : position < first.preorderWord.length) (inSecond : position < second.preorderWord.length),
        first.preorderWord[position] ≠ second.preorderWord[position] := by
  classical
  constructor
  · intro different
    by_cases lengths : first.preorderWord.length = second.preorderWord.length
    · right
      by_contra absent
      apply different
      apply preorderWord_injective
      apply List.ext_getElem lengths
      intro position inFirst inSecond
      by_contra mismatch
      exact absent ⟨position, inFirst, inSecond, mismatch⟩
    · exact .inl lengths
  · rintro (difference | ⟨position, inFirst, inSecond, difference⟩) rfl
    · exact difference rfl
    · exact difference rfl

private def exampleRank (label : Fin 3) : Nat := if label = 2 then 2 else 0

private def wordExample (swap : Bool) : Tree exampleRank := .node 2 fun index =>
  if (index.val == 0) == swap then .node 1 Fin.elim0 else .node 0 Fin.elim0

#guard (wordExample false).preorderWord == [2, 0, 1]
#guard (wordExample true).preorderWord == [2, 1, 0]

end RwLog.Optimized.MacroTree.Tree
