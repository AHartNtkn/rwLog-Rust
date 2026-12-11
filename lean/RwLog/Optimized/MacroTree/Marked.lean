import RwLog.Optimized.MacroTreeEmpty

/-! A three-state ranked automaton for a first-order variable's single marked node. -/

namespace RwLog.Optimized.MacroTree

variable {Label Mark : Type} {arity : Label → Nat}

private def clipped (n : Nat) : Nat := min 2 n

private theorem clipped_add (a b : Nat) : clipped (a + b) = clipped (clipped a + clipped b) := by
  unfold clipped
  omega

private theorem clipped_twice (a : Nat) : clipped (clipped a) = clipped a := by
  simp [clipped]

private theorem clipped_sum (values : List Nat) : clipped (values.map clipped).sum = clipped values.sum := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [clipped_add (clipped head), clipped_twice, ih, ← clipped_add]

def markCount (marked : Label → Bool) (tree : Tree arity) : Nat :=
  tree.fold (fun label children => (marked label).toNat + (List.ofFn children).sum)

def singletonMark (marked : Label → Bool) : BottomUp arity (Fin 3) where
  transition label children :=
    ⟨clipped ((marked label).toNat + (List.ofFn (fun i => (children i).val)).sum), by
      exact Nat.lt_succ_of_le (Nat.min_le_left 2 _)⟩
  accepting count := count.val == 1

theorem singletonMark_run (marked : Label → Bool) (tree : Tree arity) :
    ((singletonMark marked).run tree).val = min 2 (markCount marked tree) := by
  change _ = clipped (markCount marked tree)
  induction tree with
  | node label children ih =>
    simp only [BottomUp.run, markCount, Tree.fold_node, singletonMark] at ih ⊢
    simp only [ih]
    let counts : Fin (arity label) → Nat := fun i => markCount marked (children i)
    change clipped ((marked label).toNat + (List.ofFn (fun i => clipped (counts i))).sum) =
      clipped ((marked label).toNat + (List.ofFn counts).sum)
    have format : List.ofFn (fun i => clipped (counts i)) = (List.ofFn counts).map clipped := List.map_ofFn.symm
    rw [format]
    rw [clipped_add (marked label).toNat, clipped_sum, ← clipped_add]

theorem singletonMark_accepts (marked : Label → Bool) (tree : Tree arity) :
    (singletonMark marked).accepts tree = true ↔ markCount marked tree = 1 := by
  change (((singletonMark marked).run tree).val == 1) = true ↔ _
  rw [singletonMark_run, beq_iff_eq]
  omega

private def markerArity (label : Bool × Bool) : Nat := if label.1 then 1 else 0

private def leaf (mark : Bool) : Tree markerArity := .node (false, mark) Fin.elim0

private def step (mark : Bool) (child : Tree markerArity) : Tree markerArity := .node (true, mark) (fun _ => child)

#guard (singletonMark Prod.snd).accepts (step false (leaf true))
#guard !((singletonMark Prod.snd).accepts (step true (leaf true)))
#guard !((singletonMark Prod.snd).accepts (step false (leaf false)))

end RwLog.Optimized.MacroTree
