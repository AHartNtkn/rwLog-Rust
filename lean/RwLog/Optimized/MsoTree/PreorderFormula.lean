import RwLog.Optimized.MsoTree.Validity

/-! MSO formulas for navigating ranked output in child order. -/

namespace RwLog.Optimized.MsoTree

namespace Formula

variable {Symbol : Type} {nodes sets : Nat}

private def edgeClosed (slots : Nat) (mark : Fin sets) : Formula Symbol nodes sets :=
  everyNode (everyNode (everyFin slots fun slot =>
    implies (.both (.member 1 mark) (.child slot.val 1 0)) (.member 0 mark)))

private def forallSet (body : Formula Symbol nodes (sets + 1)) : Formula Symbol nodes sets :=
  .negate (.chooseSet (.negate body))

/-- Every edge-closed set containing `source` contains `target`. -/
def reaches (slots : Nat) (source target : Fin nodes) : Formula Symbol nodes sets :=
  forallSet (implies (.both (.member source 0) (edgeClosed slots 0)) (.member target 0))

variable {labels copies slots size : Nat} (graph : Relations labels copies slots size)

private theorem edgeClosed_exact (mark : Fin sets) (values : Fin nodes → Vertex copies size)
    (masks : Fin sets → Vertex copies size → Bool) :
    (edgeClosed (Symbol := Fin labels) slots mark).HoldsOn graph.structure values masks ↔
      ∀ parent, graph.Active parent → ∀ child, graph.Active child →
        masks mark parent = true → graph.Edge parent child → masks mark child = true := by
  simp only [edgeClosed, holdsOn_everyNode, holdsOn_everyFin, holdsOn_implies, HoldsOn,
    Fin.cons_zero, Fin.cons_succ, show (1 : Fin (nodes + 1 + 1)) = (0 : Fin (nodes + 1)).succ from rfl,
    Relations.structure]
  constructor
  · rintro closed parent present child reachable marked ⟨slot, edge⟩
    exact closed parent present child reachable slot ⟨marked, slot, rfl, edge⟩
  · intro closed parent present child reachable _ ⟨marked, actual, _, edge⟩
    exact closed parent present child reachable marked ⟨actual, edge⟩

theorem reaches_exact (edgesActive : ∀ parent child, graph.Edge parent child → graph.Active parent ∧ graph.Active child)
    (source target : Fin nodes) (values : Fin nodes → Vertex copies size) (masks : Fin sets → Vertex copies size → Bool) :
    (reaches (Symbol := Fin labels) slots source target).HoldsOn graph.structure values masks ↔
      graph.Reach (values source) (values target) := by
  classical
  change (¬ ∃ mark, ¬ (implies (.both (.member source 0) (edgeClosed slots 0)) (.member target 0)).HoldsOn graph.structure
      values (Fin.cons mark masks)) ↔ _
  rw [not_exists]
  simp only [not_not]
  simp only [holdsOn_implies, HoldsOn, edgeClosed_exact, Fin.cons_zero]
  constructor
  · intro captured
    let mark := fun node => decide (node ∈ graph.reachable (values source))
    have start : mark (values source) = true := decide_eq_true ((graph.mem_reachable _ _).mpr .start)
    have closed (parent : Vertex copies size) (_ : graph.Active parent) (child : Vertex copies size) (_ : graph.Active child)
        (present : mark parent = true) (edge : graph.Edge parent child) : mark child = true :=
      decide_eq_true ((graph.mem_reachable _ _).mpr (.extend ((graph.mem_reachable _ _).mp (of_decide_eq_true present)) edge))
    exact (graph.mem_reachable _ _).mp (of_decide_eq_true (captured mark ⟨start, closed⟩))
  · rintro linked mark ⟨start, closed⟩
    generalize endpoint : values target = finish at linked ⊢
    clear endpoint
    induction linked with
    | start => exact start
    | extend _ edge previous =>
      obtain ⟨parent, child⟩ := edgesActive _ _ edge
      exact closed _ parent _ child previous edge

theorem reaches_ranked {arity : Fin labels → Nat} {root : Vertex copies size} (ranked : graph.Ranked arity root)
    (source target : Fin nodes) (values : Fin nodes → Vertex copies size) (masks : Fin sets → Vertex copies size → Bool) :
    (reaches (Symbol := Fin labels) slots source target).HoldsOn graph.structure values masks ↔ graph.Reach (values source) (values target) :=
  reaches_exact graph (fun x y ⟨slot, present⟩ =>
    ⟨(ranked.localRules.2.2.1 slot x y present).1, (ranked.localRules.2.2.1 slot x y present).2.1⟩) source target values masks

private def orderedSlots (slots : Nat) : List (Fin slots × Fin slots) :=
  (List.finRange slots).flatMap (fun left => ((List.finRange slots).filter (fun right => left < right)).map (left, ·))

private theorem mem_orderedSlots (pair : Fin slots × Fin slots) : pair ∈ orderedSlots slots ↔ pair.1 < pair.2 := by
  obtain ⟨left, right⟩ := pair
  simp [orderedSlots]

private def earlierBranch (slots : Nat) (left right : Fin nodes) : Formula Symbol nodes sets :=
  .chooseNode (.chooseNode (.chooseNode (anyOf ((orderedSlots slots).map fun (first, second) =>
    .both (.both (.child first.val 2 1) (.child second.val 2 0))
      (.both (reaches slots 1 left.succ.succ.succ) (reaches slots 0 right.succ.succ.succ))))))

private theorem earlierBranch_exact {arity : Fin labels → Nat} {root : Vertex copies size} (ranked : graph.Ranked arity root)
    (left right : Fin nodes) (values : Fin nodes → Vertex copies size) (masks : Fin sets → Vertex copies size → Bool) :
    (earlierBranch (Symbol := Fin labels) slots left right).HoldsOn graph.structure values masks ↔
      ∃ parent first second, graph.Active parent ∧ graph.Active first ∧ graph.Active second ∧
        ∃ leftSlot rightSlot : Fin slots, leftSlot < rightSlot ∧ graph.child leftSlot parent first = true ∧
          graph.child rightSlot parent second = true ∧ graph.Reach first (values left) ∧ graph.Reach second (values right) := by
  change (∃ parent, graph.Active parent ∧ ∃ first, graph.Active first ∧ ∃ second, graph.Active second ∧
    (anyOf _).HoldsOn graph.structure (Fin.cons second (Fin.cons first (Fin.cons parent values))) masks) ↔ _
  simp only [holdsOn_anyOf, List.mem_map, exists_exists_and_eq_and, mem_orderedSlots]
  have compares (parent first second : Vertex copies size) (position : Fin slots × Fin slots) :
      (.both (.both (.child position.1.val 2 1) (.child position.2.val 2 0))
        (.both (reaches slots 1 left.succ.succ.succ) (reaches slots 0 right.succ.succ.succ)) : Formula (Fin labels) (nodes + 1 + 1 + 1) sets).HoldsOn
        graph.structure (Fin.cons second (Fin.cons first (Fin.cons parent values))) masks ↔
        (graph.child position.1 parent first = true ∧ graph.child position.2 parent second = true) ∧
          graph.Reach first (values left) ∧ graph.Reach second (values right) := by
    simp only [HoldsOn, graph.child_exact, reaches_ranked graph ranked, Fin.cons_zero, Fin.cons_succ,
      show (1 : Fin (nodes + 1 + 1 + 1)) = (0 : Fin (nodes + 1 + 1)).succ from rfl,
      show (2 : Fin (nodes + 1 + 1 + 1)) = (0 : Fin (nodes + 1)).succ.succ from rfl]
  simp only [compares]
  constructor
  · rintro ⟨parent, hp, first, hf, second, hs, ⟨i, j⟩, slots, ⟨leftEdge, rightEdge⟩, leftReach, rightReach⟩
    exact ⟨parent, first, second, hp, hf, hs, i, j, slots, leftEdge, rightEdge, leftReach, rightReach⟩
  · rintro ⟨parent, first, second, hp, hf, hs, i, j, slots, leftEdge, rightEdge, leftReach, rightReach⟩
    exact ⟨parent, hp, first, hf, second, hs, (i, j), slots, ⟨leftEdge, rightEdge⟩, leftReach, rightReach⟩

/-- A proper ancestor comes first. Otherwise an earlier child subtree comes first. -/
def preorderBefore (slots : Nat) (left right : Fin nodes) : Formula Symbol nodes sets :=
  anyOf [.both (reaches slots left right) (.negate (.same left right)), earlierBranch slots left right]

theorem preorderBefore_exact {arity : Fin labels → Nat} {root : Vertex copies size} (ranked : graph.Ranked arity root)
    (left right : Fin nodes) (values : Fin nodes → Vertex copies size) (masks : Fin sets → Vertex copies size → Bool) :
    (preorderBefore (Symbol := Fin labels) slots left right).HoldsOn graph.structure values masks ↔
      (graph.Reach (values left) (values right) ∧ values left ≠ values right) ∨
      ∃ parent first second, graph.Active parent ∧ graph.Active first ∧ graph.Active second ∧
        ∃ leftSlot rightSlot : Fin slots, leftSlot < rightSlot ∧ graph.child leftSlot parent first = true ∧
          graph.child rightSlot parent second = true ∧ graph.Reach first (values left) ∧ graph.Reach second (values right) := by
  rw [preorderBefore, holdsOn_anyOf]
  simp [HoldsOn, reaches_ranked graph ranked, earlierBranch_exact graph ranked]

end Formula

private def orderedExample : Input (Fin 1) 3 where
  label _ := 0
  child slot parent child := decide (parent = 0 ∧ ((slot = 0 ∧ child = 2) ∨ (slot = 1 ∧ child = 1)))

private def beforeExample (left right : Fin 3) : Bool :=
  (Formula.preorderBefore (Symbol := Fin 1) (sets := 0) 2 (0 : Fin 2) 1).evaluate orderedExample
    (fun index => if index = 0 then left else right) Fin.elim0

#guard beforeExample 0 2
#guard beforeExample 2 1
#guard !(beforeExample 1 2)
#guard !(beforeExample 2 2)

end RwLog.Optimized.MsoTree
