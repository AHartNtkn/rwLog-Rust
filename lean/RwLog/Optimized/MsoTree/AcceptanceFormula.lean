import RwLog.Optimized.MsoTree.MarkedSemantics
import RwLog.Optimized.MsoTree.Quantification
import RwLog.Optimized.MsoTree.Subtrees

/-! Express acceptance by a finite ranked output automaton as a closed MSO sentence. -/

namespace RwLog.Optimized.MsoTree

open MacroTree

def Formula.allOf {Symbol : Type} {nodes sets : Nat} (parts : List (Formula Symbol nodes sets)) : Formula Symbol nodes sets :=
  .negate (Formula.anyOf (parts.map Formula.negate))

def Formula.everyNode {Symbol : Type} {nodes sets : Nat} (body : Formula Symbol (nodes + 1) sets) : Formula Symbol nodes sets :=
  .negate (.chooseNode (.negate body))

def Formula.implies {Symbol : Type} {nodes sets : Nat} (premise consequence : Formula Symbol nodes sets) : Formula Symbol nodes sets :=
  .negate (.both premise (.negate consequence))

theorem Formula.holdsOn_allOf {Symbol Node : Type} {nodes sets : Nat} (graph : RelationalStructure Symbol Node)
    (parts : List (Formula Symbol nodes sets)) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    (Formula.allOf parts).HoldsOn graph values masks ↔ ∀ part ∈ parts, part.HoldsOn graph values masks := by
  classical
  simp [allOf, Formula.HoldsOn, Formula.holdsOn_anyOf, List.mem_map]

theorem Formula.holdsOn_everyNode {Symbol Node : Type} {nodes sets : Nat} (graph : RelationalStructure Symbol Node)
    (body : Formula Symbol (nodes + 1) sets) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    body.everyNode.HoldsOn graph values masks ↔ ∀ node, graph.active node → body.HoldsOn graph (Fin.cons node values) masks := by
  classical
  simp [everyNode, Formula.HoldsOn]

theorem Formula.holdsOn_implies {Symbol Node : Type} {nodes sets : Nat} (graph : RelationalStructure Symbol Node)
    (premise consequence : Formula Symbol nodes sets) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    (premise.implies consequence).HoldsOn graph values masks ↔
      (premise.HoldsOn graph values masks → consequence.HoldsOn graph values masks) := by
  classical
  simp [implies, Formula.HoldsOn]

def assignments (width : Nat) : (count : Nat) → List (Fin count → Fin width)
  | 0 => [Fin.elim0]
  | count + 1 => (List.finRange width).flatMap fun first => (assignments width count).map (Fin.cons first)

theorem mem_assignments (width count : Nat) (assignment : Fin count → Fin width) : assignment ∈ assignments width count := by
  induction count with
  | zero => exact List.mem_singleton.mpr (funext fun i => i.elim0)
  | succ count ih =>
    simp only [assignments, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    refine ⟨assignment 0, fun i => assignment i.succ, ih _, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

private def childInState {labels width : Nat} (position : Nat) (state : Fin width) : Formula (Fin labels) 1 width :=
  .chooseNode (.both (.child position 1 0) (.member 0 state))

private def production {labels width : Nat} {arity : Fin labels → Nat} (machine : BottomUp arity (Fin width))
    (label : Fin labels) (children : Fin (arity label) → Fin width) : Formula (Fin labels) 1 width :=
  (Formula.both (.labeled label 0) (Formula.allOf ((List.finRange (arity label)).map fun i => childInState i.val (children i)))).implies
    (.member 0 (machine.transition label children))

private def productionRules {labels width : Nat} {arity : Fin labels → Nat}
    (machine : BottomUp arity (Fin width)) : Formula (Fin labels) 0 width :=
  Formula.everyNode (Formula.allOf ((List.finRange labels).flatMap fun label =>
    (assignments width (arity label)).map (production machine label)))

private def noParent {labels width : Nat} (slots : Nat) : Formula (Fin labels) 1 width :=
  .negate (.chooseNode (Formula.anyOf ((List.finRange slots).map fun slot => .child slot.val 0 1)))

private def rootRule {labels width : Nat} {arity : Fin labels → Nat} (machine : BottomUp arity (Fin width))
    (slots : Nat) : Formula (Fin labels) 0 width :=
  Formula.everyNode ((noParent slots).implies (Formula.allOf ((List.finRange width).map fun state =>
    (Formula.member 0 state).implies (if machine.accepting state then .truth else .negate .truth))))

def acceptanceSentence {labels width : Nat} {arity : Fin labels → Nat}
    (machine : BottomUp arity (Fin width)) (slots : Nat) : Formula (Fin labels) 0 0 :=
  let rules : Formula (Fin labels) 0 width := .both (productionRules machine) (rootRule machine slots)
  Formula.chooseSets width (rules.rename id (Fin.cast (Nat.zero_add width).symm))

section

variable {labels width : Nat} {arity : Fin labels → Nat}

private def FollowsRules (machine : BottomUp arity (Fin width)) (tree : Tree arity)
    (masks : Fin width → List Nat → Bool) : Prop :=
  ∀ path label, tree.atAddress path = some label → ∀ children : Fin (arity label) → Fin width,
    (∀ i, tree.structure.active (path ++ [i.val]) ∧ masks (children i) (path ++ [i.val]) = true) →
    masks (machine.transition label children) path = true

private def AcceptsRoot (machine : BottomUp arity (Fin width)) (masks : Fin width → List Nat → Bool) : Prop :=
  ∀ state, masks state [] = true → machine.accepting state = true

private theorem childInState_exact (tree : Tree arity) (path : List Nat) (position : Nat) (state : Fin width)
    (masks : Fin width → List Nat → Bool) (active : tree.structure.active path) :
    (childInState (labels := labels) position state).HoldsOn tree.structure (Fin.cons path Fin.elim0) masks ↔
      tree.structure.active (path ++ [position]) ∧ masks state (path ++ [position]) = true := by
  unfold childInState
  simp only [Formula.HoldsOn, Fin.cons_zero, Fin.cons_one]
  constructor
  · rintro ⟨child, _, ⟨rfl, _, live⟩, color⟩
    exact ⟨live, color⟩
  · rintro ⟨live, color⟩
    exact ⟨path ++ [position], live, ⟨rfl, active, live⟩, color⟩

private theorem production_exact (machine : BottomUp arity (Fin width)) (tree : Tree arity)
    (path : List Nat) (label : Fin labels) (children : Fin (arity label) → Fin width)
    (masks : Fin width → List Nat → Bool) (active : tree.structure.active path) :
    (production machine label children).HoldsOn tree.structure (Fin.cons path Fin.elim0) masks ↔
      (tree.atAddress path = some label ∧
        (∀ i, tree.structure.active (path ++ [i.val]) ∧ masks (children i) (path ++ [i.val]) = true) →
      masks (machine.transition label children) path = true) := by
  rw [production, Formula.holdsOn_implies]
  simp only [Formula.HoldsOn, Formula.holdsOn_allOf, Fin.cons_zero, List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro rule ⟨labelAt, edges⟩
    refine rule ⟨labelAt, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (childInState_exact tree path i.val _ masks active).mpr (edges i)
  · intro rule ⟨labelAt, edges⟩
    exact rule ⟨labelAt, fun i => (childInState_exact tree path i.val _ masks active).mp (edges _ ⟨i, rfl⟩)⟩

private theorem productionRules_exact (machine : BottomUp arity (Fin width)) (tree : Tree arity)
    (masks : Fin width → List Nat → Bool) :
    (productionRules machine).HoldsOn tree.structure Fin.elim0 masks ↔ FollowsRules machine tree masks := by
  rw [productionRules, Formula.holdsOn_everyNode]
  simp only [Formula.holdsOn_allOf, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · intro rules path label labelAt children edges
    have active : tree.structure.active path := ⟨label, labelAt⟩
    have yes := rules path active _ ⟨label, children, mem_assignments _ _ _, rfl⟩
    exact (production_exact machine tree path label children masks active).mp yes ⟨labelAt, edges⟩
  · rintro rules path active _ ⟨label, children, _, rfl⟩
    exact (production_exact machine tree path label children masks active).mpr (fun ⟨atLabel, edges⟩ =>
      rules path label atLabel children edges)

private theorem noParent_exact (tree : Tree arity) (path : List Nat) (slots : Nat)
    (bounds : ∀ f, arity f ≤ slots) (active : tree.structure.active path) (masks : Fin width → List Nat → Bool) :
    (noParent (labels := labels) slots).HoldsOn tree.structure (Fin.cons path Fin.elim0) masks ↔ path = [] := by
  unfold noParent
  simp only [Formula.HoldsOn, Formula.holdsOn_anyOf, List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro absent
    induction path using List.reverseRecOn with
    | nil => rfl
    | append_singleton parent last ih =>
      obtain ⟨label, atParent, childPosition⟩ := Tree.active_child active
      have slot : last < slots := childPosition.trans_le (bounds label)
      exact (absent ⟨parent, ⟨label, atParent⟩, _, ⟨⟨last, slot⟩, rfl⟩, rfl, ⟨label, atParent⟩, active⟩).elim
  · rintro rfl ⟨parent, _, _, ⟨slot, rfl⟩, edge⟩
    have empty : parent ++ [slot.val] = [] := edge.1.symm
    have impossible := (List.append_eq_nil_iff.mp empty).2
    contradiction

private theorem rootRule_exact (machine : BottomUp arity (Fin width)) (tree : Tree arity)
    (slots : Nat) (bounds : ∀ f, arity f ≤ slots) (masks : Fin width → List Nat → Bool) :
    (rootRule machine slots).HoldsOn tree.structure Fin.elim0 masks ↔ AcceptsRoot machine masks := by
  rw [rootRule, Formula.holdsOn_everyNode]
  simp only [Formula.holdsOn_implies, Formula.holdsOn_allOf, List.mem_map, List.mem_finRange, true_and]
  have acceptedTest (state : Fin width) (path : List Nat) :
      (if machine.accepting state then Formula.truth else Formula.negate Formula.truth : Formula (Fin labels) 1 width).HoldsOn
        tree.structure (Fin.cons path Fin.elim0) masks ↔ machine.accepting state = true := by
    cases machine.accepting state <;> simp [Formula.HoldsOn]
  constructor
  · intro root state yes
    have active : tree.structure.active [] := ⟨tree.rootLabel, by simp [Tree.atAddress]⟩
    have parentless := (noParent_exact tree [] slots bounds active masks).mpr rfl
    have rule := root [] active parentless _ ⟨state, rfl⟩
    exact (acceptedTest state []).mp ((Formula.holdsOn_implies _ _ _ _ _).mp rule yes)
  · rintro accepted path active parentless _ ⟨state, rfl⟩
    obtain rfl : path = [] := (noParent_exact tree path slots bounds active masks).mp parentless
    apply (Formula.holdsOn_implies _ _ _ _ _).mpr
    exact fun yes => (acceptedTest state []).mpr (accepted state yes)

private theorem follows_contains_run (machine : BottomUp arity (Fin width)) (tree : Tree arity)
    (masks : Fin width → List Nat → Bool) (rules : FollowsRules machine tree masks) (subtree : Tree arity) :
    ∀ path, tree.subtreeAt path = some subtree → masks (machine.run subtree) path = true := by
  induction subtree with
  | node label children ih =>
    intro path located
    have identified : tree.atAddress path = some label := by simp [Tree.atAddress_subtree, located, Tree.rootLabel]
    have run : machine.run (.node label children) = machine.transition label (fun i => machine.run (children i)) :=
      Tree.fold_node _ _ _
    rw [run]
    apply rules path label identified
    intro i
    have childAt := Tree.subtreeAt_child located i
    exact ⟨⟨(children i).rootLabel, by simp [Tree.atAddress_subtree, childAt]⟩, ih i _ childAt⟩

private def runMasks (machine : BottomUp arity (Fin width)) (tree : Tree arity) (state : Fin width) (path : List Nat) : Bool :=
  (tree.subtreeAt path).any fun subtree => machine.run subtree == state

private theorem runMasks_rules (machine : BottomUp arity (Fin width)) (tree : Tree arity) :
    FollowsRules machine tree (runMasks machine tree) := by
  intro path label atLabel states conditions
  rw [Tree.atAddress_subtree] at atLabel
  obtain ⟨subtree, located, sameLabel⟩ := Option.map_eq_some_iff.mp atLabel
  cases subtree with
  | node root children =>
    change root = label at sameLabel
    subst root
    have actual : states = fun i => machine.run (children i) := by
      funext i
      have atChild := (conditions i).2
      have locatedChild := Tree.subtreeAt_child located i
      rw [runMasks, locatedChild, Option.any_some, beq_iff_eq] at atChild
      exact atChild.symm
    rw [actual]
    have run : machine.run (.node label children) = machine.transition label (fun i => machine.run (children i)) :=
      Tree.fold_node _ _ _
    unfold runMasks
    rw [located, Option.any_some, run]
    exact BEq.rfl

theorem acceptanceSentence_exact (machine : BottomUp arity (Fin width)) (slots : Nat) (bounds : ∀ f, arity f ≤ slots)
    (tree : Tree arity) :
    (acceptanceSentence machine slots).HoldsOn tree.structure Fin.elim0 Fin.elim0 ↔ machine.accepts tree = true := by
  rw [acceptanceSentence, Formula.holdsOn_chooseSets]
  have masksSame (new : Fin width → List Nat → Bool) :
      (fun i => prepend width new Fin.elim0 (i.cast (Nat.zero_add width).symm)) = new := by
    funext i
    have indexEq : i.cast (Nat.zero_add width).symm = firstIndex (tail := 0) i := Fin.ext rfl
    rw [indexEq, prepend_first]
  simp only [Formula.holdsOn_rename, Function.comp_def, id_eq, masksSame, Formula.HoldsOn,
    productionRules_exact, rootRule_exact machine tree slots bounds]
  constructor
  · rintro ⟨masks, rules, accept⟩
    exact accept (machine.run tree) (follows_contains_run machine tree masks rules tree [] (by simp [Tree.subtreeAt]))
  · intro accepted
    refine ⟨runMasks machine tree, runMasks_rules machine tree, ?_⟩
    intro state found
    have same : machine.run tree = state := by simpa [runMasks, Tree.subtreeAt] using found
    exact same ▸ accepted

end

private def unaryArity (label : Fin 2) : Nat := label.val

private def parity : BottomUp unaryArity (Fin 2) where
  transition label children := if zero : label.val = 0 then 0 else
    if children ⟨0, Nat.pos_of_ne_zero zero⟩ = 0 then 1 else 0
  accepting state := state == 1

private def unaryLeaf : Tree unaryArity := .node 0 Fin.elim0

private def unaryOnce : Tree unaryArity := .node 1 (fun _ => unaryLeaf)

#guard ((acceptanceSentence parity 1).compileClosed unaryArity).accepts unaryOnce
#guard !(((acceptanceSentence parity 1).compileClosed unaryArity).accepts unaryLeaf)

end RwLog.Optimized.MsoTree
