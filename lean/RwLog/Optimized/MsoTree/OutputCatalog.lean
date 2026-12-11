import RwLog.Optimized.MsoTree.FiniteOutputEquivalence
import RwLog.Optimized.MsoTree.Reconstruction

/-! Check ranked transduction equivalence for a fixed bound on output height. -/

namespace RwLog.Optimized.MsoTree

open MacroTree

private def assignmentsFrom {A : Type} (items : List A) : (count : Nat) → List (Fin count → A)
  | 0 => [Fin.elim0]
  | n + 1 => items.flatMap fun head => (assignmentsFrom items n).map (Fin.cons head)

private theorem mem_assignmentsFrom {A : Type} (items : List A) (count : Nat) (assignment : Fin count → A) :
    assignment ∈ assignmentsFrom items count ↔ ∀ i, assignment i ∈ items := by
  induction count with
  | zero =>
    have unique : assignment = Fin.elim0 := funext fun i => i.elim0
    exact ⟨fun _ i => i.elim0, fun _ => by simp [assignmentsFrom, unique]⟩
  | succ n ih =>
    simp only [assignmentsFrom, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨head, hhead, tail, htail, rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hhead
      · simpa only [Fin.cons_succ] using (ih tail).mp htail j
    · intro present
      let tail : Fin n → A := fun i => assignment i.succ
      refine ⟨assignment 0, present 0, tail, (ih tail).mpr (fun i => present i.succ), ?_⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

/-- The finite list of all ranked trees with at most `height` nodes on each root path. -/
def outputCatalog {labels : Nat} (arity : Fin labels → Nat) : (height : Nat) → List (Tree arity)
  | 0 => []
  | height + 1 =>
    let smaller := outputCatalog arity height
    (List.finRange labels).flatMap fun name => (assignmentsFrom smaller (arity name)).map (Tree.node name)

def WithinHeight {labels : Nat} {arity : Fin labels → Nat} : Nat → Tree arity → Prop
  | 0, _ => False
  | height + 1, .node _ children => ∀ child, WithinHeight height (children child)

theorem outputCatalog_exact {labels : Nat} {arity : Fin labels → Nat} (height : Nat) (tree : Tree arity) :
    tree ∈ outputCatalog arity height ↔ WithinHeight height tree := by
  induction height generalizing tree with
  | zero => simp [outputCatalog, WithinHeight]
  | succ height ih =>
    cases tree with
    | node name children =>
      simp only [outputCatalog, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, WithinHeight]
      constructor
      · rintro ⟨_, _, found, equal⟩
        injection equal with sameName sameChildren
        subst sameName
        obtain rfl := eq_of_heq sameChildren
        exact fun i => (ih _).mp ((mem_assignmentsFrom _ _ _).mp found i)
      · intro covered
        exact ⟨name, children, (mem_assignmentsFrom _ _ _).mpr (fun i => (ih (children i)).mpr (covered i)), rfl⟩

variable {Symbol : Type} {labels copies slots rightCopies rightSlots : Nat}
variable {inputArity : Symbol → Nat} {outputArity : Fin labels → Nat}

theorem Interpretation.rankedViews_of_checkDomain [Fintype Symbol] [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (valid : spec.checkDomain inputArity outputArity = true) :
    spec.HasRankedViews inputArity outputArity := by
  intro input graph evaluated
  have ranked := (spec.checkDomain_exact outputArity).mp valid input graph evaluated
  obtain ⟨root, checked⟩ := (graph.check_some_iff outputArity).mpr ranked
  obtain ⟨output, _, view⟩ := graph.reconstruct_checked checked
  exact ⟨output, graph.atIndex root output, view⟩

theorem Interpretation.renders_evaluateTree_exact [Fintype Symbol] [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (valid : spec.checkDomain inputArity outputArity = true)
    (bounded : ∀ label, outputArity label ≤ slots) (input : Tree inputArity) (output : Tree outputArity) :
    spec.Renders input output ↔ spec.evaluateTree outputArity input = some output := by
  constructor
  · intro rendered
    have graphWitness := rendered
    obtain ⟨graph, evaluated, _, _⟩ := graphWitness
    have ranked := (spec.checkDomain_exact outputArity).mp valid input graph evaluated
    obtain ⟨_, checked⟩ := (graph.check_some_iff outputArity).mpr ranked
    obtain ⟨actual, built, view⟩ := graph.reconstruct_checked checked
    have equal := spec.renders_unique (spec.rankedViews_of_checkDomain valid) bounded input rendered
      ⟨graph, evaluated, _, view⟩
    rw [Interpretation.evaluateTree, evaluated, Option.bind_some, built, equal]
  · intro built
    obtain ⟨graph, evaluated, made⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, view⟩ := graph.reconstruct_finiteView made
    exact ⟨graph, evaluated, _, view⟩

/-- Check both domains and the proposed height bound before comparing the output languages. -/
def Interpretation.checkBoundedEquivalent [Fintype Symbol] [DecidableEq Symbol]
    (left : Interpretation Symbol labels copies slots) (right : Interpretation Symbol labels rightCopies rightSlots)
    (inputArity : Symbol → Nat) (outputArity : Fin labels → Nat) (height : Nat) : Option Bool :=
  if (∀ label, outputArity label ≤ slots ∧ outputArity label ≤ rightSlots) ∧
      left.checkDomain inputArity outputArity = true ∧ right.checkDomain inputArity outputArity = true then
    left.checkFiniteEquivalent right inputArity (outputCatalog outputArity height)
  else none

theorem Interpretation.checkBoundedEquivalent_exact [Fintype Symbol] [DecidableEq Symbol]
    (left : Interpretation Symbol labels copies slots) (right : Interpretation Symbol labels rightCopies rightSlots)
    (height : Nat) {decision : Bool}
    (checked : left.checkBoundedEquivalent right inputArity outputArity height = some decision) :
    decision = true ↔ ∀ input : Tree inputArity,
      left.evaluateTree outputArity input = right.evaluateTree outputArity input := by
  unfold checkBoundedEquivalent at checked
  split at checked
  next admitted =>
    obtain ⟨bounds, leftValid, rightValid⟩ := admitted
    have leftBound (label : Fin labels) := (bounds label).1
    have rightBound (label : Fin labels) := (bounds label).2
    rw [left.checkFiniteEquivalent_exact right (left.rankedViews_of_checkDomain leftValid)
      (right.rankedViews_of_checkDomain rightValid) leftBound rightBound _ checked]
    simp only [left.renders_evaluateTree_exact leftValid leftBound, right.renders_evaluateTree_exact rightValid rightBound]
    exact ⟨fun equivalent input => Option.ext (equivalent input), fun equal input output => by rw [equal input]⟩
  next => contradiction

theorem Interpretation.checkBoundedEquivalent_decides [Fintype Symbol] [DecidableEq Symbol]
    (left : Interpretation Symbol labels copies slots) (right : Interpretation Symbol labels rightCopies rightSlots)
    (height : Nat) (leftValid : left.checkDomain inputArity outputArity = true)
    (rightValid : right.checkDomain inputArity outputArity = true)
    (bounds : ∀ label, outputArity label ≤ slots ∧ outputArity label ≤ rightSlots) :
    (left.checkBoundedEquivalent right inputArity outputArity height).isSome = true ↔
      (∀ (input : Tree inputArity) graph, left.evaluate input.flatten = some graph →
        ∃ output : Tree outputArity, WithinHeight height output ∧ left.Renders input output) ∧
      (∀ (input : Tree inputArity) graph, right.evaluate input.flatten = some graph →
        ∃ output : Tree outputArity, WithinHeight height output ∧ right.Renders input output) := by
  have admitted := And.intro bounds (And.intro leftValid rightValid)
  rw [checkBoundedEquivalent, ite_eq_left admitted, Interpretation.checkFiniteEquivalent]
  split
  · rename_i covers
    rw [Bool.and_eq_true] at covers
    simp only [Option.isSome_some, true_iff]
    refine ⟨?_, ?_⟩
    · simpa only [outputCatalog_exact] using
        (left.checkOutputCover_exact (left.rankedViews_of_checkDomain leftValid) (fun name => (bounds name).1) _).mp covers.1
    · simpa only [outputCatalog_exact] using
        (right.checkOutputCover_exact (right.rankedViews_of_checkDomain rightValid) (fun name => (bounds name).2) _).mp covers.2
  · rename_i exceeds
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    rintro ⟨leftBounded, rightBounded⟩
    apply exceeds
    rw [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · apply (left.checkOutputCover_exact (left.rankedViews_of_checkDomain leftValid) (fun name => (bounds name).1) _).mpr
      simpa only [outputCatalog_exact] using leftBounded
    · apply (right.checkOutputCover_exact (right.rankedViews_of_checkDomain rightValid) (fun name => (bounds name).2) _).mpr
      simpa only [outputCatalog_exact] using rightBounded

#guard (outputCatalog (fun label : Fin 2 => label.val) 0).length == 0
#guard (outputCatalog (fun label : Fin 2 => label.val) 3).length == 3

private def leafOutput (selected : Fin 2) : Interpretation Unit 2 1 0 where
  domain := .truth
  label _ name := if name = selected then .truth else .negate .truth
  child _ _ slot := slot.elim0

#guard (leafOutput 0).checkDomain (fun _ => 0) (fun _ => 0)
#guard (leafOutput 0).checkBoundedEquivalent (leafOutput 0) (fun _ => 0) (fun _ => 0) 1 == some true
#guard (leafOutput 0).checkBoundedEquivalent (leafOutput 1) (fun _ => 0) (fun _ => 0) 1 == some false
#guard ((leafOutput 0).checkBoundedEquivalent (leafOutput 0) (fun _ => 0) (fun _ => 0) 0).isNone

private def unaryConstant (selected : Fin 2) : Interpretation Bool 2 1 0 where
  domain := .truth
  label _ name := if name = selected then .negate (.chooseNode (.child 0 0 1)) else .negate .truth
  child _ _ slot := slot.elim0

#guard (unaryConstant 0).checkDomain Bool.toNat (fun _ => 0)
#guard (unaryConstant 0).checkBoundedEquivalent (unaryConstant 1) Bool.toNat (fun _ => 0) 1 == some false

end RwLog.Optimized.MsoTree
