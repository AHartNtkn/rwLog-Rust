import RwLog.Optimized.MsoTree.Preimage
import RwLog.Optimized.MsoTree.Validity
import RwLog.Optimized.MacroTree.Discover
import RwLog.Optimized.MsoTree.Simplify

/-! A whole-domain ranked-output check by automaton emptiness. -/

namespace RwLog.Optimized.MsoTree

open Formula MacroTree

private def copyLabel {Symbol : Type} {labels copies slots : Nat}
    (spec : Interpretation Symbol labels copies slots) (copy : Fin copies) (node : Fin 2) : Formula Symbol 2 0 :=
  anyOf ((List.finRange labels).map fun label => spec.pullback (sets := 0) (.labeled label node) (fun _ => copy))

private def childCopies {copies : Nat} (parent child : Fin copies) (index : Fin 2) : Fin copies :=
  if index = 0 then child else parent

private def endpointCondition {Symbol : Type} {labels copies slots : Nat}
    (spec : Interpretation Symbol labels copies slots) (parent child : Fin copies) (slot : Fin slots) : Formula Symbol 0 0 :=
  everyNode (everyNode (implies (spec.pullback (sets := 0) (.child slot.val 1 0) (childCopies parent child))
    (.both (copyLabel spec parent 1) (copyLabel spec child 0))))

/-- Test child endpoints over every copy, including vertices that lack an output label. -/
def Interpretation.endpointSentence {Symbol : Type} {labels copies slots : Nat}
    (spec : Interpretation Symbol labels copies slots) : Formula Symbol 0 0 :=
  everyFin copies fun parent => everyFin copies fun child => everyFin slots (endpointCondition spec parent child)

section Endpoints

variable {Symbol : Type} {labels copies slots size : Nat}
variable {spec : Interpretation Symbol labels copies slots} {input : Input Symbol size}
variable {output : Relations labels copies slots size}
variable (exactFormulas : Interprets spec input output)

include exactFormulas in
private theorem copyLabel_exact (copy : Fin copies) (node : Fin 2) (values : Fin 2 → Fin size) :
    (copyLabel spec copy node).HoldsOn input.structure values Fin.elim0 ↔ output.Active (copy, values node) := by
  rw [copyLabel, holdsOn_anyOf]
  simp only [List.mem_map, List.mem_finRange, true_and]
  have each (label : Fin labels) :
      (spec.pullback (sets := 0) (.labeled label node) (fun _ => copy)).HoldsOn input.structure values Fin.elim0 ↔
        output.label (copy, values node) label = true :=
    (holdsOn_input _ _ _ _).trans (Interpretation.pullback_holds exactFormulas (.labeled label node) (fun _ => copy) values)
  exact ⟨fun ⟨_, ⟨label, rfl⟩, present⟩ => ⟨label, (each label).mp present⟩,
    fun ⟨label, present⟩ => ⟨_, ⟨label, rfl⟩, (each label).mpr present⟩⟩

include exactFormulas in
private theorem endpointCondition_exact (parent child : Fin copies) (slot : Fin slots) :
    (endpointCondition spec parent child slot).HoldsOn input.structure Fin.elim0 Fin.elim0 ↔
      ∀ x y, output.child slot (parent, x) (child, y) = true → output.Active (parent, x) ∧ output.Active (child, y) := by
  rw [endpointCondition]
  simp only [holdsOn_everyNode, Input.structure, true_implies]
  apply forall_congr' fun x => forall_congr' fun y => ?_
  let values : Fin 2 → Fin size := Fin.cons y (Fin.cons x Fin.elim0)
  change (implies (spec.pullback (sets := 0) (.child slot.val 1 0) (childCopies parent child))
    (.both (copyLabel spec parent 1) (copyLabel spec child 0))).HoldsOn input.structure values Fin.elim0 ↔ _
  rw [holdsOn_implies]
  have edge : (spec.pullback (sets := 0) (.child slot.val 1 0) (childCopies parent child)).HoldsOn input.structure values Fin.elim0 ↔
      output.child slot (parent, x) (child, y) = true := by
    rw [holdsOn_input, Interpretation.pullback_holds exactFormulas]
    change output.structure.child slot.val (parent, x) (child, y) ↔ _
    exact output.child_exact slot (parent, x) (child, y)
  change (_ → _ ∧ _) ↔ _
  rw [edge, copyLabel_exact exactFormulas, copyLabel_exact exactFormulas]
  rfl

include exactFormulas in
theorem Interpretation.endpointSentence_exact :
    spec.endpointSentence.Holds input Fin.elim0 Fin.elim0 ↔
      ∀ slot x y, output.child slot x y = true → output.Active x ∧ output.Active y := by
  rw [← holdsOn_input, Interpretation.endpointSentence]
  simp only [holdsOn_everyFin, endpointCondition_exact exactFormulas]
  exact ⟨fun h slot x y => h x.1 y.1 slot x.2 y.2, fun h parent child slot x y => h slot (parent, x) (child, y)⟩

end Endpoints

variable {Symbol : Type} {labels copies slots : Nat} {inputArity : Symbol → Nat}

def Interpretation.invalidOutputSentence (spec : Interpretation Symbol labels copies slots)
    (outputArity : Fin labels → Nat) : Formula Symbol 0 0 :=
  .both spec.domain (.negate (.both spec.endpointSentence (spec.pullback (rankedSentence outputArity slots) Fin.elim0)))

theorem Interpretation.invalidOutputSentence_exact [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (outputArity : Fin labels → Nat) (tree : Tree inputArity) :
    (spec.invalidOutputSentence outputArity).HoldsOn tree.structure Fin.elim0 Fin.elim0 ↔
      ∃ graph, spec.evaluate tree.flatten = some graph ∧ ¬ ∃ root, graph.Ranked outputArity root := by
  rw [← Formula.holds_flatten]
  have evaluated := spec.evaluate_spec tree.flatten
  cases result : spec.evaluate tree.flatten with
  | none =>
    rw [result] at evaluated
    exact ⟨fun invalid => (evaluated invalid.1).elim, by simp⟩
  | some graph =>
    rw [result] at evaluated
    have exactFormulas := spec.interprets_of_evaluate tree.flatten result
    have noVariables : (fun i : Fin 0 => ((Fin.elim0 : Fin 0 → Fin copies) i,
        (Fin.elim0 : Fin 0 → Fin tree.addresses.length) i)) = Fin.elim0 := funext fun i => i.elim0
    change (spec.domain.Holds tree.flatten Fin.elim0 Fin.elim0 ∧ ¬ (
      spec.endpointSentence.Holds tree.flatten Fin.elim0 Fin.elim0 ∧
      (spec.pullback (rankedSentence outputArity slots) Fin.elim0).Holds tree.flatten Fin.elim0 Fin.elim0)) ↔ _
    rw [and_iff_right evaluated.1, Interpretation.endpointSentence_exact exactFormulas,
      Interpretation.pullback_holds exactFormulas, noVariables]
    have correct : ((∀ slot x y, graph.child slot x y = true → graph.Active x ∧ graph.Active y) ∧
        (rankedSentence outputArity slots).HoldsOn graph.structure Fin.elim0 Fin.elim0) ↔
        ∃ root, graph.Ranked outputArity root := by
      constructor
      · rintro ⟨endpoints, sentence⟩
        exact (graph.rankedSentence_exact outputArity endpoints).mp sentence
      · rintro ⟨root, ranked⟩
        have endpoints : ∀ slot x y, graph.child slot x y = true → graph.Active x ∧ graph.Active y :=
          fun slot x y found => ⟨(ranked.localRules.2.2.1 slot x y found).1,
            (ranked.localRules.2.2.1 slot x y found).2.1⟩
        exact ⟨endpoints, (graph.rankedSentence_exact outputArity endpoints).mpr ⟨root, ranked⟩⟩
    rw [correct]
    simp

def FiniteMachine.empty [Fintype Symbol] (machine : FiniteMachine inputArity) : Bool :=
  letI : Finite machine.State := @Finite.of_fintype _ (machine.finite ())
  letI := machine.equality
  machine.machine.isEmptyDiscovered

theorem FiniteMachine.empty_exact [Fintype Symbol] (machine : FiniteMachine inputArity) :
    machine.empty = true ↔ ∀ tree, machine.accepts tree = false := by
  let _ : Finite machine.State := @Finite.of_fintype _ (machine.finite ())
  let _ := machine.equality
  exact machine.machine.isEmptyDiscovered_exact

def Interpretation.checkDomain [Fintype Symbol] [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (inputArity : Symbol → Nat) (outputArity : Fin labels → Nat) : Bool :=
  ((spec.invalidOutputSentence outputArity).compileSimplified inputArity).empty

theorem Interpretation.checkDomain_exact [Fintype Symbol] [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (outputArity : Fin labels → Nat) :
    spec.checkDomain inputArity outputArity = true ↔ ∀ (tree : Tree inputArity) graph,
      spec.evaluate tree.flatten = some graph → ∃ root, graph.Ranked outputArity root := by
  classical
  rw [checkDomain, FiniteMachine.empty_exact]
  constructor
  · intro rejects tree graph result
    by_contra absent
    have invalid := (spec.invalidOutputSentence_exact outputArity tree).mpr ⟨graph, result, absent⟩
    have accepts := (Formula.compileSimplified_exact _ _).mpr invalid
    exact (Bool.eq_false_iff.mp (rejects tree)) accepts
  · intro valid tree
    rw [Bool.eq_false_iff]
    intro accepts
    have invalid := (Formula.compileSimplified_exact _ _).mp accepts
    obtain ⟨graph, result, absent⟩ := (spec.invalidOutputSentence_exact outputArity tree).mp invalid
    exact absent (valid tree graph result)

private def emptyOutput : Interpretation Unit 1 0 0 where
  domain := .truth
  label copy := copy.elim0
  child copy := copy.elim0

#guard !(emptyOutput.checkDomain (fun _ => 0) (fun _ => 0))
#guard ({ emptyOutput with domain := .negate .truth }).checkDomain (fun _ => 0) (fun _ => 0)

end RwLog.Optimized.MsoTree
