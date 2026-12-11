import RwLog.Optimized.MsoTree.TreeShape

/-! Decide equivalence when a finite output cover has been checked. -/

namespace RwLog.Optimized.MsoTree

open MacroTree Formula

variable {Symbol : Type} {labels copies slots otherCopies otherSlots : Nat}
variable {inputArity : Symbol → Nat} {outputArity : Fin labels → Nat}

def Interpretation.Renders [DecidableEq Symbol] (spec : Interpretation Symbol labels copies slots)
    (input : Tree inputArity) (output : Tree outputArity) : Prop :=
  ∃ graph, spec.evaluate input.flatten = some graph ∧
    ∃ assign, FiniteView graph.structure output.flatten assign

def Interpretation.HasRankedViews [DecidableEq Symbol] (spec : Interpretation Symbol labels copies slots)
    (inputArity : Symbol → Nat) (outputArity : Fin labels → Nat) : Prop :=
  ∀ (input : Tree inputArity) graph, spec.evaluate input.flatten = some graph →
    ∃ output : Tree outputArity, ∃ assign, FiniteView graph.structure output.flatten assign

theorem Interpretation.preimageFormula_renders [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (views : spec.HasRankedViews inputArity outputArity)
    (input : Tree inputArity) (predicate : Formula (Fin labels) 0 0) :
    ((spec.preimageFormula predicate).compileClosed inputArity).accepts input = true ↔
      ∃ output : Tree outputArity, spec.Renders input output ∧ predicate.HoldsOn output.structure Fin.elim0 Fin.elim0 := by
  constructor
  · intro accepted
    cases evaluated : spec.evaluate input.flatten with
    | none =>
      rw [spec.preimageFormula_declined predicate input evaluated] at accepted
      contradiction
    | some graph =>
      obtain ⟨output, assign, view⟩ := views input graph evaluated
      exact ⟨output, ⟨graph, evaluated, assign, view⟩,
        (spec.preimageFormula_exact predicate input output evaluated view).mp accepted⟩
  · rintro ⟨output, ⟨graph, evaluated, assign, view⟩, holds⟩
    exact (spec.preimageFormula_exact predicate input output evaluated view).mpr holds

def Interpretation.compileOutputTree [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (output : Tree outputArity) : FiniteMachine inputArity :=
  (spec.preimageFormula (treeSentence slots output)).compileSimplified inputArity

theorem Interpretation.compileOutputTree_exact [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (views : spec.HasRankedViews inputArity outputArity)
    (bounded : ∀ label, outputArity label ≤ slots) (input : Tree inputArity) (expected : Tree outputArity) :
    (spec.compileOutputTree (inputArity := inputArity) expected).accepts input = true ↔ spec.Renders input expected := by
  rw [compileOutputTree, Formula.compileSimplified_agrees, spec.preimageFormula_renders views]
  simp only [treeSentence_exact slots bounded]
  exact ⟨fun ⟨_, renders, equalTree⟩ => equalTree ▸ renders, fun renders => ⟨expected, renders, rfl⟩⟩

def Interpretation.checkOutputCover [Fintype Symbol] [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (inputArity : Symbol → Nat) (outputs : List (Tree outputArity)) : Bool :=
  spec.compileDomain.isSubset ((spec.preimageFormula (anyOf (outputs.map (treeSentence slots)))).compileSimplified inputArity)

theorem Interpretation.checkOutputCover_exact [Fintype Symbol] [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (views : spec.HasRankedViews inputArity outputArity)
    (bounded : ∀ label, outputArity label ≤ slots) (outputs : List (Tree outputArity)) :
    spec.checkOutputCover inputArity outputs = true ↔ ∀ (input : Tree inputArity) graph,
      spec.evaluate input.flatten = some graph → ∃ output ∈ outputs, spec.Renders input output := by
  rw [checkOutputCover, FiniteMachine.isSubset_exact]
  simp only [Formula.compileSimplified_agrees, spec.compileDomain_exact, spec.preimageFormula_renders views, holdsOn_anyOf,
    List.mem_map]
  constructor
  · intro every input graph evaluated
    obtain ⟨output, renders, _, ⟨shape, mem, rfl⟩, holds⟩ := every input ⟨graph, evaluated⟩
    exact ⟨shape, mem, (treeSentence_exact slots bounded shape output).mp holds ▸ renders⟩
  · rintro all input ⟨graph, evaluated⟩
    obtain ⟨output, mem, renders⟩ := all input graph evaluated
    exact ⟨output, renders, _, ⟨output, mem, rfl⟩, (treeSentence_exact slots bounded output output).mpr rfl⟩

/-- The answer is absent when either interpretation has an output outside the supplied cover. -/
def Interpretation.checkFiniteEquivalent [Fintype Symbol] [DecidableEq Symbol]
    (left : Interpretation Symbol labels copies slots) (right : Interpretation Symbol labels otherCopies otherSlots)
    (inputArity : Symbol → Nat) (outputs : List (Tree outputArity)) : Option Bool :=
  if left.checkOutputCover inputArity outputs && right.checkOutputCover inputArity outputs then
    some (left.sameDomain right inputArity && outputs.all fun output =>
      (left.compileOutputTree (inputArity := inputArity) output).sameLanguage (right.compileOutputTree output))
  else none

theorem Interpretation.renders_unique [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (views : spec.HasRankedViews inputArity outputArity)
    (bounded : ∀ label, outputArity label ≤ slots) (input : Tree inputArity)
    {first second : Tree outputArity} (one : spec.Renders input first) (two : spec.Renders input second) : first = second := by
  have accepted := (spec.compileOutputTree_exact views bounded input first).mpr one
  obtain ⟨graph, found, assign, view⟩ := two
  rw [compileOutputTree, Formula.compileSimplified_agrees] at accepted
  have shapeHolds := (spec.preimageFormula_exact (treeSentence slots first) input second found view).mp accepted
  exact ((treeSentence_exact slots bounded first second).mp shapeHolds).symm

theorem Interpretation.checkFiniteEquivalent_exact [Fintype Symbol] [DecidableEq Symbol]
    (left : Interpretation Symbol labels copies slots) (right : Interpretation Symbol labels otherCopies otherSlots)
    (leftViews : left.HasRankedViews inputArity outputArity) (rightViews : right.HasRankedViews inputArity outputArity)
    (leftBound : ∀ label, outputArity label ≤ slots) (rightBound : ∀ label, outputArity label ≤ otherSlots)
    (outputs : List (Tree outputArity)) {decision : Bool}
    (checked : left.checkFiniteEquivalent right inputArity outputs = some decision) :
    decision = true ↔ ∀ (input : Tree inputArity) (output : Tree outputArity),
      left.Renders input output ↔ right.Renders input output := by
  unfold checkFiniteEquivalent at checked
  split at checked
  next covered =>
    rw [Bool.and_eq_true] at covered
    obtain ⟨leftCovered, rightCovered⟩ := covered
    have leftCover := (left.checkOutputCover_exact leftViews leftBound outputs).mp leftCovered
    have rightCover := (right.checkOutputCover_exact rightViews rightBound outputs).mp rightCovered
    rw [← Option.some.inj checked, Bool.and_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨_, comparisons⟩ input output
      have each (candidate : Tree outputArity) (listed : candidate ∈ outputs) :
          left.Renders input candidate ↔ right.Renders input candidate := by
        have states := ((left.compileOutputTree candidate).sameLanguage_exact (right.compileOutputTree candidate)).mp
          (comparisons candidate listed) input
        rw [← left.compileOutputTree_exact leftViews leftBound input candidate,
          ← right.compileOutputTree_exact rightViews rightBound input candidate, states]
      constructor
      · intro rendered
        have graphWitness := rendered
        obtain ⟨graph, evaluated, _, _⟩ := graphWitness
        obtain ⟨coveredOutput, listed, observed⟩ := leftCover input graph evaluated
        rw [left.renders_unique leftViews leftBound input rendered observed]
        exact (each coveredOutput listed).mp observed
      · intro rendered
        have graphWitness := rendered
        obtain ⟨graph, evaluated, _, _⟩ := graphWitness
        obtain ⟨coveredOutput, listed, observed⟩ := rightCover input graph evaluated
        rw [right.renders_unique rightViews rightBound input rendered observed]
        exact (each coveredOutput listed).mpr observed
    · intro every
      constructor
      · apply (left.sameDomain_exact right).mpr
        intro input
        constructor
        · rintro ⟨graph, evaluated⟩
          obtain ⟨output, _, rendered⟩ := leftCover input graph evaluated
          obtain ⟨result, found, _, _⟩ := (every input output).mp rendered
          exact ⟨result, found⟩
        · rintro ⟨graph, evaluated⟩
          obtain ⟨output, _, rendered⟩ := rightCover input graph evaluated
          obtain ⟨result, found, _, _⟩ := (every input output).mpr rendered
          exact ⟨result, found⟩
      · intro output _
        apply (FiniteMachine.sameLanguage_exact _ _).mpr
        intro input
        rw [Bool.eq_iff_iff, left.compileOutputTree_exact leftViews leftBound input output,
          right.compileOutputTree_exact rightViews rightBound input output]
        exact every input output
  next => contradiction

private def dropped : Interpretation Unit 1 0 0 where
  domain := .negate .truth
  label copy := copy.elim0
  child copy := copy.elim0

#guard dropped.checkFiniteEquivalent dropped (fun _ => 0) ([] : List (Tree (fun _ : Fin 1 => 0))) == some true
#guard ({ dropped with domain := .truth }).checkFiniteEquivalent dropped (fun _ => 0)
    ([] : List (Tree (fun _ : Fin 1 => 0))) == none

end RwLog.Optimized.MsoTree
