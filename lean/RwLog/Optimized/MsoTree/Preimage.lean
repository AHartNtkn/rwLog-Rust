import RwLog.Optimized.MsoTree.AcceptanceFormula
import RwLog.Optimized.MsoTree.FiniteView
import RwLog.Optimized.MsoTree.Pullback

/-! Recognize the preimage of a regular ranked tree language under an MSO interpretation. -/

namespace RwLog.Optimized.MsoTree

open MacroTree

variable {Symbol : Type} {labels copies slots width : Nat}
variable {inputArity : Symbol → Nat} {outputArity : Fin labels → Nat}

def Interpretation.preimageFormula (spec : Interpretation Symbol labels copies slots)
    (output : Formula (Fin labels) 0 0) : Formula Symbol 0 0 :=
  .both spec.domain (spec.pullback output Fin.elim0)

def Interpretation.preimageSentence (spec : Interpretation Symbol labels copies slots)
    (output : BottomUp outputArity (Fin width)) : Formula Symbol 0 0 :=
  spec.preimageFormula (acceptanceSentence output slots)

def Interpretation.compilePreimage [DecidableEq Symbol] (spec : Interpretation Symbol labels copies slots)
    (output : BottomUp outputArity (Fin width)) : FiniteMachine inputArity :=
  (spec.preimageSentence output).compileClosed inputArity

theorem FiniteView.holds_closed {InputSymbol Node : Type} {size : Nat}
    {graph : RelationalStructure InputSymbol Node} {input : Input InputSymbol size} {atIndex : Fin size → Node}
    (view : FiniteView graph input atIndex) (formula : Formula InputSymbol 0 0) :
    formula.Holds input Fin.elim0 Fin.elim0 ↔ formula.HoldsOn graph Fin.elim0 Fin.elim0 := by
  have aligned (set : Fin 0) (i : Fin size) :
      (Fin.elim0 : Fin 0 → Fin size → Bool) set i = (Fin.elim0 : Fin 0 → Node → Bool) set (atIndex i) := set.elim0
  have emptyValues : atIndex ∘ (Fin.elim0 : Fin 0 → Fin size) = Fin.elim0 := funext fun i => i.elim0
  simpa only [emptyValues] using view.holds_exact formula Fin.elim0 Fin.elim0 Fin.elim0 aligned

theorem Interpretation.preimageFormula_exact [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (outputSentence : Formula (Fin labels) 0 0)
    (inputTree : Tree inputArity) (outputTree : Tree outputArity)
    {graph : Relations labels copies slots inputTree.addresses.length}
    (result : spec.evaluate inputTree.flatten = some graph)
    {assign : Fin outputTree.addresses.length → Vertex copies inputTree.addresses.length}
    (view : FiniteView graph.structure outputTree.flatten assign) :
    ((spec.preimageFormula outputSentence).compileClosed inputArity).accepts inputTree = true ↔
      outputSentence.HoldsOn outputTree.structure Fin.elim0 Fin.elim0 := by
  rw [Formula.compileClosed_exact, ← Formula.holds_flatten]
  have evaluated := spec.evaluate_spec inputTree.flatten
  rw [result] at evaluated
  have allowed := evaluated.1
  change (spec.domain.Holds inputTree.flatten Fin.elim0 Fin.elim0 ∧
    (spec.pullback outputSentence Fin.elim0).Holds inputTree.flatten Fin.elim0 Fin.elim0) ↔ _
  have emptyValues : (fun i : Fin 0 => ((Fin.elim0 : Fin 0 → Fin copies) i,
      (Fin.elim0 : Fin 0 → Fin inputTree.addresses.length) i)) = Fin.elim0 := funext fun i => i.elim0
  rw [and_iff_right allowed, Interpretation.pullback_holds (spec.interprets_of_evaluate inputTree.flatten result),
    emptyValues, ← view.holds_closed, Formula.holds_flatten]

theorem Interpretation.compilePreimage_exact [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (machine : BottomUp outputArity (Fin width))
    (bounds : ∀ label, outputArity label ≤ slots) (inputTree : Tree inputArity) (outputTree : Tree outputArity)
    {graph : Relations labels copies slots inputTree.addresses.length}
    (result : spec.evaluate inputTree.flatten = some graph)
    {assign : Fin outputTree.addresses.length → Vertex copies inputTree.addresses.length}
    (view : FiniteView graph.structure outputTree.flatten assign) :
    (spec.compilePreimage (inputArity := inputArity) machine).accepts inputTree = true ↔
      machine.accepts outputTree = true := by
  rw [compilePreimage, preimageSentence, spec.preimageFormula_exact _ inputTree outputTree result view,
    acceptanceSentence_exact machine slots bounds]

theorem Interpretation.preimageFormula_declined [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (output : Formula (Fin labels) 0 0)
    (inputTree : Tree inputArity) (result : spec.evaluate inputTree.flatten = none) :
    ((spec.preimageFormula output).compileClosed inputArity).accepts inputTree = false := by
  have evaluated := spec.evaluate_spec inputTree.flatten
  rw [result] at evaluated
  rw [Bool.eq_false_iff]
  intro accepted
  rw [Formula.compileClosed_exact, ← Formula.holds_flatten] at accepted
  exact evaluated accepted.1

theorem Interpretation.compilePreimage_declined [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (machine : BottomUp outputArity (Fin width))
    (inputTree : Tree inputArity) (result : spec.evaluate inputTree.flatten = none) :
    (spec.compilePreimage (inputArity := inputArity) machine).accepts inputTree = false := by
  exact spec.preimageFormula_declined _ inputTree result

def Interpretation.compileRestrictedPreimage [DecidableEq Symbol] (spec : Interpretation Symbol labels copies slots)
    (restriction : FiniteMachine inputArity) (output : BottomUp outputArity (Fin width)) : FiniteMachine inputArity :=
  restriction.meet (spec.compilePreimage output)

theorem Interpretation.compileRestrictedPreimage_exact [DecidableEq Symbol]
    (spec : Interpretation Symbol labels copies slots) (restriction : FiniteMachine inputArity)
    (machine : BottomUp outputArity (Fin width)) (bounds : ∀ label, outputArity label ≤ slots)
    (inputTree : Tree inputArity) (outputTree : Tree outputArity)
    {graph : Relations labels copies slots inputTree.addresses.length}
    (result : spec.evaluate inputTree.flatten = some graph)
    {assign : Fin outputTree.addresses.length → Vertex copies inputTree.addresses.length}
    (view : FiniteView graph.structure outputTree.flatten assign) :
    (spec.compileRestrictedPreimage restriction machine).accepts inputTree = true ↔
      restriction.accepts inputTree = true ∧ machine.accepts outputTree = true := by
  rw [compileRestrictedPreimage, FiniteMachine.accepts_meet, Bool.and_eq_true,
    spec.compilePreimage_exact machine bounds inputTree outputTree result view]

end RwLog.Optimized.MsoTree
