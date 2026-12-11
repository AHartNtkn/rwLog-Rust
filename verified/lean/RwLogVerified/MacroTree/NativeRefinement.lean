import RwLogVerified.MacroTree.Entry
import RwLogVerified.MacroTree.SourceRows

/-! Native output decisions refine the exact tree preimage and a certified source graph. -/

open Aeneas Aeneas.Std Result rwlog_core alloc.vec RwLog
open RwLog.Optimized.MacroTree (Tree Machine BottomUp SourceAt)

namespace RwLogVerified.MacroTree

section

variable {Label : Type} {arity : Label → Nat} {nm : Option Nat → Sym}
variable {program : macro_tree.Program} {input : Slice macro_tree.Input}
variable {machine : tree_automata.Machine} {checked : TreeAutomataNative.Valid machine}
variable {initial : Slice Usize} {limits : macro_tree.Limits}
variable {transducer : Machine arity program.states.val program.parameters.val} {constructorCode : Label → Nat}
variable {tree : Tree arity} {parameters : Fin program.parameters.val → GTerm}

abbrev ModelAt (nm : Option Nat → Sym) (machine : tree_automata.Machine)
    (checked : TreeAutomataNative.Valid machine) := TreeAutomataNative.model nm machine checked

def InitialEncode (nm : Option Nat → Sym) (machine : tree_automata.Machine) (checked : TreeAutomataNative.Valid machine)
    (initial : Slice Usize) (parameters : Fin program.parameters.val → GTerm) : Prop :=
  initial.val.map UScalar.val = List.ofFn (fun i => ((ModelAt nm machine checked).run (parameters i)).val)

theorem decision_output (rules : RulesEncode nm program transducer constructorCode)
    (encoded : InputTreeAt input constructorCode (input.val.length - 1) tree)
    (parametersAt : InitialEncode nm machine checked initial parameters)
    {decision : macro_tree.Decision} (exactDecision : DecisionAt nm program input machine checked initial limits decision) :
    decision.output_state.val = ((ModelAt nm machine checked).run (transducer.evaluate tree transducer.start parameters)).val := by
  obtain ⟨_, _, _, _, _, layout, ordinal, rows, final, hLayout, hOrdinal, _, count, computed, hFinal, hOutput⟩ := exactDecision
  have finalRow : rows.val[input.val.length - 1]? = some final := by
    rw [← count, ← List.getLast?_eq_getElem?]
    exact hFinal
  let values := fun i => (ModelAt nm machine checked).run (parameters i)
  have ordinalEq : ordinal = valuationIndex values := by rw [hOrdinal, parametersAt]; rfl
  rw [rules.start, ordinalEq] at hOutput
  have computedOutput := computed_value hLayout rules computed encoded finalRow hOutput
  rw [computedOutput]
  exact congrArg Fin.val (transducer.run_preimage (ModelAt nm machine checked) parameters tree transducer.start parameters)

/-- A complete result is exact even when the output tree is never materialized. -/
theorem decision_acceptance (rules : RulesEncode nm program transducer constructorCode)
    (encoded : InputTreeAt input constructorCode (input.val.length - 1) tree)
    (parametersAt : InitialEncode nm machine checked initial parameters)
    {decision : macro_tree.Decision} (exactDecision : DecisionAt nm program input machine checked initial limits decision) :
    decision.accepted = (ModelAt nm machine checked).accepts (transducer.evaluate tree transducer.start parameters) := by
  have valueAt := decision_output rules encoded parametersAt exactDecision
  have acceptedAt := exactDecision.2.2.2.2.1
  let actual := (ModelAt nm machine checked).run (transducer.evaluate tree transducer.start parameters)
  change decision.output_state.val = actual.val at valueAt
  rw [valueAt, List.getElem?_eq_getElem actual.isLt] at acceptedAt
  change decision.accepted = machine.accepting.val[actual.val]
  exact Option.some.inj acceptedAt.symm

/-- The extracted entry implements preimage membership on faithfully encoded inputs. -/
theorem decide_preimage_spec (hnm : Function.Injective nm) (rules : RulesEncode nm program transducer constructorCode)
    (encoded : InputTreeAt input constructorCode (input.val.length - 1) tree)
    (parametersAt : InitialEncode nm machine checked initial parameters) :
    macro_tree.decide program input machine initial limits ⦃ result =>
      match result with
      | .Complete decision => decision.work.val ≤ limits.fuel.val ∧
        decision.accepted = (transducer.preimage (ModelAt nm machine checked) parameters).accepts tree
      | .InvalidInput | .InvalidRules | .CapacityLimit => True ⦄ := by
  refine WP.spec_mono (decide_spec hnm program input machine checked initial limits) ?_
  intro result correctness
  cases result with
  | Complete decision =>
    exact ⟨correctness.2.2.2.1, (decision_acceptance rules encoded parametersAt correctness).trans
      (transducer.preimage_accepts (ModelAt nm machine checked) parameters tree).symm⟩
  | InvalidInput | InvalidRules | CapacityLimit => trivial

/-- The checked source graph and regular input domain turn the native test into exact source membership. -/
theorem decide_source_spec {source : Program} {query : Rel} {symbols : Label → Sym} {domainWidth : Nat}
    {domain : BottomUp arity (Fin domainWidth)} (faithful : Function.Injective symbols)
    (sourceAt : SourceAt source query symbols transducer domain parameters)
    (hnm : Function.Injective nm) (rules : RulesEncode nm program transducer constructorCode)
    (encoded : InputTreeAt input constructorCode (input.val.length - 1) tree)
    (parametersAt : InitialEncode nm machine checked initial parameters) :
    macro_tree.decide program input machine initial limits ⦃ result =>
      match result with
      | .Complete decision => decision.work.val ≤ limits.fuel.val ∧ ((domain.accepts tree && decision.accepted) = true ↔
        ∃ output, (tree.encode symbols, output) ∈ source.pairs query ∧ (ModelAt nm machine checked).accepts output = true)
      | .InvalidInput | .InvalidRules | .CapacityLimit => True ⦄ := by
  refine WP.spec_mono (decide_spec hnm program input machine checked initial limits) ?_
  intro result correctness
  cases result with
  | Complete decision =>
    refine ⟨correctness.2.2.2.1, ?_⟩
    rw [decision_acceptance rules encoded parametersAt correctness, Bool.and_eq_true]
    constructor
    · rintro ⟨allowed, accepted⟩
      exact ⟨transducer.evaluate tree transducer.start parameters, (sourceAt _).mpr ⟨tree, rfl, allowed, rfl⟩, accepted⟩
    · rintro ⟨output, member, accepted⟩
      obtain ⟨other, encodedEq, allowed, rfl⟩ := (sourceAt _).mp member
      obtain rfl : tree = other := Tree.encode_injective faithful encodedEq
      exact ⟨allowed, accepted⟩
  | InvalidInput | InvalidRules | CapacityLimit => trivial

end

end RwLogVerified.MacroTree
