import RwLog.Optimized.MacroTree.RankedPipeline

/-! Transport checked rule-based pipelines to rwLog sequence denotation. -/

namespace RwLog.Optimized.MacroTree.Separated

open Alphabet

variable {Input Look₁ Look₂ Domain₁ Domain₂ : Type} {inputArity : Input → Nat}
variable {inputs mid inner₁ outer₁ inner₂ outer₂ states₁ params₁ states₂ params₂ width : Nat}
variable {innerAlphabet₁ : Alphabet inner₁} {outerAlphabet₁ : Alphabet outer₁}
variable {innerAlphabet₂ : Alphabet inner₂} {outerAlphabet₂ : Alphabet outer₂}
variable {middle : Alphabet mid}
variable {inputAlphabet : Alphabet inputs}

/-- Evidence that a transducer denotes exactly the source relation on its declared domain. -/
def Basic.SourceExact (program : Program) (query : Rel) (symbols : Input → Sym)
    (machine : Basic inputArity Look₁ innerAlphabet₁ outerAlphabet₁ states₁ params₁)
    (domain : BottomUp inputArity Domain₁) : Prop :=
  ∀ pair, pair ∈ program.pairs query ↔ ∃ tree : Tree inputArity,
    pair.1 = tree.encode symbols ∧ domain.accepts tree = true ∧ pair.2 = machine.evaluateInitial tree

namespace Pipeline

variable (pipeline : Pipeline inputAlphabet.arity middle Domain₁ Domain₂ Look₁ Look₂ innerAlphabet₁ outerAlphabet₁
    innerAlphabet₂ outerAlphabet₂ states₁ params₁ states₂ params₂)

/-- Run the pipeline on the ground terms used by the source evaluator. -/
def evaluateGround (input : GTerm) : Option GTerm :=
  (inputAlphabet.decode input).bind pipeline.evaluate

theorem evaluateGround_source (program : Program) (first second : Rel)
    (inputDistinct : Function.Injective inputAlphabet.symbol) (middleDistinct : Function.Injective middle.symbol)
    (firstExact : pipeline.first.SourceExact program first inputAlphabet.symbol pipeline.firstDomain)
    (secondExact : pipeline.second.SourceExact program second middle.symbol pipeline.secondDomain)
    (input output : GTerm) : pipeline.evaluateGround input = some output ↔ (input, output) ∈ program.pairs (.seq first second) := by
  change pipeline.evaluateGround input = some output ↔
    ∃ between, (input, between) ∈ program.pairs first ∧ (between, output) ∈ program.pairs second
  constructor
  · intro evaluated
    obtain ⟨tree, decoded, computed⟩ := Option.bind_eq_some_iff.mp evaluated
    obtain ⟨allowed, intermediate, encoded, nextAllowed, result⟩ := (pipeline.evaluate_exact middleDistinct tree output).mp computed
    exact ⟨pipeline.first.evaluateInitial tree, (firstExact _).mpr ⟨tree, (inputAlphabet.decode_sound decoded).symm, allowed, rfl⟩,
      (secondExact _).mpr ⟨intermediate, encoded, nextAllowed, result.symm⟩⟩
  · rintro ⟨between, before, after⟩
    obtain ⟨tree, source, allowed, value⟩ := (firstExact _).mp before
    obtain ⟨intermediate, encoded, nextAllowed, result⟩ := (secondExact _).mp after
    unfold evaluateGround
    rw [show input = tree.encode inputAlphabet.symbol from source, inputAlphabet.decode_encode inputDistinct, Option.bind_some]
    exact (pipeline.evaluate_exact middleDistinct tree output).mpr ⟨allowed, intermediate, value.symm.trans encoded, nextAllowed, result.symm⟩

theorem preimage_source_exact [DecidableEq Look₂] [DecidableEq Domain₂] (lookCodes : StateCodes Look₂)
    (domainCodes : StateCodes Domain₂) (program : Program) (first second : Rel)
    (inputDistinct : Function.Injective inputAlphabet.symbol) (middleDistinct : Function.Injective middle.symbol)
    (firstExact : pipeline.first.SourceExact program first inputAlphabet.symbol pipeline.firstDomain)
    (secondExact : pipeline.second.SourceExact program second middle.symbol pipeline.secondDomain)
    (output : TreeAutomata.Automaton (Fin width)) (input : Tree inputAlphabet.arity) :
    (pipeline.preimage lookCodes domainCodes output).accepts input = true ↔
    ∃ result, (input.encode inputAlphabet.symbol, result) ∈ program.pairs (.seq first second) ∧ output.accepts result = true := by
  rw [pipeline.preimage_exact lookCodes domainCodes middleDistinct output input]
  have source := pipeline.evaluateGround_source program first second inputDistinct middleDistinct firstExact secondExact
  constructor
  · intro accepted
    cases evaluated : pipeline.evaluate input with
    | none => simp [evaluated] at accepted
    | some result =>
      refine ⟨result, (source _ _).mp ?_, ?_⟩
      · rw [evaluateGround, inputAlphabet.decode_encode inputDistinct, Option.bind_some, evaluated]
      · simpa only [evaluated, Option.any_some] using accepted
  · rintro ⟨result, paired, accepted⟩
    have evaluated := (source _ _).mpr paired
    rw [evaluateGround, inputAlphabet.decode_encode inputDistinct, Option.bind_some] at evaluated
    rw [evaluated, Option.any_some]
    exact accepted

end Pipeline
end RwLog.Optimized.MacroTree.Separated
