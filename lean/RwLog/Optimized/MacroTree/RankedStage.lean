import RwLog.Optimized.MacroTree.RankedPipelineDomain

/-! Composable ranked rule stages with executable reverse preimages. -/

namespace RwLog.Optimized.MacroTree.Separated

open Alphabet

variable {Input : Type} {arity : Input → Nat} {State : Type}

namespace Alphabet.StateCodes

variable (codes : StateCodes State) [DecidableEq State]

def bottomUp (machine : BottomUp arity State) : BottomUp arity (Fin codes.entries.length) where
  transition label arguments := codes.index (machine.transition label (fun i => codes.value (arguments i)))
  accepting state := machine.accepting (codes.value state)

theorem bottomUp_run (machine : BottomUp arity State) (tree : Tree arity) :
    (codes.bottomUp machine).run tree = codes.index (machine.run tree) := by
  induction tree with
  | node label children ih =>
    simp only [BottomUp.run, Tree.fold_node, bottomUp] at ih ⊢
    simp only [ih, value_index]

theorem bottomUp_accepts (machine : BottomUp arity State) (tree : Tree arity) :
    (codes.bottomUp machine).accepts tree = machine.accepts tree := by
  change machine.accepting (codes.value ((codes.bottomUp machine).run tree)) = _
  rw [codes.bottomUp_run, value_index]
  rfl

end Alphabet.StateCodes

structure NumberedMachine {Input : Type} (arity : Input → Nat) where
  width : Nat
  machine : BottomUp arity (Fin width)

structure RankedStage {Input Output : Type} (inputArity : Input → Nat) (outputArity : Output → Nat) where
  evaluate : Tree inputArity → Option (Tree outputArity)
  restrict : {width : Nat} → BottomUp outputArity (Fin width) → NumberedMachine inputArity
  restrict_exact : ∀ {width : Nat} (output : BottomUp outputArity (Fin width)) (input : Tree inputArity),
    (restrict output).machine.accepts input = (evaluate input).any output.accepts

namespace RankedStage

variable {Middle Output Later : Type} {middleArity : Middle → Nat} {outputArity : Output → Nat} {laterArity : Later → Nat}

def identity (arity : Input → Nat) : RankedStage arity arity where
  evaluate := some
  restrict output := ⟨_, output⟩
  restrict_exact _ _ := rfl

/-- Each stage pulls back the finite automaton already compiled by the following stages. -/
def compose (first : RankedStage arity middleArity) (second : RankedStage middleArity outputArity) : RankedStage arity outputArity where
  evaluate input := (first.evaluate input).bind second.evaluate
  restrict output := first.restrict (second.restrict output).machine
  restrict_exact output input := by
    rw [first.restrict_exact]
    cases first.evaluate input with
    | none => rfl
    | some intermediate => exact second.restrict_exact output intermediate

theorem compose_associative (first : RankedStage arity middleArity) (second : RankedStage middleArity outputArity)
    (third : RankedStage outputArity laterArity) (input : Tree arity) :
    ((first.compose second).compose third).evaluate input = (first.compose (second.compose third)).evaluate input := by
  change ((first.evaluate input).bind second.evaluate).bind third.evaluate = _
  rw [Option.bind_assoc]
  rfl

end RankedStage

variable {Look Domain : Type} [DecidableEq Look] [DecidableEq Domain]
variable {inner outer states params rank : Nat} {innerAlphabet : Alphabet inner} {outerAlphabet : Alphabet outer}

namespace Basic

variable (rules : Basic arity Look innerAlphabet outerAlphabet states params)
variable (domain : BottomUp arity Domain) (alphabet : Alphabet rank)

private def rankedEvaluate (input : Tree arity) : Option (Tree alphabet.arity) :=
  if domain.accepts input then alphabet.decode (rules.evaluateInitial input) else none

private theorem decode_accepts_exact (distinct : Function.Injective alphabet.symbol) {width : Nat}
    (output : BottomUp alphabet.arity (Fin width)) (term : GTerm) :
    (alphabet.codedTermAutomaton (finCodes width) output).accepts term = (alphabet.decode term).any output.accepts := by
  apply Bool.eq_iff_iff.mpr
  rw [codedTermAutomaton_accepts_exact _ _ distinct]
  constructor
  · rintro ⟨tree, rfl, accepted⟩
    rw [alphabet.decode_encode distinct]
    exact accepted
  · intro accepted
    cases found : alphabet.decode term with
    | none => simp [found] at accepted
    | some tree =>
      rw [found, Option.any_some] at accepted
      exact ⟨tree, (alphabet.decode_sound found).symm, accepted⟩

/-- Package one rule set as a ranked stage, with malformed outputs outside the stage domain. -/
def rankedStage (lookCodes : StateCodes Look) (domainCodes : StateCodes Domain)
    (distinct : Function.Injective alphabet.symbol) : RankedStage arity alphabet.arity where
  evaluate := rules.rankedEvaluate domain alphabet
  restrict {width} output :=
    let target := alphabet.codedTermAutomaton (finCodes width) output
    let codes := domainCodes.product (lookCodes.product (summaryCodes states (alphabet.rankedWidth (finCodes width)) params))
    ⟨codes.entries.length, codes.bottomUp (domain.intersection (rules.lower.preimageInitial target rules.lowerInitial))⟩
  restrict_exact output input := by
    rw [StateCodes.bottomUp_accepts, LookaheadMachine.restrictedInitial_exact, rules.evaluateInitial_lower, decode_accepts_exact alphabet distinct]
    unfold rankedEvaluate
    cases domain.accepts input <;> rfl

end Basic

private def singleSymbol (symbol : Sym) : Alphabet 1 where
  symbol _ := symbol
  arity _ := 0

private def oneState (allow : Bool) : BottomUp (fun _ : Fin 1 => 0) (Fin 1) where
  transition _ _ := 0
  accepting _ := allow

private def emits (symbol : Sym) : Basic (fun _ : Fin 1 => 0) (Fin 1) (singleSymbol "arg") (singleSymbol symbol) 1 0 where
  lookahead := oneState true
  state := 0
  rule _ _ _ := Context.node 0 Fin.elim0
  initial := Context.hole ⟨0, Fin.elim0⟩

private def namedStage (symbol : Sym) (permit : Bool) : RankedStage (fun _ : Fin 1 => 0) (singleSymbol symbol).arity :=
  (emits symbol).rankedStage (oneState permit) (singleSymbol symbol) (finCodes 1) (finCodes 1) (by intro first second _; exact Subsingleton.elim first second)

private def stageInput : Tree (fun _ : Fin 1 => 0) := .node 0 Fin.elim0
private def threeStages := ((namedStage "one" true).compose (namedStage "two" true)).compose (namedStage "three" true)
private def excludedMiddle := ((namedStage "one" true).compose (namedStage "two" false)).compose (namedStage "three" true)

#guard (threeStages.evaluate stageInput).any (fun tree => tree.encode (singleSymbol "three").symbol == .sym "three")
#guard ((threeStages.restrict (oneState true)).machine.accepts stageInput)
#guard !(threeStages.restrict (oneState false)).machine.accepts stageInput
#guard !(excludedMiddle.restrict (oneState true)).machine.accepts stageInput

end RwLog.Optimized.MacroTree.Separated
