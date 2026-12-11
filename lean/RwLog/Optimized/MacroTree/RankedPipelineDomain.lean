import RwLog.Optimized.MacroTree.RankedPipelineSource

/-! Domain checks for ranked interfaces and rule-based transducer pipelines. -/

namespace RwLog.Optimized.MacroTree

namespace BottomUp

variable {Label State Other : Type} {arity : Label → Nat}

private def disagreement (left : BottomUp arity State) (right : BottomUp arity Other) : BottomUp arity (State × Other) :=
  { left.intersection right with accepting := fun state => left.accepting state.1 != right.accepting state.2 }

private theorem disagreement_exact (left : BottomUp arity State) (right : BottomUp arity Other) (tree : Tree arity) :
    (left.disagreement right).accepts tree = (left.accepts tree != right.accepts tree) := by
  change (left.accepting ((left.intersection right).run tree).1 != right.accepting ((left.intersection right).run tree).2) = _
  rw [left.intersection_run]
  rfl

def sameDomain [Fintype Label] [DecidableEq State] [DecidableEq Other] [Finite State] [Finite Other]
    (left : BottomUp arity State) (right : BottomUp arity Other) : Bool := (left.disagreement right).isEmptyDiscovered

theorem sameDomain_exact [Fintype Label] [DecidableEq State] [DecidableEq Other] [Finite State] [Finite Other]
    (left : BottomUp arity State) (right : BottomUp arity Other) :
    left.sameDomain right = true ↔ ∀ tree, left.accepts tree = right.accepts tree := by
  rw [sameDomain, isEmptyDiscovered_exact]
  refine forall_congr' fun tree => ?_
  rw [left.disagreement_exact]
  cases left.accepts tree <;> cases right.accepts tree <;> decide

end BottomUp

namespace Separated

open Alphabet

variable {Input Look Domain : Type} {inputArity : Input → Nat}
variable {mid inner outer states params : Nat} {innerAlphabet : Alphabet inner} {outerAlphabet : Alphabet outer}

private def rankOnly (alphabet : Alphabet mid) : BottomUp alphabet.arity (Fin 1) where
  transition _ _ := 0
  accepting _ := true

namespace Basic

variable (machine : Basic inputArity Look innerAlphabet outerAlphabet states params)

private def invalidOutput (middle : Alphabet mid) (domain : BottomUp inputArity Domain) :=
  let valid := middle.codedTermAutomaton (finCodes 1) (rankOnly middle)
  domain.intersection (machine.lower.preimageInitial valid.complement machine.lowerInitial)

private theorem invalidOutput_exact (middle : Alphabet mid) (domain : BottomUp inputArity Domain) (tree : Tree inputArity) :
    (machine.invalidOutput middle domain).accepts tree =
      (domain.accepts tree && !(middle.codedTermAutomaton (finCodes 1) (rankOnly middle)).accepts (machine.evaluateInitial tree)) := by
  unfold invalidOutput
  rw [LookaheadMachine.restrictedInitial_exact, machine.evaluateInitial_lower, TreeAutomata.Automaton.complement_accepts]

/-- Decide whether every tree in the regular input domain produces a well-ranked value at this interface. -/
def checkRankedOutput [Fintype Input] [DecidableEq Domain] [Finite Domain] [DecidableEq Look] [Finite Look]
    (middle : Alphabet mid) (domain : BottomUp inputArity Domain) : Bool :=
  (machine.invalidOutput middle domain).isEmptyDiscovered

theorem checkRankedOutput_exact [Fintype Input] [DecidableEq Domain] [Finite Domain] [DecidableEq Look] [Finite Look]
    (middle : Alphabet mid) (distinct : Function.Injective middle.symbol) (domain : BottomUp inputArity Domain) :
    machine.checkRankedOutput middle domain = true ↔ ∀ tree, domain.accepts tree = true →
      ∃ output : Tree middle.arity, machine.evaluateInitial tree = output.encode middle.symbol := by
  rw [checkRankedOutput, BottomUp.isEmptyDiscovered_exact]
  refine forall_congr' fun tree => ?_
  rw [machine.invalidOutput_exact, Bool.and_eq_false_iff, Bool.not_eq_false']
  rw [codedTermAutomaton_accepts_exact _ _ distinct]
  have all (output : Tree middle.arity) : (rankOnly middle).accepts output = true := rfl
  simp only [all, and_true]
  cases domain.accepts tree <;> simp

end Basic

private def exampleAlphabet (label : Sym) : Alphabet 1 where
  symbol _ := label
  arity _ := 0

private def inputDomain (permit : Bool) : BottomUp (fun _ : Unit => 0) (Fin 1) where
  transition _ _ := 0
  accepting _ := permit

private def leafRule : Basic (fun _ : Unit => 0) (Fin 1) (exampleAlphabet "arg") (exampleAlphabet "out") 1 0 where
  lookahead := inputDomain true
  state := 0
  rule _ _ _ := Context.node 0 Fin.elim0
  initial := Context.hole ⟨0, Fin.elim0⟩

#guard leafRule.checkRankedOutput (exampleAlphabet "out") (inputDomain true)
#guard !leafRule.checkRankedOutput (exampleAlphabet "unrelated") (inputDomain true)
#guard leafRule.checkRankedOutput (exampleAlphabet "unrelated") (inputDomain false)
#guard (inputDomain true).sameDomain (inputDomain true)
#guard !(inputDomain true).sameDomain (inputDomain false)

end Separated
end RwLog.Optimized.MacroTree
