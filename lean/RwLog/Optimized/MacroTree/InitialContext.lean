import RwLog.Optimized.MacroTree.Lookahead
import RwLog.Optimized.MacroTree.Discover

/-! Regular preimages for an initial context with several calls and independent ground parameters. -/

namespace RwLog.Optimized.MacroTree

variable {Label Look : Type} {arity : Label → Nat} {states params width : Nat}

structure InitialCall (states params : Nat) where
  state : Fin states
  args : Fin params → GTerm

abbrev InitialContext (states params : Nat) := Term (InitialCall states params)

def Machine.evaluateInitial (machine : Machine arity states params) (initial : InitialContext states params)
    (input : Tree arity) : GTerm :=
  initial.bind fun call => machine.evaluate input call.state call.args

private def initialAccepting (output : TreeAutomata.Automaton (Fin width)) (initial : InitialContext states params)
    (summary : Summary states width params) : Bool :=
  output.accepting (evaluateState output (fun call =>
    Values.lookup params (summary.get call.state) (fun i => output.run (call.args i))) initial)

def Machine.preimageInitial (machine : Machine arity states params) (output : TreeAutomata.Automaton (Fin width))
    (initial : InitialContext states params) : BottomUp arity (Summary states width params) where
  transition := machine.transition output
  accepting := initialAccepting output initial

theorem Machine.preimageInitial_exact (machine : Machine arity states params) (output : TreeAutomata.Automaton (Fin width))
    (initial : InitialContext states params) (input : Tree arity) :
    (machine.preimageInitial output initial).accepts input = output.accepts (machine.evaluateInitial initial input) := by
  unfold BottomUp.accepts Machine.preimageInitial initialAccepting Machine.evaluateInitial TreeAutomata.Automaton.accepts
  rw [run_bind]
  apply congrArg output.accepting
  congr 1
  funext call
  exact machine.run_preimage output call.args input call.state call.args

def LookaheadMachine.evaluateInitial (machine : LookaheadMachine arity Look states params)
    (initial : InitialContext states params) (input : Tree arity) : GTerm :=
  machine.decorated.evaluateInitial initial (machine.lookahead.decorateLookahead input).2

def LookaheadMachine.preimageInitial (machine : LookaheadMachine arity Look states params)
    (output : TreeAutomata.Automaton (Fin width)) (initial : InitialContext states params) :
    BottomUp arity (Look × Summary states width params) where
  transition label children :=
    let ahead := fun i => (children i).1
    (machine.lookahead.transition label ahead, machine.decorated.transition output ⟨label, ahead⟩ (fun i => (children i).2))
  accepting pair := initialAccepting output initial pair.2

theorem LookaheadMachine.preimageInitial_exact (machine : LookaheadMachine arity Look states params)
    (output : TreeAutomata.Automaton (Fin width)) (initial : InitialContext states params) (input : Tree arity) :
    (machine.preimageInitial output initial).accepts input = output.accepts (machine.evaluateInitial initial input) := by
  let unused : Fin params → GTerm := fun _ => .sym ""
  have sameRun : (machine.preimageInitial output initial).run input = (machine.preimage output unused).run input := rfl
  rw [BottomUp.accepts, sameRun, machine.preimage_run]
  exact machine.decorated.preimageInitial_exact output initial (machine.lookahead.decorateLookahead input).2

theorem Machine.restrictedInitial_exact {Input : Type} (machine : Machine arity states params)
    (domain : BottomUp arity Input) (output : TreeAutomata.Automaton (Fin width)) (initial : InitialContext states params)
    (input : Tree arity) : (domain.intersection (machine.preimageInitial output initial)).accepts input =
      (domain.accepts input && output.accepts (machine.evaluateInitial initial input)) := by
  rw [BottomUp.accepts, BottomUp.intersection_run]
  exact congrArg (fun accepted => domain.accepts input && accepted) (machine.preimageInitial_exact output initial input)

theorem LookaheadMachine.restrictedInitial_exact {Input : Type} (machine : LookaheadMachine arity Look states params)
    (domain : BottomUp arity Input) (output : TreeAutomata.Automaton (Fin width)) (initial : InitialContext states params)
    (input : Tree arity) : (domain.intersection (machine.preimageInitial output initial)).accepts input =
      (domain.accepts input && output.accepts (machine.evaluateInitial initial input)) := by
  rw [BottomUp.accepts, BottomUp.intersection_run]
  exact congrArg (fun accepted => domain.accepts input && accepted) (machine.preimageInitial_exact output initial input)

end RwLog.Optimized.MacroTree
