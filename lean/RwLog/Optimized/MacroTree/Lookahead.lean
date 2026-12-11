import RwLog.Optimized.MacroTreeEmpty

/-! Finite regular look-ahead for separated macro-tree rules. -/

namespace RwLog.Optimized.MacroTree

variable {Label Look : Type} {arity : Label → Nat} {states params width : Nat}

structure LookaheadLabel (arity : Label → Nat) (Look : Type) where
  name : Label
  ahead : Fin (arity name) → Look

abbrev lookaheadArity (arity : Label → Nat) (Look : Type) : LookaheadLabel arity Look → Nat :=
  fun label => arity label.name

structure LookaheadMachine (arity : Label → Nat) (Look : Type) (states params : Nat) where
  lookahead : BottomUp arity Look
  start : Fin states
  rule : (label : Label) → (Fin (arity label) → Look) → Fin states → Term (Port states params (arity label))

/-- Read one look-ahead state per child and preserve the ranked input structure. -/
def BottomUp.decorateLookahead (lookahead : BottomUp arity Look) (tree : Tree arity) :
    Look × Tree (lookaheadArity arity Look) :=
  tree.fold fun label children =>
    let ahead := fun i => (children i).1
    (lookahead.transition label ahead, .node ⟨label, ahead⟩ (fun i => (children i).2))

@[simp] theorem BottomUp.decorateLookahead_node (lookahead : BottomUp arity Look) (label : Label)
    (children : Fin (arity label) → Tree arity) :
    lookahead.decorateLookahead (.node label children) =
      (lookahead.transition label (fun i => (lookahead.decorateLookahead (children i)).1),
        .node ⟨label, fun i => (lookahead.decorateLookahead (children i)).1⟩
          (fun i => (lookahead.decorateLookahead (children i)).2)) :=
  Tree.fold_node _ _ _

@[simp] theorem BottomUp.decorateLookahead_state (lookahead : BottomUp arity Look) (tree : Tree arity) :
    (lookahead.decorateLookahead tree).1 = lookahead.run tree := by
  induction tree with
  | node label children ih =>
    simp only [decorateLookahead, BottomUp.run, Tree.fold_node] at ih ⊢
    simp only [ih]

def LookaheadMachine.decorated (machine : LookaheadMachine arity Look states params) :
    Machine (lookaheadArity arity Look) states params where
  start := machine.start
  rule label := machine.rule label.name label.ahead

def LookaheadMachine.evaluate (machine : LookaheadMachine arity Look states params) (tree : Tree arity)
    (state : Fin states) (parameters : Fin params → GTerm) : GTerm :=
  machine.decorated.evaluate (machine.lookahead.decorateLookahead tree).2 state parameters

theorem LookaheadMachine.evaluate_node (machine : LookaheadMachine arity Look states params) (label : Label)
    (children : Fin (arity label) → Tree arity) (state : Fin states) (values : Fin params → GTerm) :
    machine.evaluate (.node label children) state values =
      (machine.rule label (fun i => machine.lookahead.run (children i)) state).bind (fun
        | .parameter index => values index
        | .call next child args => machine.evaluate (children child) next (fun i => (args i).bind values)) := by
  unfold LookaheadMachine.evaluate
  rw [BottomUp.decorateLookahead_node]
  change machine.decorated.evaluate (.node ⟨label, _⟩ _) state values = _
  rw [Machine.evaluate_node]
  simp only [decorated, BottomUp.decorateLookahead_state]
  congr 1
  funext port
  cases port <;> rfl

/-- One input automaton carries the look-ahead state and the output-parameter summary together. -/
def LookaheadMachine.preimage (machine : LookaheadMachine arity Look states params)
    (output : TreeAutomata.Automaton (Fin width)) (initial : Fin params → GTerm) :
    BottomUp arity (Look × Summary states width params) :=
  let onDecorated := machine.decorated.preimage output initial
  { transition := fun label children =>
      let ahead := fun i => (children i).1
      (machine.lookahead.transition label ahead, onDecorated.transition ⟨label, ahead⟩ (fun i => (children i).2))
    accepting := fun state => onDecorated.accepting state.2 }

theorem LookaheadMachine.preimage_run (machine : LookaheadMachine arity Look states params)
    (output : TreeAutomata.Automaton (Fin width)) (initial : Fin params → GTerm) (input : Tree arity) :
    (machine.preimage output initial).run input =
      ((machine.lookahead.decorateLookahead input).1,
        (machine.decorated.preimage output initial).run (machine.lookahead.decorateLookahead input).2) := by
  induction input with
  | node label children ih =>
    let automaton := machine.preimage output initial
    let decoratedAutomaton := machine.decorated.preimage output initial
    let step := machine.lookahead.decorateLookahead
    have runNode : ∀ {InputLabel NodeState : Type} {inputArity : InputLabel → Nat}
        (a : BottomUp inputArity NodeState) (name : InputLabel) (branches : Fin (inputArity name) → Tree inputArity),
        a.run (.node name branches) = a.transition name (fun i => a.run (branches i)) :=
      fun a name branches => Tree.fold_node a.transition name branches
    change automaton.run (.node label children) =
      ((step (.node label children)).1, decoratedAutomaton.run (step (.node label children)).2)
    dsimp only [step]
    rw [runNode, BottomUp.decorateLookahead_node, Prod.snd, runNode]
    have allChildren : (fun i => automaton.run (children i)) =
        fun i => ((step (children i)).1, decoratedAutomaton.run (step (children i)).2) := funext ih
    rw [allChildren]
    rfl

theorem LookaheadMachine.preimage_accepts (machine : LookaheadMachine arity Look states params)
    (output : TreeAutomata.Automaton (Fin width)) (initial : Fin params → GTerm) (input : Tree arity) :
    (machine.preimage output initial).accepts input = output.accepts (machine.evaluate input machine.start initial) := by
  rw [BottomUp.accepts, machine.preimage_run]
  exact machine.decorated.preimage_accepts output initial (machine.lookahead.decorateLookahead input).2

theorem LookaheadMachine.restricted_preimage_accepts {Domain : Type} (machine : LookaheadMachine arity Look states params)
    (domain : BottomUp arity Domain) (output : TreeAutomata.Automaton (Fin width)) (initial : Fin params → GTerm)
    (input : Tree arity) : (domain.intersection (machine.preimage output initial)).accepts input =
      (domain.accepts input && output.accepts (machine.evaluate input machine.start initial)) := by
  rw [BottomUp.accepts, BottomUp.intersection_run]
  exact congrArg (fun found => domain.accepts input && found) (machine.preimage_accepts output initial input)

theorem LookaheadMachine.restricted_preimage_empty {Domain : Type} [Fintype Label] [Fintype Domain] [Fintype Look]
    [DecidableEq Domain] [DecidableEq Look] (machine : LookaheadMachine arity Look states params)
    (domain : BottomUp arity Domain) (output : TreeAutomata.Automaton (Fin width)) (initial : Fin params → GTerm) :
    (domain.intersection (machine.preimage output initial)).isEmpty = true ↔
      ∀ input, domain.accepts input = true → output.accepts (machine.evaluate input machine.start initial) = false := by
  rw [BottomUp.isEmpty_iff]
  simp only [machine.restricted_preimage_accepts, Bool.and_eq_false_iff]
  refine forall_congr' fun input => ?_
  cases domain.accepts input <;> simp

private def unaryRank : Bool → Nat
  | false => 0
  | true => 1

private def unaryInput : Nat → Tree unaryRank
  | 0 => .node false Fin.elim0
  | n + 1 => .node true (fun _ => unaryInput n)

private def subtreeParity : BottomUp unaryRank Bool where
  transition
    | false, _ => false
    | true, children => !children ⟨0, by decide⟩
  accepting := id

private def childParity : LookaheadMachine unaryRank Bool 1 0 where
  lookahead := subtreeParity
  start := 0
  rule
    | false, _, _ => .sym "no"
    | true, children, _ => if children ⟨0, by decide⟩ then .sym "yes" else .sym "no"

private def oneOutput : TreeAutomata.Automaton (Fin 2) where
  tracked := {"yes"}
  atom label := if label.isSome then 1 else 0
  apply _ _ := 0
  accepting state := state == 1

#guard !(childParity.preimage oneOutput Fin.elim0).accepts (unaryInput 1)
#guard (childParity.preimage oneOutput Fin.elim0).accepts (unaryInput 2)
#guard (subtreeParity.intersection (childParity.preimage oneOutput Fin.elim0)).isEmpty

end RwLog.Optimized.MacroTree
