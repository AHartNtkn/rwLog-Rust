import RwLog.Optimized.MacroTree.InitialContext
import RwLog.Optimized.TreeAutomata.FiniteTerm

/-! Typed ranked syntax for separated basic macro-tree rules and initial contexts. -/

namespace RwLog.Optimized.MacroTree.Separated

structure Alphabet (count : Nat) where
  symbol : Fin count → Sym
  arity : Fin count → Nat

variable {innerCount outerCount states params : Nat}

def Alphabet.Compatible (inner : Alphabet innerCount) (outer : Alphabet outerCount) : Prop :=
  (∀ a b, inner.symbol a = inner.symbol b → a = b) ∧
  (∀ a b, outer.symbol a = outer.symbol b → a = b) ∧
  ∀ a b, inner.symbol a ≠ outer.symbol b

private instance (inner : Alphabet innerCount) (outer : Alphabet outerCount) : Decidable (inner.Compatible outer) := by
  unfold Alphabet.Compatible
  infer_instance

def contextArity {n : Nat} {Leaf : Type} (alphabet : Alphabet n) : Sum (Fin n) Leaf → Nat
  | .inl label => alphabet.arity label
  | .inr _ => 0

abbrev Context {n : Nat} (alphabet : Alphabet n) (Leaf : Type) :=
  Tree (contextArity (Leaf := Leaf) alphabet)

namespace Context

variable {n : Nat} {Leaf Variable Target : Type} {alphabet : Alphabet n}

def hole (leaf : Leaf) : Context alphabet Leaf := .node (.inr leaf) Fin.elim0

def node (label : Fin n) (children : Fin (alphabet.arity label) → Context alphabet Leaf) : Context alphabet Leaf :=
  Tree.node (.inl label) children

def lowerWith (context : Context alphabet Leaf) (leaf : Leaf → Term Variable) : Term Variable :=
  context.fold fun name children => match name with
    | .inl symbol => .mk (alphabet.symbol symbol) (List.ofFn children)
    | .inr value => leaf value

private theorem bind_foldApp (head : Term Variable) (args : List (Term Variable)) (values : Variable → Term Target) :
    (args.foldl Term.app head).bind values = (args.map fun arg => arg.bind values).foldl Term.app (head.bind values) := by
  induction args generalizing head with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    exact ih (.app head first)

private theorem bind_mk (symbol : Sym) (args : List (Term Variable)) (values : Variable → Term Target) :
    (Term.mk symbol args).bind values = Term.mk symbol (args.map fun arg => arg.bind values) :=
  bind_foldApp (.sym symbol) args values

theorem lowerWith_bind (context : Context alphabet Leaf) (leaf : Leaf → Term Variable) (values : Variable → Term Target) :
    (context.lowerWith leaf).bind values = context.lowerWith (fun port => (leaf port).bind values) := by
  induction context with
  | node label children ih =>
    cases label with
    | inl name =>
      simp only [lowerWith, Tree.fold_node, bind_mk, List.map_ofFn, Function.comp_def] at ih ⊢
      congr 2
      funext i
      exact ih i
    | inr port => simp only [lowerWith, Tree.fold_node]

end Context

inductive RulePort (inner : Alphabet innerCount) (states params children : Nat) where
  | parameter (index : Fin params)
  | call (state : Fin states) (child : Fin children) (arguments : Fin params → Context inner (Fin params))

structure EntryPort (inner : Alphabet innerCount) (states params : Nat) where
  state : Fin states
  args : Fin params → Tree inner.arity

variable {Input Look : Type} {inputArity : Input → Nat} {inner : Alphabet innerCount} {outer : Alphabet outerCount}

structure Basic (inputArity : Input → Nat) (Look : Type) (inner : Alphabet innerCount) (outer : Alphabet outerCount)
    (states params : Nat) where
  lookahead : BottomUp inputArity Look
  state : Fin states
  rule : (label : Input) → (Fin (inputArity label) → Look) → Fin states →
    Context outer (RulePort inner states params (inputArity label))
  initial : Context outer (EntryPort inner states params)

namespace Basic

variable (machine : Basic inputArity Look inner outer states params)

private def lowerPort {children : Nat} : RulePort inner states params children → Term (Port states params children)
  | .parameter index => .var (.parameter index)
  | .call state child arguments => .var (.call state child (fun index => (arguments index).lowerWith .var))

def lower : LookaheadMachine inputArity Look states params where
  lookahead := machine.lookahead
  start := machine.state
  rule label look state := (machine.rule label look state).lowerWith lowerPort

def lowerInitial : InitialContext states params :=
  machine.initial.lowerWith (fun call => .var ⟨call.state, fun i => (call.args i).encode inner.symbol⟩)

def evaluate (machine : Basic inputArity Look inner outer states params) : Tree inputArity → Fin states → (Fin params → GTerm) → GTerm
  | .node label children, state, values =>
    (machine.rule label (fun i => machine.lookahead.run (children i)) state).lowerWith fun
      | .parameter index => values index
      | .call next child arguments => evaluate machine (children child) next (fun i => (arguments i).lowerWith values)

def evaluateInitial (input : Tree inputArity) : GTerm :=
  machine.initial.lowerWith fun call => machine.evaluate input call.state (fun i => (call.args i).encode inner.symbol)

theorem evaluate_lower (input : Tree inputArity) (state : Fin states) (values : Fin params → GTerm) :
    machine.lower.evaluate input state values = machine.evaluate input state values := by
  induction input generalizing state values with
  | node label children ih =>
    rw [LookaheadMachine.evaluate_node, Basic.evaluate]
    change ((machine.rule label (fun i => machine.lookahead.run (children i)) state).lowerWith lowerPort).bind _ = _
    rw [Context.lowerWith_bind]
    congr 1
    funext port
    cases port with
    | parameter index => rfl
    | call next child args =>
      change machine.lower.evaluate (children child) next (fun i => ((args i).lowerWith .var).bind values) = _
      simp only [Context.lowerWith_bind, Term.bind]
      exact ih child next _

theorem evaluateInitial_lower (input : Tree inputArity) :
    machine.lower.evaluateInitial machine.lowerInitial input = machine.evaluateInitial input := by
  unfold LookaheadMachine.evaluateInitial Machine.evaluateInitial Basic.lowerInitial Basic.evaluateInitial
  rw [Context.lowerWith_bind]
  congr 1
  funext call
  change machine.lower.evaluate input call.state (fun i => (call.args i).encode inner.symbol) = _
  exact machine.evaluate_lower input call.state _

def tryPreimage {Domain : Type} {width : Nat} (domain : BottomUp inputArity Domain)
    (output : TreeAutomata.Automaton (Fin width)) : Option (BottomUp inputArity (Domain × (Look × Summary states width params))) :=
  if inner.Compatible outer then some (domain.intersection (machine.lower.preimageInitial output machine.lowerInitial)) else none

theorem tryPreimage_exact {Domain : Type} {width : Nat} (domain : BottomUp inputArity Domain)
    (output : TreeAutomata.Automaton (Fin width)) :
    match machine.tryPreimage domain output with
    | none => ¬ inner.Compatible outer
    | some recognized => inner.Compatible outer ∧ ∀ input,
        recognized.accepts input = (domain.accepts input && output.accepts (machine.evaluateInitial input)) := by
  by_cases compatible : inner.Compatible outer
  · rw [tryPreimage, ite_eq_left compatible]
    exact ⟨compatible, fun input => by
      rw [LookaheadMachine.restrictedInitial_exact, machine.evaluateInitial_lower]⟩
  · rw [tryPreimage, ite_eq_right compatible]
    exact compatible

end Basic

private def innerExample : Alphabet 2 where
  symbol label := if label = 0 then "a" else "b"
  arity _ := 0

private def outerExample : Alphabet 1 where
  symbol _ := "pair"
  arity _ := 2

private def allLeaves : BottomUp (fun _ : Unit => 0) Unit where
  transition _ _ := ()
  accepting _ := true

private def twoCalls : Basic (fun _ : Unit => 0) Unit innerExample outerExample 1 1 where
  lookahead := allLeaves
  state := 0
  rule _ _ _ := Context.hole (.parameter 0)
  initial := Context.node 0 (fun slot => Context.hole ⟨0, fun _ => .node slot Fin.elim0⟩)

private def oneLeaf : Tree (fun _ : Unit => 0) := .node () Fin.elim0
private def orderedResult : GTerm := Term.mk "pair" [.sym "a", .sym "b"]

#guard twoCalls.evaluateInitial oneLeaf == orderedResult
#guard match twoCalls.tryPreimage allLeaves (TreeAutomata.FiniteTerm.machine [orderedResult]) with
  | some automaton => automaton.accepts oneLeaf
  | none => false
#guard !(decide (innerExample.Compatible { outerExample with symbol := fun _ => "a" }))

end RwLog.Optimized.MacroTree.Separated
