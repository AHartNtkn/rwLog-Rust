import RwLog.Optimized.TreeAutomata
import Mathlib.Data.List.OfFn

/-!
# Bottom-up preimages of separated macro-tree rules

Input trees carry the arity of every constructor. Each rule may use its
parameters, use output constructors, or call a state on an input child.
Call arguments depend only on the parameters. A subtree summary tabulates
the output automaton state for every machine state and parameter valuation.
-/

namespace RwLog.Optimized.MacroTree

private theorem get_tabulated {T : Type} {n : Nat} (f : Fin n → T) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'i.isLt = f i
  exact Vector.getElem_ofFn i.isLt

inductive Tree {Label : Type} (arity : Label → Nat) where
  | node (label : Label) (children : Fin (arity label) → Tree arity)

def Tree.fold {Label Result : Type} {arity : Label → Nat}
    (combine : (label : Label) → (Fin (arity label) → Result) → Result) :
    Tree arity → Result
  | .node label children =>
    let results : Vector Result (arity label) := Vector.ofFn (fun i => fold combine (children i))
    combine label results.get
termination_by structural tree => tree

@[simp] theorem Tree.fold_node {Label Result : Type} {arity : Label → Nat}
    (combine : (label : Label) → (Fin (arity label) → Result) → Result)
    (label : Label) (children : Fin (arity label) → Tree arity) :
    Tree.fold combine (.node label children) = combine label (fun i => Tree.fold combine (children i)) := by
  simp only [Tree.fold]
  congr 1
  funext i
  exact get_tabulated _ i

/-- Encode ranked constructors with the source's left-associated application. -/
def Tree.encode {Label : Type} {arity : Label → Nat} (symbols : Label → Sym) (tree : Tree arity) : GTerm :=
  tree.fold fun label children => Term.mk (symbols label) (List.ofFn children)

theorem Tree.encode_injective {Label : Type} {arity : Label → Nat} {symbols : Label → Sym}
    (injective : Function.Injective symbols) : Function.Injective (Tree.encode (arity := arity) symbols) := by
  intro first second equal
  induction first generalizing second with
  | node label children ih =>
    cases second with
    | node other otherChildren =>
      have spines := congrArg Term.spine equal
      simp only [Tree.encode, Tree.fold_node, Term.spine_mk, Option.some.injEq, Prod.mk.injEq] at spines
      obtain rfl : label = other := injective spines.1
      have hchildren := List.ofFn_injective spines.2
      exact congrArg (Tree.node label) (funext fun i => ih i (congrFun hchildren i))

structure BottomUp {Label : Type} (arity : Label → Nat) (State : Type) where
  transition : (label : Label) → (Fin (arity label) → State) → State
  accepting : State → Bool

def BottomUp.run {Label State : Type} {arity : Label → Nat}
    (a : BottomUp arity State) (tree : Tree arity) : State :=
  tree.fold a.transition

def BottomUp.accepts {Label State : Type} {arity : Label → Nat}
    (a : BottomUp arity State) (tree : Tree arity) : Bool :=
  a.accepting (a.run tree)

variable {Label : Type} {arity : Label → Nat} {states params width : Nat}

inductive Port (states params children : Nat) where
  | parameter (index : Fin params)
  | call (state : Fin states) (child : Fin children) (arguments : Fin params → Term (Fin params))

structure Machine (arity : Label → Nat) (states params : Nat) where
  start : Fin states
  rule : (label : Label) → Fin states → Term (Port states params (arity label))

def Machine.evaluate (machine : Machine arity states params) (tree : Tree arity) :
    Fin states → (Fin params → GTerm) → GTerm :=
  tree.fold fun label child state values => (machine.rule label state).bind fun
    | .parameter index => values index
    | .call next input args => child input next (fun i => (args i).bind values)

@[simp] theorem Machine.evaluate_node (machine : Machine arity states params) (label : Label)
    (children : Fin (arity label) → Tree arity) (state : Fin states) (values : Fin params → GTerm) :
    machine.evaluate (.node label children) state values = (machine.rule label state).bind (fun
      | .parameter index => values index
      | .call next input args => machine.evaluate (children input) next (fun i => (args i).bind values)) := by
  simp only [Machine.evaluate, Tree.fold_node]

def evaluateState {V State : Type} (a : TreeAutomata.Automaton State)
    (values : V → State) : Term V → State
  | .var index => values index
  | .sym symbol => a.symbol symbol
  | .app left right => a.apply (evaluateState a values left) (evaluateState a values right)

theorem run_bind {V State : Type} (a : TreeAutomata.Automaton State) (values : V → GTerm)
    (term : Term V) : a.run (term.bind values) = evaluateState a (fun i => a.run (values i)) term := by
  induction term with
  | var _ => rfl
  | sym _ => rfl
  | app _ _ hl hr => simp only [Term.bind, TreeAutomata.Automaton.run, evaluateState, hl, hr]

/-- The table branches once for each parameter choice and stores one scalar per valuation. -/
def Values (width : Nat) : Nat → Type
  | 0 => Fin width
  | n + 1 => Vector (Values width n) width

def Values.tabulate (n : Nat) (f : (Fin n → Fin width) → Fin width) : Values width n :=
  match n with
  | 0 => f Fin.elim0
  | n + 1 => Vector.ofFn fun i => tabulate n (fun args => f (Fin.cons i args))

def Values.lookup (n : Nat) (table : Values width n) (args : Fin n → Fin width) : Fin width :=
  match n with
  | 0 => table
  | n + 1 => lookup n (table.get (args 0)) (fun i => args i.succ)

@[simp] theorem Values.lookup_tabulate (n : Nat) (f : (Fin n → Fin width) → Fin width)
    (args : Fin n → Fin width) : lookup n (tabulate n f) args = f args := by
  induction n with
  | zero =>
    change f Fin.elim0 = f args
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    simp only [tabulate, lookup, get_tabulated, ih]
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

abbrev Summary (states width params : Nat) := Vector (Values width params) states

def Machine.transition (machine : Machine arity states params) (output : TreeAutomata.Automaton (Fin width))
    (label : Label) (children : Fin (arity label) → Summary states width params) :
    Summary states width params :=
  Vector.ofFn fun state => Values.tabulate params fun values =>
    evaluateState output (fun
      | .parameter index => values index
      | .call next input args =>
        Values.lookup params ((children input).get next) (fun i => evaluateState output values (args i)))
      (machine.rule label state)

def Machine.preimage (machine : Machine arity states params) (output : TreeAutomata.Automaton (Fin width))
    (initial : Fin params → GTerm) : BottomUp arity (Summary states width params) where
  transition := machine.transition output
  accepting summary := output.accepting
    (Values.lookup params (summary.get machine.start) (fun i => output.run (initial i)))

theorem Machine.run_preimage (machine : Machine arity states params) (output : TreeAutomata.Automaton (Fin width))
    (initial : Fin params → GTerm) (tree : Tree arity) (state : Fin states) (values : Fin params → GTerm) :
    Values.lookup params (((machine.preimage output initial).run tree).get state) (fun i => output.run (values i)) =
      output.run (machine.evaluate tree state values) := by
  induction tree generalizing state values with
  | node label children ih =>
    simp only [BottomUp.run, Tree.fold_node, Machine.preimage, Machine.transition, get_tabulated,
      Values.lookup_tabulate, Machine.evaluate_node, run_bind]
    congr 1
    funext port
    cases port with
    | parameter index => rfl
    | call next input args =>
      simp only [← run_bind]
      exact ih input next (fun i => (args i).bind values)

/-- Membership tests the regular output restriction without constructing output trees. -/
theorem Machine.preimage_accepts (machine : Machine arity states params)
    (output : TreeAutomata.Automaton (Fin width)) (initial : Fin params → GTerm) (input : Tree arity) :
    (machine.preimage output initial).accepts input =
      output.accepts (machine.evaluate input machine.start initial) := by
  unfold BottomUp.accepts Machine.preimage TreeAutomata.Automaton.accepts
  exact congrArg output.accepting (machine.run_preimage output initial input machine.start initial)

def BottomUp.intersection {State Other : Type} (a : BottomUp arity State) (b : BottomUp arity Other) :
    BottomUp arity (State × Other) where
  transition label children := (a.transition label (fun i => (children i).1), b.transition label (fun i => (children i).2))
  accepting state := a.accepting state.1 && b.accepting state.2

theorem BottomUp.intersection_run {State Other : Type} (a : BottomUp arity State) (b : BottomUp arity Other)
    (tree : Tree arity) : (a.intersection b).run tree = (a.run tree, b.run tree) := by
  induction tree with
  | node label children ih =>
    simp only [BottomUp.run, Tree.fold_node, BottomUp.intersection] at ih ⊢
    simp only [ih]

/-- Regular input restrictions compose with the direct output preimage by one bottom-up product. -/
theorem Machine.restricted_preimage_accepts {Input : Type} (machine : Machine arity states params)
    (domain : BottomUp arity Input) (output : TreeAutomata.Automaton (Fin width))
    (initial : Fin params → GTerm) (input : Tree arity) :
    (domain.intersection (machine.preimage output initial)).accepts input =
      (domain.accepts input && output.accepts (machine.evaluate input machine.start initial)) := by
  unfold BottomUp.accepts
  rw [BottomUp.intersection_run]
  exact congrArg (fun accepted => domain.accepting (domain.run input) && accepted)
    (machine.preimage_accepts output initial input)

end RwLog.Optimized.MacroTree
