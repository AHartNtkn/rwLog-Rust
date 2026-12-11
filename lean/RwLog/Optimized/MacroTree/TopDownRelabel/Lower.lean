import RwLog.Optimized.MacroTree.TopDownRelabel
import RwLog.Optimized.MacroTree.SeparatedRules

namespace RwLog.Optimized.MacroTree.TopDownRelabel

variable {Input : Type} {inputArity : Input → Nat} {outputs states : Nat}
variable (alphabet : Separated.Alphabet outputs)
variable (machine : TopDownRelabel inputArity alphabet.arity (Fin states))

private theorem lowerContextNode {Leaf Variable : Type} (symbol : Fin outputs)
    (children : Fin (alphabet.arity symbol) → Separated.Context alphabet Leaf)
    (value : Leaf → Term Variable) :
    (Separated.Context.node symbol children).lowerWith value =
      Term.mk (alphabet.symbol symbol) (List.ofFn fun i => (children i).lowerWith value) := by
  unfold Separated.Context.node Separated.Context.lowerWith
  exact Tree.fold_node (arity := Separated.contextArity alphabet) _ (.inl symbol) children

private theorem lowerContextHole {Leaf Variable : Type} (leaf : Leaf)
    (value : Leaf → Term Variable) :
    (Separated.Context.hole (alphabet := alphabet) leaf).lowerWith value = value leaf := by
  unfold Separated.Context.hole Separated.Context.lowerWith
  exact Tree.fold_node (arity := Separated.contextArity alphabet) _ (.inr leaf) Fin.elim0

/-- A shape-preserving rule makes one call in each corresponding output child
and needs no parameters. -/
def lower : Machine inputArity states 0 where
  start := machine.start
  rule symbol state :=
    let rule : Separated.Context alphabet (Port states 0 (inputArity symbol)) :=
      Separated.Context.node (machine.label state symbol) (fun slot =>
        let child := slot.cast (machine.rank state symbol)
        Separated.Context.hole (.call (machine.next state symbol child) child Fin.elim0))
    rule.lowerWith Term.var

theorem lower_evaluate (tree : Tree inputArity) (state : Fin states) :
    (machine.lower alphabet).evaluate tree state Fin.elim0 =
      (machine.run tree state).encode alphabet.symbol := by
  induction tree generalizing state with
  | node symbol children ih =>
    rw [Machine.evaluate_node, run_node]
    change ((Separated.Context.node (alphabet := alphabet) (machine.label state symbol) _).lowerWith Term.var).bind _ = _
    rw [Separated.Context.lowerWith_bind]
    rw [lowerContextNode]
    simp only [lowerContextHole, Term.bind, Tree.encode, Tree.fold_node]
    have noValues : (fun i : Fin 0 => (Fin.elim0 i : Term (Fin 0)).bind (Fin.elim0 : Fin 0 → GTerm)) =
        Fin.elim0 := funext fun i => i.elim0
    rw [noValues]
    congr 2
    funext slot
    exact ih _ _

theorem lower_preimage_exact {Domain : Type} {width : Nat} (domain : BottomUp inputArity Domain)
    (output : TreeAutomata.Automaton (Fin width)) (tree : Tree inputArity) :
    (domain.intersection ((machine.lower alphabet).preimage output Fin.elim0)).accepts tree =
      (domain.accepts tree && output.accepts ((machine.run tree machine.start).encode alphabet.symbol)) := by
  rw [Machine.restricted_preimage_accepts, lower_evaluate]
  rfl

def evaluateLowerOn {Domain : Type} (domain : BottomUp inputArity Domain)
    (tree : Tree inputArity) : Option GTerm :=
  if domain.accepts tree then some ((machine.lower alphabet).evaluate tree machine.start Fin.elim0) else none

theorem evaluateLowerOn_exact {Domain : Type} (domain : BottomUp inputArity Domain)
    (tree : Tree inputArity) :
    machine.evaluateLowerOn alphabet domain tree =
      (machine.evaluateOn domain tree).map (Tree.encode alphabet.symbol) := by
  unfold evaluateLowerOn evaluateOn
  rw [lower_evaluate]
  cases domain.accepts tree <;> rfl

theorem equivalent_lower_exact {otherStates : Nat} [Fintype Input]
    (other : TopDownRelabel inputArity alphabet.arity (Fin otherStates))
    {Domain OtherDomain : Type} [Finite Domain] [DecidableEq Domain]
    [Finite OtherDomain] [DecidableEq OtherDomain]
    (domain : BottomUp inputArity Domain) (otherDomain : BottomUp inputArity OtherDomain)
    (injective : Function.Injective alphabet.symbol) :
    machine.equivalent other domain otherDomain = true ↔
      ∀ tree, machine.evaluateLowerOn alphabet domain tree = other.evaluateLowerOn alphabet otherDomain tree := by
  rw [equivalent_evaluateOn_exact]
  apply forall_congr'
  intro tree
  rw [evaluateLowerOn_exact, evaluateLowerOn_exact]
  exact ⟨congrArg _, fun equal => Option.map_injective (Tree.encode_injective injective) equal⟩

end RwLog.Optimized.MacroTree.TopDownRelabel
