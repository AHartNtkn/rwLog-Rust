import RwLog.Optimized.MacroTree.UnarySource.Source

/-! The same ranked unary source family admits separated and top-down rule presentations. -/

namespace RwLog.Optimized.MacroTree.UnarySource

open Recurrence (encode tower)

def arity : Bool → Nat
  | false => 0
  | true => 1

def chain : Nat → Tree arity
  | 0 => .node false Fin.elim0
  | n + 1 => .node true (fun _ => chain n)

theorem chain_complete (tree : Tree arity) : ∃ n, chain n = tree := by
  induction tree with
  | node label children ih =>
    cases label with
    | false => exact ⟨0, congrArg (Tree.node false) (funext fun i => i.elim0)⟩
    | true =>
      obtain ⟨n, child⟩ := ih (0 : Fin 1)
      refine ⟨n + 1, congrArg (Tree.node true) (funext fun i => ?_)⟩
      have only : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rw [only]
      exact child

def Shape.symbol (shape : Shape) : Bool → Sym
  | false => shape.input.zero
  | true => shape.input.successor

theorem Shape.chain_encode (shape : Shape) (depth : Nat) :
    (chain depth).encode shape.symbol = encode shape.input depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    rw [chain, Tree.encode, Tree.fold_node]
    change Term.mk shape.input.successor (List.ofFn (fun _ : Fin 1 => (chain n).encode shape.symbol)) = _
    rw [List.ofFn_succ, List.ofFn_zero, ih]
    rfl

def Shape.initial (shape : Shape) : Fin 1 → GTerm := fun _ => .sym shape.output.zero

def Shape.separated (shape : Shape) : Machine arity 1 1 where
  start := 0
  rule
    | false, _ => .var (.parameter 0)
    | true, _ => .var (.call 0 (0 : Fin 1) (fun _ => tower shape.output.successor shape.stride (.var 0)))

def Shape.topDown (shape : Shape) : Machine arity 1 0 where
  start := 0
  rule
    | false, _ => .sym shape.output.zero
    | true, _ => tower shape.output.successor shape.stride (.var (.call 0 (0 : Fin 1) Fin.elim0))

def domain : BottomUp arity (Fin 1) where
  transition _ _ := 0
  accepting _ := true

private theorem tower_bind {V W : Type} (symbol : Sym) (length : Nat) (tail : Term V) (env : V → Term W) :
    (tower symbol length tail).bind env = tower symbol length (tail.bind env) := by
  induction length with
  | zero => rfl
  | succ length ih => simp [tower, Term.bind, ih]

private theorem tower_add {V : Type} (symbol : Sym) (first second : Nat) (tail : Term V) :
    tower symbol (first + second) tail = tower symbol first (tower symbol second tail) := by
  induction first with
  | zero => simp [tower]
  | succ first ih => simp [tower, Nat.succ_add, ih]

theorem Shape.separated_chain (shape : Shape) (n : Nat) (param : GTerm) :
    shape.separated.evaluate (chain n) 0 (fun _ => param) = tower shape.output.successor (shape.stride * n) param := by
  induction n generalizing param with
  | zero => rfl
  | succ n ih =>
    simp only [chain, Machine.evaluate_node, Shape.separated, Term.bind, tower_bind, Nat.mul_succ, tower_add]
    exact ih _

theorem Shape.topDown_chain (shape : Shape) (n : Nat) :
    shape.topDown.evaluate (chain n) 0 Fin.elim0 = encode shape.output (shape.stride * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shape.encode_next]
    simp only [chain, Machine.evaluate_node, Shape.topDown, tower_bind, Term.bind]
    congr 1
    have empty : (fun i : Fin 0 => (Fin.elim0 i : Term (Fin 0)).bind (Fin.elim0 : Fin 0 → GTerm)) = Fin.elim0 :=
      funext fun i => i.elim0
    rw [empty]
    exact ih

theorem Shape.separated_source (shape : Shape) (program : Program) (name : Name)
    (bodyAt : program.body name = shape.body name) :
    SourceAt program (.call name) shape.symbol shape.separated domain shape.initial := by
  intro pair
  change pair ∈ program.semAt program.sorts.interp (.call name) ↔ _
  rw [shape.source_pairs program _ name bodyAt]
  constructor
  · rintro ⟨depth, left, right⟩
    exact ⟨chain depth, left.trans (shape.chain_encode depth).symm, rfl,
      right.trans (shape.separated_chain depth (.sym shape.output.zero)).symm⟩
  · rintro ⟨tree, left, _, right⟩
    obtain ⟨depth, rfl⟩ := chain_complete tree
    exact ⟨depth, left.trans (shape.chain_encode depth), right.trans (shape.separated_chain depth (.sym shape.output.zero))⟩

theorem Shape.topDown_source (shape : Shape) (program : Program) (name : Name)
    (bodyAt : program.body name = shape.body name) :
    SourceAt program (.call name) shape.symbol shape.topDown domain Fin.elim0 := by
  intro pair
  change pair ∈ program.semAt program.sorts.interp (.call name) ↔ _
  rw [shape.source_pairs program _ name bodyAt]
  constructor
  · rintro ⟨depth, left, right⟩
    exact ⟨chain depth, left.trans (shape.chain_encode depth).symm, rfl, right.trans (shape.topDown_chain depth).symm⟩
  · rintro ⟨tree, left, _, right⟩
    obtain ⟨depth, rfl⟩ := chain_complete tree
    exact ⟨depth, left.trans (shape.chain_encode depth), right.trans (shape.topDown_chain depth)⟩

def Shape.check (shape : Shape) (program : Program) (name : Name) : Bool :=
  decide (shape.input.zero ≠ shape.input.successor ∧ shape.output.zero ≠ shape.output.successor ∧
    program.body name = shape.body name)

def Shape.compile (shape : Shape) (program : Program) (name : Name) :=
  if shape.check program name then some (shape.separated, shape.topDown) else none

theorem Shape.compile_spec (shape : Shape) (program : Program) (name : Name)
    {result : Machine arity 1 1 × Machine arity 1 0} (compiled : shape.compile program name = some result) :
    Function.Injective shape.symbol ∧ SourceAt program (.call name) shape.symbol result.1 domain shape.initial ∧
      SourceAt program (.call name) shape.symbol result.2 domain Fin.elim0 := by
  unfold Shape.compile at compiled
  split at compiled
  · rename_i passes
    have checks : shape.check program name = true := passes
    obtain ⟨inputs, _, exactBody⟩ := of_decide_eq_true checks
    obtain rfl := Option.some.inj compiled.symm
    refine ⟨?_, shape.separated_source program name exactBody, shape.topDown_source program name exactBody⟩
    intro a b equal
    cases a <;> cases b <;> simp_all [Shape.symbol]
  · simp at compiled

/-- Compare the initial leaves and growth rates over a shared unary signature. -/
def Shape.equivalent (left right : Shape) : Bool :=
  decide (left.output.zero = right.output.zero ∧ left.stride = right.stride)

theorem Shape.equivalent_iff (left right : Shape) (inputAt : left.input = right.input)
    (stepAt : left.output.successor = right.output.successor) :
    left.equivalent right = true ↔ left.pairs = right.pairs := by
  rw [Shape.equivalent, decide_eq_true_eq]
  constructor
  · rintro ⟨zeroAt, strideAt⟩
    have outputAt : left.output = right.output := congrArg₂ Recurrence.Signature.mk zeroAt stepAt
    ext pair
    simp only [Shape.pairs, Set.mem_ofPred_eq, inputAt, outputAt, strideAt]
  · intro equal
    have agree (depth : Nat) : encode left.output (left.stride * depth) = encode right.output (right.stride * depth) := by
      have selected : (encode left.input depth, encode left.output (left.stride * depth)) ∈ left.pairs :=
        ⟨depth, rfl, rfl⟩
      rw [equal] at selected
      obtain ⟨other, input, output⟩ := selected
      change encode left.input depth = encode right.input other at input
      rw [inputAt] at input
      obtain rfl : depth = other := Recurrence.encode_injective right.input input
      exact output
    have zeroAt : left.output.zero = right.output.zero := Term.sym.inj (agree 0)
    have outputAt : left.output = right.output := congrArg₂ Recurrence.Signature.mk zeroAt stepAt
    have once := agree 1
    rw [Nat.mul_one, Nat.mul_one, outputAt] at once
    exact ⟨zeroAt, Recurrence.encode_injective right.output once⟩

theorem Shape.checked_equivalence (left right : Shape) {first second : Program} {p q : Name}
    (inputAt : left.input = right.input) (stepAt : left.output.successor = right.output.successor)
    (firstBody : first.body p = left.body p) (secondBody : second.body q = right.body q) :
    left.equivalent right = true ↔ first.pairs (.call p) = second.pairs (.call q) := by
  change left.equivalent right = true ↔ first.semAt first.sorts.interp (.call p) = second.semAt second.sorts.interp (.call q)
  rw [left.source_pairs first _ p firstBody, right.source_pairs second _ q secondBody]
  exact left.equivalent_iff right inputAt stepAt

private def exampleShape : Shape := ⟨⟨"z", "s"⟩, ⟨"base", "grow"⟩, 3⟩

private def exampleProgram : Program := { defs := [("expand", exampleShape.body "expand")], sorts := [] }

private def oddDepth : TreeAutomata.Automaton (Fin 2) where
  tracked := ∅
  atom _ := 0
  apply _ r := if r = 0 then 1 else 0
  accepting state := state == 1

#guard match exampleShape.compile exampleProgram "expand" with
  | none => false
  | some (separated, topDown) =>
    (separated.preimage oddDepth exampleShape.initial).accepts (chain 1) &&
      !(separated.preimage oddDepth exampleShape.initial).accepts (chain 2) &&
      (topDown.preimage oddDepth Fin.elim0).accepts (chain 1) &&
      !(topDown.preimage oddDepth Fin.elim0).accepts (chain 2)

#guard (exampleShape.compile exampleProgram "missing").isNone
#guard exampleShape.equivalent exampleShape
#guard !(exampleShape.equivalent { exampleShape with stride := 2 })

end RwLog.Optimized.MacroTree.UnarySource
