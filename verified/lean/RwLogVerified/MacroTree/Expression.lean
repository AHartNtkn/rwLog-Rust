import RwLogVerified.MacroTree.Tape

/-! A finite, topological native rule can encode a typed macro expression. -/

open Aeneas Aeneas.Std rwlog_core alloc.vec RwLog

namespace RwLogVerified.MacroTree

abbrev evalState := @RwLog.Optimized.MacroTree.evaluateState

inductive ExpressionAt {V : Type} (nm : Option Nat → Sym)
    (code : List macro_tree.Instruction) (leaf : Nat → macro_tree.Instruction → V → Prop) :
    Nat → Term V → Prop where
  | symbol {pc : Nat} {symbol : U32} (atCode : code[pc]? = some (.Symbol symbol)) :
      ExpressionAt nm code leaf pc (.sym (nm (some symbol.val)))
  | application {pc : Nat} {left right : Usize} {first second : Term V}
      (atCode : code[pc]? = some (.Application left right))
      (leftPrior : left.val < pc) (rightPrior : right.val < pc)
      (lhs : ExpressionAt nm code leaf left.val first) (rhs : ExpressionAt nm code leaf right.val second) :
      ExpressionAt nm code leaf pc (.app first second)
  | variable {pc : Nat} {op : macro_tree.Instruction} {value : V}
      (atCode : code[pc]? = some op) (atLeaf : leaf pc op value) :
      ExpressionAt nm code leaf pc (.var value)

section

variable {nm : Option Nat → Sym} {machine : tree_automata.Machine} {checked : TreeAutomataNative.Valid machine}
variable {layout : macro_tree.Layout} {ordinal : Usize} {children : List Usize} {tables : List (Vec Usize)}
variable {code : List macro_tree.Instruction} {tape : List Usize}

theorem expression_value {V : Type} {leaf : Nat → macro_tree.Instruction → V → Prop}
    {vars : V → Fin machine.accepting.val.length}
    (valueAt : ∀ pc op v d,
      pc < tape.length → leaf pc op v → InstructionAt nm machine checked layout ordinal tables children (tape.take pc) op d →
        d.val = (vars v).val)
    (exactTape : TapeAt machine.accepting.val.length
      (InstructionAt nm machine checked layout ordinal tables children) code tape)
    {pc : Nat} {term : Term V} (expression : ExpressionAt nm code leaf pc term)
    {result : Usize} (emitted : tape[pc]? = some result) :
    result.val = (evalState (TreeAutomataNative.model nm machine checked) vars term).val := by
  induction expression generalizing result with
  | symbol atCode =>
    obtain ⟨op, out, opAt, outAt, meaning⟩ := exactTape.checked _ (List.getElem?_eq_some_iff.mp emitted).1
    obtain rfl := Option.some.inj (opAt.symm.trans atCode)
    obtain rfl := Option.some.inj (outAt.symm.trans emitted)
    exact meaning
  | @application pc left right first second atCode leftPrior rightPrior _ _ ihLeft ihRight =>
    obtain ⟨op, out, opAt, outAt, meaning⟩ := exactTape.checked _ (List.getElem?_eq_some_iff.mp emitted).1
    obtain rfl := Option.some.inj (opAt.symm.trans atCode)
    obtain rfl := Option.some.inj (outAt.symm.trans emitted)
    obtain ⟨l, r, hl, hr, lBound, rBound, applied⟩ := meaning
    rw [List.getElem?_take_of_lt leftPrior] at hl
    rw [List.getElem?_take_of_lt rightPrior] at hr
    have lEq : (⟨l.val, lBound⟩ : Fin machine.accepting.val.length) =
        evalState (TreeAutomataNative.model nm machine checked) vars first := Fin.ext (ihLeft hl)
    have rEq : (⟨r.val, rBound⟩ : Fin machine.accepting.val.length) =
        evalState (TreeAutomataNative.model nm machine checked) vars second := Fin.ext (ihRight hr)
    rw [applied, lEq, rEq]
    rfl
  | «variable» atCode atLeaf =>
    obtain ⟨op, out, opAt, outAt, meaning⟩ := exactTape.checked _ (List.getElem?_eq_some_iff.mp emitted).1
    obtain rfl := Option.some.inj (opAt.symm.trans atCode)
    obtain rfl := Option.some.inj (outAt.symm.trans emitted)
    exact valueAt _ _ _ _ (List.getElem?_eq_some_iff.mp emitted).1 atLeaf meaning

end

inductive ParameterLeaf (params : Nat) : Nat → macro_tree.Instruction → Fin params → Prop where
  | parameter {pc : Nat} {index : Usize} {i : Fin params} (indexAt : index.val = i.val) :
      ParameterLeaf params pc (.Parameter index) i

open RwLog.Optimized.MacroTree (Port)

inductive RuleLeaf (nm : Option Nat → Sym) (code : List macro_tree.Instruction) (states params count : Nat) :
    Nat → macro_tree.Instruction → Port states params count → Prop where
  | parameter {pc : Nat} {index : Usize} {i : Fin params} (indexAt : index.val = i.val) :
      RuleLeaf nm code states params count pc (.Parameter index) (.parameter i)
  | child {pc : Nat} {state position : Usize} {arguments : Vec Usize}
      {q : Fin states} {i : Fin count} {expressions : Fin params → Term (Fin params)}
      (stateAt : state.val = q.val) (positionAt : position.val = i.val)
      (operands : Fin params → Usize) (argumentsAt : arguments.val = List.ofFn operands)
      (before : ∀ arg, (operands arg).val < pc)
      (translated : ∀ arg, ExpressionAt nm code (ParameterLeaf params) (operands arg).val (expressions arg)) :
      RuleLeaf nm code states params count pc (.Child state position arguments) (.call q i expressions)

end RwLogVerified.MacroTree
