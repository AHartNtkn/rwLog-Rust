import RwLogVerified.MacroTree.Expression

/-! Evaluating the instruction tape agrees with typed terms and parameter-state substitution. -/

open Aeneas Aeneas.Std rwlog_core alloc.vec RwLog
open RwLog.Optimized.MacroTree (Port)

namespace RwLogVerified.MacroTree

def valuationIndex {params width : Nat} (assignment : Fin params → Fin width) : Nat :=
  Valuation.rank width (List.ofFn fun i => (assignment i).val)

theorem valuationIndex_lt {params width : Nat} (assignment : Fin params → Fin width) :
    valuationIndex assignment < width ^ params := by
  unfold valuationIndex
  have bounded : ∀ d ∈ List.ofFn (fun i => (assignment i).val), d < width := by
    intro d h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact (assignment i).isLt
  simpa only [List.length_ofFn] using Valuation.rank_lt _ bounded

def portValues {states params count width : Nat} (output : Optimized.TreeAutomata.Automaton (Fin width))
    (assignment : Fin params → Fin width)
    (subtree : Fin count → Fin states → (Fin params → Fin width) → Fin width) : Port states params count → Fin width
  | .parameter i => assignment i
  | .call state position args => subtree position state (fun i => evalState output assignment (args i))

section

variable {nm : Option Nat → Sym} {machine : tree_automata.Machine} {checked : TreeAutomataNative.Valid machine}
variable {layout : macro_tree.Layout} {ordinal : Usize} {children : List Usize} {tables : List (Vec Usize)}
variable {code : List macro_tree.Instruction} {tape : List Usize} {states params count capacity : Nat}
variable {assignment : Fin params → Fin machine.accepting.val.length}

def ChildOutputsAt (layout : macro_tree.Layout) (tables : List (Vec Usize)) (children : List Usize)
    {states params count width : Nat}
    (subtree : Fin count → Fin states → (Fin params → Fin width) → Fin width) : Prop :=
  ∀ (position : Fin count) (child : Usize) (row : Vec Usize),
    children[position.val]? = some child → tables[child.val]? = some row →
    ∀ (state : Fin states) (values : Fin params → Fin width) (actual : Usize),
      row.val[state.val * layout.valuations.val + valuationIndex values]? = some actual →
      actual.val = (subtree position state values).val

private theorem exact_parameter (h : LayoutAt params states machine.accepting.val.length capacity layout)
    (ranked : ordinal.val = valuationIndex assignment) (i : Fin params) :
    Valuation.read layout.width.val ordinal.val i.val = (assignment i).val := by
  rw [h.width_eq, ranked]
  exact congrArg (fun (values : Fin params → Fin machine.accepting.val.length) => (values i).val)
    (Valuation.valuation_rank h.width_pos assignment)

private theorem parameter_expression_value (h : LayoutAt params states machine.accepting.val.length capacity layout)
    (ranked : ordinal.val = valuationIndex assignment)
    (exactTape : TapeAt machine.accepting.val.length
      (InstructionAt nm machine checked layout ordinal tables children) code tape)
    {pc : Nat} {term : Term (Fin params)} (expression : ExpressionAt nm code (ParameterLeaf params) pc term)
    {result : Usize} (emitted : tape[pc]? = some result) :
    result.val = (evalState (TreeAutomataNative.model nm machine checked) assignment term).val := by
  refine expression_value (fun _ _ i _ _ atLeaf emitted => ?_) exactTape expression emitted
  cases atLeaf with
  | parameter indexAt =>
    rw [InstructionAt, indexAt] at emitted
    rw [emitted, exact_parameter h ranked i]

theorem rule_expression_value (h : LayoutAt params states machine.accepting.val.length capacity layout)
    (ranked : ordinal.val = valuationIndex assignment)
    (exactTape : TapeAt machine.accepting.val.length
      (InstructionAt nm machine checked layout ordinal tables children) code tape)
    {subtree : Fin count → Fin states → (Fin params → Fin machine.accepting.val.length) → Fin machine.accepting.val.length}
    (rowsAt : ChildOutputsAt layout tables children subtree)
    {pc : Nat} {term : Term (Port states params count)} (expression : ExpressionAt nm code (RuleLeaf nm code states params count) pc term)
    {result : Usize} (emitted : tape[pc]? = some result) :
    result.val = (evalState (TreeAutomataNative.model nm machine checked)
      (portValues (TreeAutomataNative.model nm machine checked) assignment subtree) term).val := by
  refine expression_value (fun pc _ _ out covered leaf meaning => ?_) exactTape expression emitted
  cases leaf with
  | parameter indexAt =>
    rw [InstructionAt, indexAt] at meaning
    exact meaning.trans (exact_parameter h ranked _)
  | @child state position arguments next i expressions stateAt posAt operands argsAt earlier translates =>
    obtain ⟨child, row, childAt, rowAt, cellAt⟩ := meaning
    let values := fun arg => evalState (TreeAutomataNative.model nm machine checked) assignment (expressions arg)
    have digitsAt : ((argumentDigits arguments.val (tape.take pc)).map UScalar.val) =
        List.ofFn (fun arg => (values arg).val) := by
      simp only [argumentDigits, argsAt, List.map_ofFn, List.ofFn_inj]
      funext arg
      have bound : (operands arg).val < tape.length := (earlier arg).trans covered
      have found : tape[(operands arg).val]? = some tape[(operands arg).val] := List.getElem?_eq_getElem bound
      have correct := parameter_expression_value h ranked exactTape (translates arg) found
      simp only [Function.comp_apply]
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (earlier arg), found]
      exact correct
    rw [posAt] at childAt
    rw [h.width_eq, digitsAt, stateAt] at cellAt
    exact rowsAt i child row childAt rowAt next values out cellAt

end

end RwLogVerified.MacroTree
