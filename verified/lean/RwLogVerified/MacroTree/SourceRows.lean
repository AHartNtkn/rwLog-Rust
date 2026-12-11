import RwLogVerified.MacroTree.Compute
import RwLogVerified.MacroTree.RuleValue

/-! Postorder native summaries agree with ranked-tree preimage computations. -/

open Aeneas Aeneas.Std rwlog_core alloc.vec RwLog
open RwLog.Optimized.MacroTree (Tree Machine BottomUp Values)

namespace RwLogVerified.MacroTree

section

variable {Label : Type} {arity : Label → Nat} {states params width : Nat}

private theorem get_tabulated {T : Type} {n : Nat} (f : Fin n → T) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'i.isLt = f i
  exact Vector.getElem_ofFn i.isLt

def summaryValue (transducer : Machine arity states params) (output : Optimized.TreeAutomata.Automaton (Fin width))
    (tree : Tree arity) (state : Fin states) (assignment : Fin params → Fin width) : Fin width :=
  Values.lookup params
    ((tree.fold (transducer.transition output)).get state) assignment

theorem summaryValue_node (transducer : Machine arity states params)
    (output : Optimized.TreeAutomata.Automaton (Fin width)) (label : Label)
    (children : Fin (arity label) → Tree arity) (state : Fin states) (values : Fin params → Fin width) :
    summaryValue transducer output (.node label children) state values =
      evalState output (portValues output values (fun position => summaryValue transducer output (children position)))
        (transducer.rule label state) := by
  unfold summaryValue
  rw [Tree.fold_node]
  simp only [Machine.transition, get_tabulated, Values.lookup_tabulate]
  congr 1
  funext port
  cases port <;> rfl

structure RulesEncode (nm : Option Nat → Sym) (program : macro_tree.Program)
    (transducer : Machine arity states params) (constructorCode : Label → Nat) : Prop where
  start : program.start.val = transducer.start.val
  constructor_at : ∀ label, ∃ constructor : macro_tree.Constructor,
    program.constructors.val[constructorCode label]? = some constructor ∧
    constructor.arity.val = arity label ∧
      ∀ state : Fin states, ∃ rule : macro_tree.Rule,
        constructor.rules.val[state.val]? = some rule ∧
        0 < rule.code.val.length ∧
        ExpressionAt nm rule.code.val (RuleLeaf nm rule.code.val states params (arity label))
          (rule.code.val.length - 1) (transducer.rule label state)

inductive InputTreeAt (input : Slice macro_tree.Input) (constructorCode : Label → Nat) : Nat → Tree arity → Prop where
  | node {index : Nat} {label : Label} {row : macro_tree.Input}
      {children : Fin (arity label) → Tree arity} (atRow : input.val[index]? = some row)
      (ctor : row.constructor.val = constructorCode label) (refs : Fin (arity label) → Usize)
      (references : row.children.val = List.ofFn refs) (earlier : ∀ i, (refs i).val < index)
      (encodedChildren : ∀ i, InputTreeAt input constructorCode (refs i).val (children i)) :
      InputTreeAt input constructorCode index (.node label children)

end

section

variable {Label : Type} {arity : Label → Nat} {states params capacity : Nat}
variable {nm : Option Nat → Sym} {machine : tree_automata.Machine} {checked : TreeAutomataNative.Valid machine}
variable {layout : macro_tree.Layout} (h : LayoutAt params states machine.accepting.val.length capacity layout)
variable {program : macro_tree.Program} {transducer : Machine arity states params} {constructorCode : Label → Nat}
variable (rules : RulesEncode nm program transducer constructorCode)

include h rules in
private theorem rule_cell {label : Label} {constructor : macro_tree.Constructor}
    (ctor : program.constructors.val[constructorCode label]? = some constructor)
    {children : Fin (arity label) → Tree arity} {tables : Slice (Vec Usize)} {childRefs : Slice Usize}
    (prior : ChildOutputsAt layout tables.val childRefs.val (fun i =>
      summaryValue transducer (TreeAutomataNative.model nm machine checked) (children i)))
    {q : Fin states} {values : Fin params → Fin machine.accepting.val.length} {out : Usize}
    (cell : SummaryEntry (nm := nm) layout machine checked tables childRefs constructor.rules.deref
      (q.val * layout.valuations.val + valuationIndex values) out) :
    out.val = (summaryValue transducer (TreeAutomataNative.model nm machine checked) (.node label children) q values).val := by
  obtain ⟨expected, atConstructor, _, atRules⟩ := rules.constructor_at label
  have sameConstructor : expected = constructor := Option.some.inj (atConstructor.symm.trans ctor)
  subst expected
  obtain ⟨expectedRule, atRule, _, expression⟩ := atRules q
  obtain ⟨rule, ordinal, ruleAt, ordinalAt, tape, length, result, exactTape⟩ := cell
  have valuationBound : valuationIndex values < layout.valuations.val := by
    rw [h.valuation_count]
    exact valuationIndex_lt values
  have quotient : (q.val * layout.valuations.val + valuationIndex values) / layout.valuations.val = q.val := by
    rw [Nat.mul_comm q.val, Nat.mul_add_div h.valuation_positive, Nat.div_eq_of_lt valuationBound, Nat.add_zero]
  have remainder : (q.val * layout.valuations.val + valuationIndex values) % layout.valuations.val = valuationIndex values := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt valuationBound]
  rw [quotient, Vec.deref, Slice.from_val] at ruleAt
  have sameRule : rule = expectedRule := Option.some.inj (ruleAt.symm.trans atRule)
  subst rule
  have atFinal : tape[expectedRule.code.val.length - 1]? = some out := by
    rw [← length, ← List.getLast?_eq_getElem?]
    exact result
  rw [summaryValue_node]
  exact rule_expression_value h (ordinalAt.trans remainder) exactTape prior expression atFinal

include h rules in
theorem computed_value {input : Slice macro_tree.Input} {rows : Vec (Vec Usize)}
    (computed : ComputedAt (nm := nm) layout machine checked program input rows)
    {index : Nat} {tree : Tree arity} (encoded : InputTreeAt input constructorCode index tree)
    {row : Vec Usize} (atRow : rows.val[index]? = some row)
    {q : Fin states} {values : Fin params → Fin machine.accepting.val.length} {out : Usize}
    (atCell : row.val[q.val * layout.valuations.val + valuationIndex values]? = some out) :
    out.val = (summaryValue transducer (TreeAutomataNative.model nm machine checked) tree q values).val := by
  induction encoded generalizing row q values out with
  | @node pos label encodedRow children atInputRow ctorCode refs refsAt prior _ ih =>
    obtain ⟨actualRow, summary, atActual, atSummary, exactSummary⟩ :=
      computed.checked pos (List.getElem?_eq_some_iff.mp atRow).1
    have sameInput : actualRow = encodedRow := Option.some.inj (atActual.symm.trans atInputRow)
    have sameSummary : summary = row := Option.some.inj (atSummary.symm.trans atRow)
    subst actualRow
    subst summary
    obtain ⟨constructor, atCtor, _, _, _, correct⟩ := exactSummary
    rw [ctorCode] at atCtor
    obtain ⟨value, atValue, exactCell⟩ := correct.exact_entry _ (List.getElem?_eq_some_iff.mp atCell).1
    have sameValue : value = out := Option.some.inj (atValue.symm.trans atCell)
    subst value
    refine rule_cell h rules atCtor ?_ exactCell
    intro childPos child childRow atChild atChildRow state assignment value emitted
    have refAt : encodedRow.children.deref.val[childPos.val]? = some (refs childPos) := by
      rw [Vec.deref, Slice.from_val, refsAt]
      have bound : childPos.val < (List.ofFn refs).length := by simpa only [List.length_ofFn] using childPos.isLt
      rw [List.getElem?_eq_getElem bound, List.getElem_ofFn]
    have sameChild : child = refs childPos := Option.some.inj (atChild.symm.trans refAt)
    subst child
    rw [tablesBefore_val, List.getElem?_take_of_lt (prior childPos)] at atChildRow
    exact ih childPos atChildRow emitted

end

end RwLogVerified.MacroTree
