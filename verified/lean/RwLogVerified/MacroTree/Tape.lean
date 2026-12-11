import RwLogVerified.MacroTree.Instruction
import RwLogVerified.MacroTree.Rules

/-! Evaluating a checked rule maintains an exact prefix of its state tape. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.MacroTree

structure TapeAt (width : Nat) (meaning : List Usize → macro_tree.Instruction → Usize → Prop)
    (code : List macro_tree.Instruction) (values : List Usize) : Prop where
  length : values.length ≤ code.length
  bounded : BoundedStates width values
  checked : ∀ i < values.length, ∃ opcode result, code[i]? = some opcode ∧ values[i]? = some result ∧
    meaning (values.take i) opcode result

private theorem TapeAt.push {width : Nat} {meaning : List Usize → macro_tree.Instruction → Usize → Prop}
    {code : List macro_tree.Instruction} {values : List Usize} (h : TapeAt width meaning code values)
    (more : values.length < code.length) {opcode : macro_tree.Instruction}
    (op : code[values.length]? = some opcode) {value : Usize} (bound : value.val < width)
    (meaningAt : meaning values opcode value) : TapeAt width meaning code (values ++ [value]) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro d about
    rcases List.mem_append.mp about with previous | single
    · exact h.bounded _ previous
    · obtain rfl := List.mem_singleton.mp single
      exact bound
  · intro i hi
    have iBound : i ≤ values.length := by simpa using hi
    rcases Nat.lt_or_eq_of_le iBound with early | rfl
    · obtain ⟨op', value', hOp, hValue, hMeaning⟩ := h.checked i early
      refine ⟨op', value', hOp, ?_, ?_⟩
      · rwa [List.getElem?_append_left early]
      · simpa only [List.take_append_of_le_length early.le] using hMeaning
    · refine ⟨opcode, value, op, by simp, ?_⟩
      simpa only [List.take_append_of_le_length (Nat.le_refl _), List.take_length] using meaningAt

section

variable {nm : Option Nat → Sym} (hnm : Function.Injective nm)
variable {parameters states width capacity : Nat} (layout : macro_tree.Layout)
variable (h : LayoutAt parameters states width capacity layout)
variable (machine : tree_automata.Machine) (checked : TreeAutomataNative.Valid machine)
variable (machineWidth : machine.accepting.val.length = width)
variable (tables : Slice (Vec Usize)) (tablesValid : TablesAt width layout.summary.val tables.val)
variable (children : Slice Usize) (hchildren : ∀ child ∈ children.val, child.val < tables.val.length)
variable (code : Slice macro_tree.Instruction) (valuation : Usize)

abbrev TapeMeaning (values : List Usize) (instruction : macro_tree.Instruction) (out : Usize) : Prop :=
  InstructionAt nm machine checked layout valuation tables.val children.val values instruction out

include hnm h machineWidth tablesValid hchildren in
private theorem evaluate_rule_loop_spec (flags : List Bool) (flagsLength : flags.length = code.val.length)
    (scopes : ScopedPrefix states parameters children.val.length code.val flags)
    (origin fuel : Usize) (values : Vec Usize) (fuelBound : fuel.val ≤ origin.val)
    (tape : TapeAt width (TapeMeaning (nm := nm) layout machine checked tables children valuation) code.val values.val) :
    macro_tree.evaluate_rule_loop layout machine.symbols machine.default machine.application machine.accepting
      tables children code valuation fuel values ⦃ rest out => rest.val ≤ origin.val ∧
        TapeAt width (TapeMeaning (nm := nm) layout machine checked tables children valuation) code.val out.val ⦄ := by
  unfold macro_tree.evaluate_rule_loop
  let invariant (state : Usize × Vec Usize) : Prop := state.1.val ≤ origin.val ∧
    TapeAt width (TapeMeaning (nm := nm) layout machine checked tables children valuation) code.val state.2.val
  apply loop.spec_decr_nat (fun state : Usize × Vec Usize => code.val.length - state.2.val.length) invariant
  · rintro ⟨remaining, built⟩ ⟨hFuel, hTape⟩
    dsimp only at hFuel hTape
    unfold macro_tree.evaluate_rule_loop.body
    dsimp only
    split
    · have more : built.val.length < code.val.length := by scalar_tac
      step with Slice.index_usize_spec code built.len more as ⟨opcode, hOpcode⟩
      have atOpcode : code.val[built.val.length]? = some opcode := by
        rw [List.getElem?_eq_getElem more]
        simpa only [Vec.len_val] using congrArg some hOpcode.symm
      obtain ⟨known, flag, knownAt, _, scope⟩ := scopes.checked built.val.length (by omega)
      have same : known = opcode := Option.some.inj (knownAt.symm.trans atOpcode)
      subst known
      have flagsHere : (flags.take built.val.length).length = built.deref.val.length := by
        have flagCount : built.val.length ≤ flags.length := by omega
        simp only [List.length_take, Vec.deref, Slice.from_val, Nat.min_eq_left flagCount]
      have builtBound : BoundedStates width built.deref.val := by
        simpa only [Vec.deref, Slice.from_val] using hTape.bounded
      step with evaluate_instruction_spec hnm layout h machine checked machineWidth valuation remaining
        tables tablesValid children built.deref hchildren builtBound (flags.take built.val.length) flagsHere
        opcode flag scope as ⟨result, left, hLeft, hInstruction⟩
      have leftBound : left.val ≤ origin.val := hLeft.trans hFuel
      cases result with
      | none => exact (WP.spec_ok _).mpr ⟨leftBound, hTape⟩
      | some value =>
        obtain ⟨hValue, meaning⟩ := hInstruction value rfl
        have exactValue : TapeMeaning (nm := nm) layout machine checked tables children valuation built.val opcode value := by
          simpa only [Vec.deref, Slice.from_val] using meaning
        have room : built.val.length < Usize.max := by scalar_tac
        step with Vec.push_spec built value room as ⟨next, hnext⟩
        have length : next.val.length = built.val.length + 1 := by simp [hnext]
        have decreases : code.val.length - next.val.length < code.val.length - built.val.length := by omega
        exact ⟨⟨leftBound, hnext ▸ hTape.push more atOpcode hValue exactValue⟩, decreases⟩
    · exact (WP.spec_ok _).mpr ⟨hFuel, hTape⟩
  · exact ⟨fuelBound, tape⟩

include hnm h machineWidth tablesValid hchildren in
/-- An output operand comes from the final instruction of one exact complete tape. -/
theorem evaluate_rule_spec (flags : List Bool) (flagsLength : flags.length = code.val.length)
    (scopes : ScopedPrefix states parameters children.val.length code.val flags) (fuel : Usize) :
    macro_tree.evaluate_rule layout machine tables children code valuation fuel ⦃ result left =>
      left.val ≤ fuel.val ∧ (∀ output, result = some output → output.val < width ∧
        ∃ values : List Usize, values.length = code.val.length ∧ values.getLast? = some output ∧
          TapeAt width (TapeMeaning (nm := nm) layout machine checked tables children valuation) code.val values) ⦄ := by
  unfold macro_tree.evaluate_rule
  have initial : TapeAt width (TapeMeaning (nm := nm) layout machine checked tables children valuation) code.val (Vec.new Usize).val := by
    constructor <;> simp [BoundedStates]
  step with evaluate_rule_loop_spec hnm layout h machine checked machineWidth tables tablesValid
    children hchildren code valuation flags flagsLength scopes fuel fuel (Vec.new Usize) le_rfl initial
    as ⟨left, values, hleft, hvalues⟩
  split
  · exact (WP.spec_ok _).mpr ⟨hleft, by simp⟩
  · have length : values.val.length = code.val.length := by scalar_tac
    step with Vec.is_empty.spec values as ⟨empty, he⟩
    split
    · exact (WP.spec_ok _).mpr ⟨hleft, by simp⟩
    · have positive : 0 < values.val.length := by scalar_tac
      step with Usize.sub_spec (x := values.len) (y := 1#usize) (by scalar_tac) as ⟨index, hi⟩
      have bound : index.val < values.val.length := by scalar_tac
      step with Vec.index_usize_spec values index bound as ⟨output, ho⟩
      refine ⟨hleft, ?_⟩
      intro out hout
      cases hout
      have lastIndex : index.val = values.val.length - 1 := by scalar_tac
      refine ⟨hvalues.bounded _ (ho ▸ List.getElem_mem bound), values.val, length, ?_, hvalues⟩
      rw [List.getLast?_eq_getElem?, ho, ← lastIndex, List.getElem?_eq_getElem bound]

end

end RwLogVerified.MacroTree
