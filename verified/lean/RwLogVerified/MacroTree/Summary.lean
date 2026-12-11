import RwLogVerified.MacroTree.Tape
import RwLogVerified.MacroTree.Program

/-! Dense summary rows enumerate each state and parameter valuation once. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.MacroTree

structure SummaryAt (width cells : Nat) (entry : Nat → Usize → Prop) (values : List Usize) : Prop where
  length : values.length ≤ cells
  bounded : BoundedStates width values
  exact_entry : ∀ i < values.length, ∃ out, values[i]? = some out ∧ entry i out

private theorem SummaryAt.push {width cells : Nat} {entry : Nat → Usize → Prop} {values : List Usize}
    (h : SummaryAt width cells entry values) (more : values.length < cells) {value : Usize}
    (bounded : value.val < width) (correct : entry values.length value) :
    SummaryAt width cells entry (values ++ [value]) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    omega
  · intro d about
    rcases List.mem_append.mp about with mem | last
    · exact h.bounded d mem
    · obtain rfl := List.mem_singleton.mp last
      exact bounded
  · intro i hi
    have hbound : i ≤ values.length := by simpa using hi
    rcases Nat.lt_or_eq_of_le hbound with old | rfl
    · obtain ⟨out, ho, he⟩ := h.exact_entry i old
      refine ⟨out, ?_, he⟩
      rwa [List.getElem?_append_left old]
    · exact ⟨value, by simp, correct⟩

section

variable {nm : Option Nat → Sym} (hnm : Function.Injective nm)
variable {parameters states width capacity : Nat} (layout : macro_tree.Layout)
variable (h : LayoutAt parameters states width capacity layout)
variable (machine : tree_automata.Machine) (checked : TreeAutomataNative.Valid machine)
variable (machineWidth : machine.accepting.val.length = width)
variable (tables : Slice (Vec Usize)) (tablesValid : TablesAt width layout.summary.val tables.val)
variable (children : Slice Usize) (hchildren : ∀ child ∈ children.val, child.val < tables.val.length)
variable (rules : Slice macro_tree.Rule) (ruleCount : rules.val.length = states)
variable (ruleOK : ∀ rule ∈ rules.val, RuleAt states parameters children.val.length rule)

def SummaryEntry (index : Nat) (out : Usize) : Prop :=
  ∃ (rule : macro_tree.Rule) (ordinal : Usize), rules.val[index / layout.valuations.val]? = some rule ∧
    ordinal.val = index % layout.valuations.val ∧ ∃ tape : List Usize,
      tape.length = rule.code.val.length ∧ tape.getLast? = some out ∧
        TapeAt machine.accepting.val.length (TapeMeaning (nm := nm) layout machine checked tables children ordinal)
          rule.code.val tape

include hnm h machineWidth tablesValid hchildren ruleCount ruleOK in
private theorem summarize_loop_spec (origin fuel : Usize) (summary : Vec Usize) (fuelBound : fuel.val ≤ origin.val)
    (valid : SummaryAt width layout.summary.val (SummaryEntry (nm := nm) layout machine checked tables children rules)
      summary.val) :
    macro_tree.summarize_row_loop layout machine.symbols machine.default machine.application machine.accepting
      tables children rules fuel summary ⦃ cells rest out =>
        cells = layout.summary ∧ rest.val ≤ origin.val ∧
          SummaryAt width layout.summary.val (SummaryEntry (nm := nm) layout machine checked tables children rules) out.val ⦄ := by
  unfold macro_tree.summarize_row_loop
  let invariant (state : Usize × Vec Usize) : Prop := state.1.val ≤ origin.val ∧
    SummaryAt width layout.summary.val (SummaryEntry (nm := nm) layout machine checked tables children rules) state.2.val
  apply loop.spec_decr_nat (fun state : Usize × Vec Usize => layout.summary.val - state.2.val.length) invariant
  · rintro ⟨left, partialRow⟩ ⟨hFuel, hSummary⟩
    dsimp only at hFuel hSummary
    unfold macro_tree.summarize_row_loop.body
    dsimp only
    split
    · have more : partialRow.val.length < layout.summary.val := by scalar_tac
      step with spend_spec left 1#usize as ⟨paid, rest, hpaid, hrest⟩
      have restBound : rest.val ≤ origin.val := by split at hrest <;> omega
      split
      · have positive := h.valuation_positive
        step with Usize.div_spec partialRow.len (y := layout.valuations) positive.ne' as ⟨state, hstate⟩
        step with Usize.rem_spec partialRow.len (y := layout.valuations) positive.ne' as ⟨ordinal, hordinal⟩
        have stateEq : state.val = partialRow.val.length / layout.valuations.val := by simpa only [Vec.len_val] using hstate
        have ordinalEq : ordinal.val = partialRow.val.length % layout.valuations.val := by simpa only [Vec.len_val] using hordinal
        have stateBound : state.val < rules.val.length := by
          rw [stateEq, ruleCount, Nat.div_lt_iff_lt_mul positive, ← h.summary_length]
          exact more
        step with Slice.index_usize_spec rules state stateBound as ⟨rule, hRule⟩
        obtain ⟨_, flags, len, scopes⟩ := ruleOK rule (hRule ▸ List.getElem_mem stateBound)
        have flagsLength : flags.length = rule.code.deref.val.length := by simpa only [Vec.deref, Slice.from_val] using len
        have scopedTape : ScopedPrefix states parameters children.val.length rule.code.deref.val flags := by
          simpa only [Vec.deref, Slice.from_val] using scopes
        step with evaluate_rule_spec hnm layout h machine checked machineWidth tables tablesValid
          children hchildren rule.code.deref ordinal flags flagsLength scopedTape rest as ⟨result, after, hAfter, hOut⟩
        have afterBound : after.val ≤ origin.val := hAfter.trans restBound
        cases result with
        | none => exact (WP.spec_ok _).mpr ⟨rfl, afterBound, hSummary⟩
        | some out =>
          obtain ⟨outBound, tape, tapeLength, last, tapeAt⟩ := hOut out rfl
          have correct : SummaryEntry (nm := nm) layout machine checked tables children rules partialRow.val.length out := by
            refine ⟨rule, ordinal, ?_, ordinalEq, tape, ?_, last, ?_⟩
            · rw [← stateEq, hRule, List.getElem?_eq_getElem stateBound]
            · simpa only [Vec.deref, Slice.from_val] using tapeLength
            · simpa only [machineWidth, Vec.deref, Slice.from_val] using tapeAt
          have room : partialRow.val.length < Usize.max := by scalar_tac
          step with Vec.push_spec partialRow out room as ⟨next, hnext⟩
          have nextLength : next.val.length = partialRow.val.length + 1 := by simp [hnext]
          have decreases : layout.summary.val - next.val.length < layout.summary.val - partialRow.val.length := by omega
          exact ⟨⟨afterBound, hnext ▸ hSummary.push more outBound correct⟩, decreases⟩
      · exact (WP.spec_ok _).mpr ⟨rfl, restBound, hSummary⟩
    · exact (WP.spec_ok _).mpr ⟨rfl, hFuel, hSummary⟩
  · exact ⟨fuelBound, valid⟩

include hnm h machineWidth tablesValid hchildren ruleCount ruleOK in
theorem summarize_row_spec (fuel : Usize) :
    macro_tree.summarize_row layout machine tables children rules fuel ⦃ result left =>
      left.val ≤ fuel.val ∧ (∀ summary, result = some summary → summary.val.length = layout.summary.val ∧
        SummaryAt width layout.summary.val (SummaryEntry (nm := nm) layout machine checked tables children rules)
          summary.val) ⦄ := by
  unfold macro_tree.summarize_row
  have initial : SummaryAt width layout.summary.val
      (SummaryEntry (nm := nm) layout machine checked tables children rules) (Vec.new Usize).val := by
    constructor <;> simp [BoundedStates]
  step with summarize_loop_spec hnm layout h machine checked machineWidth tables tablesValid children hchildren
    rules ruleCount ruleOK fuel fuel (Vec.new Usize) le_rfl initial as ⟨cells, left, summary, hsize, hleft, hsummary⟩
  split
  · have len : summary.val.length = layout.summary.val := by scalar_tac
    refine (WP.spec_ok _).mpr ⟨hleft, ?_⟩
    intro result he
    cases he
    exact ⟨len, hsummary⟩
  · exact (WP.spec_ok _).mpr ⟨hleft, by simp⟩

end

end RwLogVerified.MacroTree
