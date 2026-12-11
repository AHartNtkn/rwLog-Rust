import RwLogVerified.MacroTree.Summary
import RwLogVerified.MacroTree.Children

/-! Input DAG traversal retains exact indexed rows for all processed inputs. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.MacroTree

section

variable {nm : Option Nat → Sym} (hnm : Function.Injective nm)
variable {parameters states width capacity : Nat} (layout : macro_tree.Layout)
variable (h : LayoutAt parameters states width capacity layout)
variable (machine : tree_automata.Machine) (checked : TreeAutomataNative.Valid machine)
variable (machineWidth : machine.accepting.val.length = width) (program : macro_tree.Program)

def InputSummary (earlier : Slice (Vec Usize)) (input : macro_tree.Input) (row : Vec Usize) : Prop :=
  ∃ constructor : macro_tree.Constructor, program.constructors.val[input.constructor.val]? = some constructor ∧
    input.children.val.length = constructor.arity.val ∧
    (∀ child ∈ input.children.val, child.val < earlier.val.length) ∧ row.val.length = layout.summary.val ∧
    SummaryAt machine.accepting.val.length layout.summary.val
      (SummaryEntry (nm := nm) layout machine checked earlier
        input.children.deref constructor.rules.deref) row.val

include hnm h machineWidth in
theorem compute_row_spec (hprogram : ProgramAt program) (hstates : program.states.val = states)
    (hparameters : program.parameters.val = parameters) (earlier : Slice (Vec Usize))
    (tables : TablesAt width layout.summary.val earlier.val) (input : macro_tree.Input) (fuel : Usize) :
    macro_tree.compute_row layout machine earlier input program.constructors fuel ⦃ result left =>
      left.val ≤ fuel.val ∧ match result with
      | .Err _ => True
      | .Ok row => InputSummary (nm := nm) layout machine checked program earlier input row ⦄ := by
  unfold macro_tree.compute_row
  step with spend_spec fuel 1#usize as ⟨paid, rest, hpaid, hrest⟩
  have bound : rest.val ≤ fuel.val := by split at hrest <;> omega
  split
  · split
    · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩
    · have hi : input.constructor.val < program.constructors.val.length := by scalar_tac
      step with Slice.index_usize_spec program.constructors input.constructor hi as ⟨ctor, hctor⟩
      have atCtor : program.constructors.val[input.constructor.val]? = some ctor := by
        rw [hctor, List.getElem?_eq_getElem hi]
      have validCtor := hprogram.2 ctor (hctor ▸ List.getElem_mem hi)
      split
      · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩
      · have childrenCount : input.children.val.length = ctor.arity.val := by scalar_tac
        step with spend_spec rest input.children.len as ⟨paidChildren, left, hpaidChildren, hleft⟩
        have leftBound : left.val ≤ fuel.val := by split at hleft <;> omega
        split
        · step with proper_children_spec input.children.deref earlier.len as ⟨valid, hvalid⟩
          split
          · rename_i success
            have proper : ∀ child ∈ input.children.deref.val, child.val < earlier.val.length := by
              simpa only [Slice.len_val] using hvalid.mp success
            have ruleCount : ctor.rules.deref.val.length = states := by
              simpa only [Vec.deref, Slice.from_val, hstates] using validCtor.1
            have rulesAt : ∀ rule ∈ ctor.rules.deref.val, RuleAt states parameters input.children.deref.val.length rule := by
              simpa only [Vec.deref, Slice.from_val, childrenCount, hstates, hparameters] using validCtor.2
            step with summarize_row_spec hnm layout h machine checked machineWidth earlier tables
              input.children.deref proper ctor.rules.deref ruleCount rulesAt left as ⟨out, remainder, hRem, hOut⟩
            cases out with
            | none => exact (WP.spec_ok _).mpr ⟨hRem.trans leftBound, trivial⟩
            | some row =>
              obtain ⟨length, correct⟩ := hOut row rfl
              refine (WP.spec_ok _).mpr ⟨hRem.trans leftBound, ctor, atCtor, childrenCount, ?_, length, ?_⟩
              · simpa only [Vec.deref, Slice.from_val] using proper
              · simpa only [machineWidth] using correct
          · exact (WP.spec_ok _).mpr ⟨leftBound, trivial⟩
        · exact (WP.spec_ok _).mpr ⟨leftBound, trivial⟩
  · exact (WP.spec_ok _).mpr ⟨bound, trivial⟩

def tablesBefore (tables : Vec (Vec Usize)) (index : Nat) : Slice (Vec Usize) :=
  Slice.from (tables.val.take index) (by
    rw [List.length_take]
    exact (Nat.min_le_right ..).trans tables.property)

theorem tablesBefore_val (tables : Vec (Vec Usize)) (index : Nat) :
    (tablesBefore tables index).val = tables.val.take index := by simp [tablesBefore]

structure ComputedAt (input : Slice macro_tree.Input) (rows : Vec (Vec Usize)) : Prop where
  length : rows.val.length ≤ input.val.length
  checked : ∀ i < rows.val.length, ∃ encoded summary, input.val[i]? = some encoded ∧ rows.val[i]? = some summary ∧
    InputSummary (nm := nm) layout machine checked program (tablesBefore rows i) encoded summary

theorem ComputedAt.bounds {input : Slice macro_tree.Input} {rows : Vec (Vec Usize)}
    (complete : ComputedAt (nm := nm) layout machine checked program input rows) :
    TablesAt machine.accepting.val.length layout.summary.val rows.val := by
  intro row mem
  obtain ⟨i, hi, eq⟩ := List.getElem_of_mem mem
  obtain ⟨encoded, summary, _, hsummary, correct⟩ := complete.checked i hi
  rw [List.getElem?_eq_getElem hi, eq] at hsummary
  obtain rfl : row = summary := Option.some.inj hsummary
  obtain ⟨_, _, _, _, length, semantics⟩ := correct
  exact ⟨length, semantics.bounded⟩

private theorem ComputedAt.push {input : Slice macro_tree.Input} {rows next : Vec (Vec Usize)}
    (complete : ComputedAt (nm := nm) layout machine checked program input rows)
    (more : rows.val.length < input.val.length) {summary : Vec Usize} (written : next.val = rows.val ++ [summary])
    {encoded : macro_tree.Input} (expr : input.val[rows.val.length]? = some encoded)
    (correct : InputSummary (nm := nm) layout machine checked program rows.deref encoded summary) :
    ComputedAt (nm := nm) layout machine checked program input next := by
  refine ⟨?_, ?_⟩
  · rw [written, List.length_append, List.length_singleton]
    omega
  · intro i bound
    have atMost : i ≤ rows.val.length := by simpa [written] using bound
    rcases Nat.lt_or_eq_of_le atMost with old | rfl
    · obtain ⟨row, out, hin, hout, exactOut⟩ := complete.checked i old
      have same : tablesBefore next i = tablesBefore rows i := by
        apply Slice.ext
        rw [tablesBefore_val, tablesBefore_val, written, List.take_append_of_le_length old.le]
      exact ⟨row, out, hin, by rwa [written, List.getElem?_append_left old], same.symm ▸ exactOut⟩
    · have same : tablesBefore next rows.val.length = rows.deref := by
        apply Slice.ext
        simp only [tablesBefore_val, written, List.take_append_of_le_length (Nat.le_refl _), List.take_length,
          Vec.deref, Slice.from_val]
      exact ⟨encoded, summary, expr, by simp [written], same.symm ▸ correct⟩

include hnm h machineWidth in
private theorem compute_loop_spec (hprogram : ProgramAt program) (hstates : program.states.val = states)
    (hparameters : program.parameters.val = parameters) (input : Slice macro_tree.Input)
    (origin fuel : Usize) (rows : Vec (Vec Usize)) (fuelBound : fuel.val ≤ origin.val)
    (rowsAt : ComputedAt (nm := nm) layout machine checked program input rows) :
    macro_tree.compute_loop layout program.constructors input machine.symbols machine.default machine.application
      machine.accepting fuel rows ⦃ left out failure => left.val ≤ origin.val ∧
        (failure = none → out.val.length = input.val.length ∧ ComputedAt (nm := nm) layout machine checked program input out) ⦄ := by
  unfold macro_tree.compute_loop
  let invariant (state : Usize × Vec (Vec Usize)) : Prop := state.1.val ≤ origin.val ∧
    ComputedAt (nm := nm) layout machine checked program input state.2
  apply loop.spec_decr_nat (fun state : Usize × Vec (Vec Usize) => input.val.length - state.2.val.length) invariant
  · rintro ⟨currentFuel, previous⟩ ⟨hFuel, previousAt⟩
    dsimp only at hFuel previousAt
    unfold macro_tree.compute_loop.body
    dsimp only
    split
    · have more : previous.val.length < input.val.length := by scalar_tac
      step with Slice.index_usize_spec input previous.len more as ⟨encoded, hencoded⟩
      have atInput : input.val[previous.val.length]? = some encoded := by
        rw [List.getElem?_eq_getElem more]
        simpa only [Vec.len_val] using congrArg some hencoded.symm
      have tablesAt : TablesAt width layout.summary.val previous.deref.val := by
        simpa only [Vec.deref, Slice.from_val, machineWidth] using previousAt.bounds layout machine checked program
      step with compute_row_spec hnm layout h machine checked machineWidth program hprogram hstates
        hparameters previous.deref tablesAt encoded currentFuel as ⟨result, left, hl, rowAt⟩
      have bound : left.val ≤ origin.val := hl.trans hFuel
      cases result with
      | Err reason => exact (WP.spec_ok _).mpr ⟨bound, by simp⟩
      | Ok row =>
        have room : previous.val.length < Usize.max := by scalar_tac
        step with Vec.push_spec previous row room as ⟨next, hn⟩
        have newLength : next.val.length = previous.val.length + 1 := by simp [hn]
        have decreases : input.val.length - next.val.length < input.val.length - previous.val.length := by omega
        exact ⟨⟨bound, previousAt.push layout machine checked program more hn atInput rowAt⟩, decreases⟩
    · have kept := previousAt.length
      have length : previous.val.length = input.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr ⟨hFuel, fun _ => ⟨length, previousAt⟩⟩
  · exact ⟨fuelBound, rowsAt⟩

include hnm h machineWidth in
theorem compute_spec (hprogram : ProgramAt program) (hstates : program.states.val = states)
    (hparameters : program.parameters.val = parameters) (input : Slice macro_tree.Input) (fuel : Usize) :
    macro_tree.compute layout program.constructors input machine fuel ⦃ result left =>
      left.val ≤ fuel.val ∧ match result with
      | .Err _ => True
      | .Ok rows => rows.val.length = input.val.length ∧ ComputedAt (nm := nm) layout machine checked program input rows ⦄ := by
  unfold macro_tree.compute
  have empty : ComputedAt (nm := nm) layout machine checked program input (Vec.new (Vec Usize)) := by
    constructor <;> simp
  step with compute_loop_spec hnm layout h machine checked machineWidth program hprogram hstates
    hparameters input fuel fuel (Vec.new (Vec Usize)) le_rfl empty as ⟨left, rows, failure, hleft, hrows⟩
  cases failure with
  | none => exact (WP.spec_ok _).mpr ⟨hleft, hrows rfl⟩
  | some _ => exact (WP.spec_ok _).mpr ⟨hleft, trivial⟩

end

end RwLogVerified.MacroTree
