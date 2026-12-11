import RwLogVerified.MacroTree.Compute

/-! Public snapshot verification for the native macro-tree decision. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec RwLog

namespace RwLogVerified.MacroTree

private def maxCells : Nat := core.num.Isize.MAX.val.toNat / (16 * (System.Platform.numBits / 8))

private theorem max_cells_lt : maxCells < Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [maxCells, core.num.Isize.MAX, Isize.max, Isize.numBits,
      IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]

private theorem max_cells_spec : macro_tree.MAX_CELLS ⦃ out => out.val = maxCells ⦄ := by
  unfold macro_tree.MAX_CELLS
  have signed : 0 ≤ core.num.Isize.MAX.val ∧ core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
        IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX signed as ⟨signedMax, hsigned⟩
  have bitsFit : core.num.Usize.BITS.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Usize.BITS, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq,
        UScalar.max_USize_eq, h]
  step with UScalar.cast_inBounds_spec .Usize core.num.Usize.BITS bitsFit as ⟨bits, hbits⟩
  step with Usize.div_spec bits (y := 8#usize) (by decide) as ⟨bytes, hbytes⟩
  have bytesEq : bytes.val = System.Platform.numBits / 8 := by
    simpa only [hbits, UScalarTy.Usize_numBits_eq] using hbytes
  have blockFits : (16#usize).val * bytes.val ≤ Usize.max := by
    rw [bytesEq]
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with Usize.mul_spec (x := 16#usize) (y := bytes) blockFits as ⟨block, hblock⟩
  have blockEq : block.val = 16 * (System.Platform.numBits / 8) := by rw [hblock, bytesEq]
  have blockPositive : block.val ≠ 0 := by rw [blockEq]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
  step with Usize.div_spec signedMax (y := block) blockPositive as ⟨slots, hslots⟩
  have signedEq : signedMax.val = core.num.Isize.MAX.val.toNat := by
    simpa only [Int.toNat_natCast, core.num.Isize.MAX, IScalar.ofInt_val_eq] using congrArg Int.toNat hsigned
  rw [hslots, signedEq, blockEq, maxCells]

def DecisionAt (nm : Option Nat → Sym) (program : macro_tree.Program) (input : Slice macro_tree.Input)
    (machine : tree_automata.Machine) (checked : TreeAutomataNative.Valid machine)
    (initial : Slice Usize) (limits : macro_tree.Limits) (decision : macro_tree.Decision) : Prop :=
  ProgramAt program ∧ initial.val.length = program.parameters.val ∧ BoundedStates machine.accepting.val.length initial.val ∧
    decision.work.val ≤ limits.fuel.val ∧ machine.accepting.val[decision.output_state.val]? = some decision.accepted ∧
      ∃ layout ordinal rows final,
        LayoutAt program.parameters.val program.states.val machine.accepting.val.length limits.cells.val layout ∧
        ordinal = Valuation.rank machine.accepting.val.length (initial.val.map UScalar.val) ∧
        input.val.length * layout.summary.val ≤ limits.cells.val ∧ rows.val.length = input.val.length ∧
        ComputedAt (nm := nm) layout machine checked program input rows ∧ rows.val.getLast? = some final ∧
        final.val[program.start.val * layout.valuations.val + ordinal]? = some decision.output_state

def OutcomeAt (nm : Option Nat → Sym) (program : macro_tree.Program) (input : Slice macro_tree.Input)
    (machine : tree_automata.Machine) (checked : TreeAutomataNative.Valid machine)
    (initial : Slice Usize) (limits : macro_tree.Limits) : macro_tree.Outcome → Prop
  | .Complete decision => DecisionAt nm program input machine checked initial limits decision
  | .InvalidInput | .InvalidRules | .CapacityLimit => True

private theorem others_spec (nm : Option Nat → Sym) (program : macro_tree.Program) (input : Slice macro_tree.Input)
    (machine : tree_automata.Machine) (checked : TreeAutomataNative.Valid machine)
    (initial : Slice Usize) (limits : macro_tree.Limits) (failure : macro_tree.Failure) :
    macro_tree.Failure.outcome failure ⦃ OutcomeAt nm program input machine checked initial limits ⦄ := by
  cases failure <;> exact (WP.spec_ok _).mpr trivial

/-- A decision describes the actual final state, checked input DAG, and bounded native work. -/
theorem decide_spec {nm : Option Nat → Sym} (hnm : Function.Injective nm) (program : macro_tree.Program)
    (input : Slice macro_tree.Input) (machine : tree_automata.Machine) (checked : TreeAutomataNative.Valid machine)
    (initial : Slice Usize) (limits : macro_tree.Limits) :
    macro_tree.decide program input machine initial limits ⦃ OutcomeAt nm program input machine checked initial limits ⦄ := by
  unfold macro_tree.decide
  step with core.slice.Slice.is_empty_spec input as ⟨empty, hempty⟩
  split
  · exact (WP.spec_ok _).mpr trivial
  · have nonempty : 0 < input.val.length := by scalar_tac
    step with max_cells_spec as ⟨limit, hlimit⟩
    split
    · exact (WP.spec_ok _).mpr trivial
    · have cap : limits.cells.val < Usize.max := by
        have hmax := max_cells_lt
        scalar_tac
      step with layout_spec program.parameters program.states machine.accepting.len limits.cells limits.fuel cap
        as ⟨out, fuel, hFuel, hLayout⟩
      cases out with
      | none => exact (WP.spec_ok _).mpr trivial
      | some layout =>
        have hLayout : LayoutAt program.parameters.val program.states.val machine.accepting.val.length limits.cells.val layout := by
          simpa only [Slice.len_val] using (hLayout layout rfl).1
        have hsize := hLayout.summary_positive
        step with Usize.div_spec limits.cells (y := layout.summary) hsize.ne' as ⟨capacity, hcapacity⟩
        split
        · exact (WP.spec_ok _).mpr trivial
        · have capFit : input.val.length ≤ limits.cells.val / layout.summary.val := by scalar_tac
          have cellsFit := (Nat.le_div_iff_mul_le hsize).mp capFit
          step with check_program_spec program limits.cells fuel as ⟨failed, fuel1, hFuel1, hProgram⟩
          cases failed with
          | some reason => exact others_spec nm program input machine checked initial limits reason
          | none =>
            have checkedProgram := hProgram rfl
            step with initial_rank_spec layout hLayout initial fuel1 as ⟨ranked, fuel2, hFuel2, hRank⟩
            cases ranked with
            | Err reason => exact others_spec nm program input machine checked initial limits reason
            | Ok ordinal =>
              obtain ⟨initialLen, initialStates, ordinalEq, ordinalBound, _⟩ := hRank
              step with compute_spec hnm layout hLayout machine checked rfl program checkedProgram rfl rfl input fuel2
                as ⟨computed, fuel3, hFuel3, hComputed⟩
              cases computed with
              | Err reason => exact others_spec nm program input machine checked initial limits reason
              | Ok previous =>
                obtain ⟨count, checkedRows⟩ := hComputed
                step with Usize.sub_spec (x := previous.len) (y := 1#usize) (by scalar_tac) as ⟨last, hlast⟩
                have lastBound : last.val < previous.val.length := by scalar_tac
                step with Vec.index_usize_spec previous last lastBound as ⟨row, hrow⟩
                have rowMem : row ∈ previous.val := hrow ▸ List.getElem_mem lastBound
                obtain ⟨rowLength, rowStates⟩ := checkedRows.bounds layout machine checked program row rowMem
                have start := checkedProgram.1
                have valBound : program.start.val * layout.valuations.val + ordinal.val < layout.summary.val := by
                  rw [hLayout.summary_length]
                  have hs : (program.start.val + 1) * layout.valuations.val ≤ program.states.val * layout.valuations.val :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hs
                  omega
                have mulFits : program.start.val * layout.valuations.val ≤ Usize.max := by scalar_tac
                step with Usize.mul_spec (x := program.start) (y := layout.valuations) mulFits as ⟨offset, hoffset⟩
                step with Usize.add_spec (x := offset) (y := ordinal) (by scalar_tac) as ⟨index, hindex⟩
                have indexEq : index.val = program.start.val * layout.valuations.val + ordinal.val := by rw [hindex, hoffset]
                have inRow : index.val < row.val.length := by rw [indexEq, rowLength]; exact valBound
                step with Vec.index_usize_spec row index inRow as ⟨state, hstate⟩
                have hs : state.val < machine.accepting.val.length := rowStates _ (hstate ▸ List.getElem_mem inRow)
                step with Slice.index_usize_spec machine.accepting state hs as ⟨accept, haccept⟩
                have fuelBound := hFuel3.trans (hFuel2.trans (hFuel1.trans hFuel))
                step with Usize.sub_spec (x := limits.fuel) (y := fuel3) fuelBound as ⟨work, hwork⟩
                have workBound : work.val ≤ limits.fuel.val := by scalar_tac
                have lastIndex : last.val = previous.val.length - 1 := by scalar_tac
                refine ⟨checkedProgram, initialLen, initialStates, workBound, ?_, layout, ordinal.val, previous, row,
                  hLayout, ordinalEq, cellsFit, count, checkedRows, ?_, ?_⟩
                · rw [haccept, List.getElem?_eq_getElem hs]
                · rw [List.getLast?_eq_getElem?, ← lastIndex, hrow, List.getElem?_eq_getElem lastBound]
                · rw [← indexEq, hstate, List.getElem?_eq_getElem inRow]

end RwLogVerified.MacroTree
