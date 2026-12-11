import RwLogVerified.SynthesisIndex.Build

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisIndex

open RwLog.Optimized.SynthesisIndex (Index)

def maxCells : Nat := core.num.Isize.MAX.val.toNat / 128

theorem max_cells_spec : synthesis_index.MAX_CELLS ⦃ n => n.val = maxCells ⦄ := by
  unfold synthesis_index.MAX_CELLS
  have hi : 0 ≤ core.num.Isize.MAX.val ∧ core.num.Isize.MAX.val ≤ UScalar.max .Usize := by
    rcases System.Platform.numBits_eq with h | h <;>
      norm_num [core.num.Isize.MAX, UScalar.max_USize_eq, Isize.max, Isize.numBits,
        IScalarTy.Isize_numBits_eq, Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]
  step with IScalar.hcast_inBounds_spec .Usize core.num.Isize.MAX hi as ⟨cap, hcap⟩
  step with Usize.div_spec cap (y := 128#usize) (by decide) as ⟨size, hsize⟩
  have hc : cap.val = core.num.Isize.MAX.val.toNat := by
    simpa [core.num.Isize.MAX] using congrArg Int.toNat hcap
  rw [hsize, hc]
  rfl

theorem max_cells_lt : maxCells < Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    norm_num [maxCells, core.num.Isize.MAX, Isize.max, Isize.numBits, IScalarTy.Isize_numBits_eq,
      Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq, h]

def referenceFrom {slots : Nat} (limit : Nat) (model : List (Index slots)) :
    List Node → Except Error (List (Index slots))
  | [] => .ok model
  | node :: remaining =>
    match bounded limit (describe model node) with
    | .error error => .error error
    | .ok idx => referenceFrom limit (model ++ [idx]) remaining

def Built {slots : Nat} (limit : Nat) (input : List Node)
    (expected : Except Error (List (Index slots))) : core.result.Result synthesis_index.Index Error → Prop
  | .Err err => expected = .error err
  | .Ok index => ∃ model, expected = .ok model ∧ RowsAt limit index.rows.val model ∧
      index.rows.val.map synthesis_index.Row.node = input

private structure Compiling (slots : Usize) (limit : U128) (input : Slice Node)
    (rows : Vec Row) : Prop where
  bound : rows.val.length ≤ input.val.length
  prefixes : rows.val.map synthesis_index.Row.node = input.val.take rows.val.length
  partialModel : ∃ model : List (Index slots.val), RowsAt limit.val rows.val model ∧
    referenceFrom limit.val model (input.val.drop rows.val.length) = referenceFrom limit.val [] input.val

private theorem compile_loop_spec (input : Slice Node) (slots : Usize) (limit : U128)
    (hcap : input.val.length ≤ maxCells) :
    synthesis_index.compile_loop input slots limit (Vec.new Row) ⦃ out =>
      Built (slots := slots.val) limit.val input.val (referenceFrom limit.val [] input.val) out ⦄ := by
  unfold synthesis_index.compile_loop
  apply loop.spec_decr_nat (fun rows => input.val.length - rows.val.length) (Compiling slots limit input)
  · intro rows hold
    obtain ⟨hbound, hprefix, model, hm, hmodel⟩ := hold
    unfold synthesis_index.compile_loop.body
    dsimp only
    split
    · rename_i hlt
      have hi : rows.val.length < input.val.length := by scalar_tac
      step with Slice.index_usize_spec input rows.len (by scalar_tac) as ⟨node, hnode⟩
      have hn : node = input.val[rows.val.length] := by
        simpa [Vec.len] using hnode
      have hsuffix : input.val.drop rows.val.length =
          node :: input.val.drop (rows.val.length + 1) := by
        rw [List.drop_eq_getElem_cons hi, hn]
      have hm' : RowsAt limit.val rows.deref.val model := by
        simpa only [Vec.deref, Vec.val, Slice.from_val] using hm
      step with node_count_spec slots rows.deref model node limit hm' as ⟨checked, hchecked⟩
      rw [hsuffix, referenceFrom] at hmodel
      cases checked with
      | Err error =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, residual, WP.spec_ok]
        change bounded limit.val (describe model node) = .error error at hchecked
        rw [hchecked] at hmodel
        exact hmodel.symm
      | Ok count =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        obtain ⟨idx, hcheck, hcount⟩ := hchecked
        rw [hcheck] at hmodel
        have hvals : describe model node = .ok idx ∧ idx.count ≤ limit.val := by
          unfold bounded at hcheck
          cases hd : describe model node with
          | error err => simp [hd, Except.bind] at hcheck
          | ok logical =>
            by_cases hl : logical.count ≤ limit.val
            · simp [hd, Except.bind, hl] at hcheck
              exact ⟨congrArg Except.ok hcheck, hcheck ▸ hl⟩
            · simp [hd, Except.bind, hl] at hcheck
        have hpush : rows.val.length < Usize.max := hi.trans_le (hcap.trans max_cells_lt.le)
        step with Vec.push_spec rows (⟨node, count⟩ : Row) hpush as ⟨pushed, hpushed⟩
        have hnext : pushed.val.length = rows.val.length + 1 := by simp [hpushed]
        refine ⟨⟨by omega, ?_, model ++ [idx], ?_, ?_⟩, by omega⟩
        · rw [hnext, List.take_succ_eq_append_getElem hi, hpushed, List.map_append, hprefix, hn]
          rfl
        · rw [hpushed]
          exact .snoc hm hvals.1 hcount hvals.2
        · rwa [hnext]
    · rename_i hg
      have he : rows.val.length = input.val.length := by scalar_tac
      rw [he, List.take_length] at hprefix
      rw [he, List.drop_length, referenceFrom] at hmodel
      rw [WP.spec_ok]
      exact ⟨model, hmodel.symm, hm, hprefix⟩
  · exact ⟨by simp, by simp, [], .nil, by simp⟩

/-- The checked native builder preserves the exact row order, source
constructors, environment slots, and finite cardinalities. -/
theorem compile_spec (input : Slice Node) (slots cap : Usize) (countLimit : U128) :
    synthesis_index.compile input slots cap countLimit ⦃ out =>
      Built (slots := slots.val) countLimit.val input.val
        (if input.val.length ≤ cap.val ∧ input.val.length ≤ maxCells then
          referenceFrom countLimit.val [] input.val else .error .NodeLimit) out ⦄ := by
  unfold synthesis_index.compile
  dsimp only
  split
  · rename_i hg
    have hn : ¬(input.val.length ≤ cap.val ∧ input.val.length ≤ maxCells) := by
      intro h
      have := h.1
      scalar_tac
    simp [WP.spec_ok, Built, hn]
  · rename_i hc
    have hcap : input.val.length ≤ cap.val := by scalar_tac
    step with max_cells_spec as ⟨bound, hbound⟩
    split
    · rename_i hg
      have hn : ¬input.val.length ≤ maxCells := by scalar_tac
      simp [WP.spec_ok, Built, hn]
    · rename_i hg
      have hmax : input.val.length ≤ maxCells := by scalar_tac
      simp only [hcap, hmax, and_self, ↓reduceIte]
      exact compile_loop_spec input slots countLimit hmax

end RwLogVerified.SynthesisIndex
