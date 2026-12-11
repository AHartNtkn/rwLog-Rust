import RwLogVerified.SynthesisStep.Model

open Aeneas Aeneas.Std Result ControlFlow rwlog_core alloc.vec

namespace RwLogVerified.SynthesisStep

open RwLogVerified.SynthesisBuckets (Span)
open RwLogVerified.SynthesisIndex (maxCells max_cells_lt)

theorem span_spec (size start width : Usize) :
    synthesis_step.span size start width ⦃ b => b = true ↔ start.val + width.val ≤ size.val ⦄ := by
  unfold synthesis_step.span
  split
  · rw [WP.spec_ok]
    simp only [Bool.false_eq_true, false_iff]
    scalar_tac
  · step with Usize.sub_spec (x := size) (y := start) (by scalar_tac) as ⟨remaining, hr⟩
    scalar_tac

theorem residual (T : Type) (err : Error) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame Error) (.Err err) = ok (.Err err) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

def ValuesCheck (before after : Vec U128) (limit : Usize) (expected : List Nat)
    (out : core.result.Result Unit Error) : Prop :=
  after.val.length ≤ limit.val ∧
  match out with
  | .Ok _ => ∃ added, after.val = before.val ++ added ∧ added.map (fun a => a.val) = expected
  | .Err e => e = .ValueLimit ∨ e = .ValueOverflow

private theorem sum_loop_spec (input : Slice U128) (left right width : Usize)
    (output : Vec U128) (limit : Usize)
    (hl : Span input.val left.val width.val) (hr : Span input.val right.val width.val)
    (hout : output.val.length ≤ limit.val) (hcap : limit.val ≤ maxCells) :
    synthesis_step.sum_values_loop input left right width output limit 0#usize ⦃ out after =>
      ValuesCheck output after limit (sumVector input.val left.val right.val width.val) out ⦄ := by
  have hmax := hcap.trans_lt max_cells_lt
  have hspanL := hl
  have hspanR := hr
  unfold Span at hspanL hspanR
  let expected := sumVector input.val left.val right.val width.val
  have hlen : expected.length = width.val := sumVector_length _ _ _ _ hl hr
  unfold synthesis_step.sum_values_loop
  apply loop.spec_decr_nat (fun (s : Vec U128 × Usize) => width.val - s.2.val)
    (fun s => s.1.val.length ≤ limit.val ∧ s.2.val ≤ width.val ∧
      ∃ added, s.1.val = output.val ++ added ∧
        added.map (fun a => a.val) = expected.take s.2.val)
  · rintro ⟨buffer, position⟩ ⟨hbound, hpos, added, hbuffer, hadded⟩
    unfold synthesis_step.sum_values_loop.body
    dsimp only at hbound hpos hbuffer hadded ⊢
    split
    · rename_i hlt
      have hi : position.val < width.val := by scalar_tac
      split
      · rw [WP.spec_ok]
        exact ⟨hbound, Or.inl rfl⟩
      · rename_i hroom
        have hpush : buffer.val.length < Usize.max := by omega
        step with Usize.add_spec (x := left) (y := position) (by scalar_tac) as ⟨li, hli⟩
        have hil : li.val < input.val.length := by scalar_tac
        step with Slice.index_usize_spec input li hil as ⟨a, ha⟩
        step with Usize.add_spec (x := right) (y := position) (by scalar_tac) as ⟨ri, hri⟩
        have hir : ri.val < input.val.length := by scalar_tac
        step with Slice.index_usize_spec input ri hir as ⟨b, hb⟩
        have hword : core.num.U128.MAX.val = U128.max := by rw [U128.max_eq]; decide
        step with U128.sub_spec (x := core.num.U128.MAX) (y := a) (by scalar_tac)
          as ⟨headroom, hh⟩
        split
        · rw [WP.spec_ok]
          exact ⟨hbound, Or.inr rfl⟩
        · rename_i hsafe
          step with U128.add_spec (x := a) (y := b) (by scalar_tac) as ⟨total, htotal⟩
          step with Vec.push_spec buffer total hpush as ⟨pushed, hpushed⟩
          step with Usize.add_spec (x := position) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
          have hn : next.val = position.val + 1 := by scalar_tac
          have hbnd : pushed.val.length ≤ limit.val := by
            rw [hpushed]
            simp only [List.length_append, List.length_singleton]
            scalar_tac
          have hnextBound : next.val ≤ width.val := by omega
          have hdecr : width.val - next.val < width.val - position.val := by omega
          refine ⟨hbnd, hnextBound, ⟨added ++ [total], ?_, ?_⟩, hdecr⟩
          · rw [hpushed, hbuffer, List.append_assoc]
          · rw [List.map_append, hadded, hn, List.take_succ_eq_append_getElem (by omega : position.val < expected.length)]
            have hva : input.val[left.val + position.val]? = some a := by
              rw [← hli, List.getElem?_eq_getElem hil, ha]
            have hvb : input.val[right.val + position.val]? = some b := by
              rw [← hri, List.getElem?_eq_getElem hir, hb]
            have hs := sumVector_at hi hva hvb
            change expected[position.val]? = _ at hs
            rw [List.getElem?_eq_getElem (by omega : position.val < expected.length)] at hs
            rw [List.map_singleton, htotal, Option.some.inj hs]
    · rename_i hn
      have hdone : position.val = expected.length := by scalar_tac
      rw [hdone, List.take_length] at hadded
      rw [WP.spec_ok]
      exact ⟨hbound, added, hbuffer, hadded⟩
  · exact ⟨hout, by simp, [], by simp, by simp⟩

theorem sum_values_spec (input : Slice U128) (left right width : Usize) (output : Vec U128)
    (limit : Usize) (hl : Span input.val left.val width.val) (hr : Span input.val right.val width.val)
    (hout : output.val.length ≤ limit.val) (hcap : limit.val ≤ maxCells) :
    synthesis_step.sum_values input left right width output limit ⦃ out after =>
      ValuesCheck output after limit (sumVector input.val left.val right.val width.val) out ⦄ := by
  unfold synthesis_step.sum_values
  step with span_spec input.len left width as ⟨leftValid, hleft⟩
  have hleftTrue : leftValid = true := hleft.mpr (by exact hl)
  rw [hleftTrue]
  simp only [ite_true]
  step with span_spec input.len right width as ⟨rightValid, hright⟩
  have hrightTrue : rightValid = true := hright.mpr (by exact hr)
  rw [hrightTrue]
  simp only [ite_true]
  exact sum_loop_spec input left right width output limit hl hr hout hcap

end RwLogVerified.SynthesisStep
