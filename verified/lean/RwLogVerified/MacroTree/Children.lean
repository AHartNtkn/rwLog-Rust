import RwlogCore.Funs

/-! Postorder validation for packed ranked inputs. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core

namespace RwLogVerified.MacroTree

private structure CheckedPrefix (children : Slice Usize) (earlier index : Usize) : Prop where
  length : index.val ≤ children.val.length
  accepted : ∀ i : Nat, (before : i < index.val) →
    (children.val[i]'(before.trans_le length)).val < earlier.val

private theorem proper_children_loop_spec (children : Slice Usize) (earlier index : Usize)
    (h : CheckedPrefix children earlier index) : macro_tree.proper_children_loop children earlier index ⦃ final =>
      CheckedPrefix children earlier final ∧
        (∀ still : final.val < children.val.length, earlier.val ≤ (children.val[final.val]'still).val) ⦄ := by
  unfold macro_tree.proper_children_loop
  apply loop.spec_decr_nat (fun i : Usize => children.val.length - i.val) (CheckedPrefix children earlier)
  · intro current hc
    unfold macro_tree.proper_children_loop.body
    dsimp only
    split
    · have bound : current.val < children.val.length := by scalar_tac
      step with Slice.index_usize_spec children current bound as ⟨child, hchild⟩
      split
      · rw [WP.spec_ok]
        refine ⟨hc, fun _ => ?_⟩
        rw [← hchild]
        scalar_tac
      · have below : child.val < earlier.val := by scalar_tac
        step with Usize.add_spec (x := current) (y := 1#usize) (by scalar_tac) as ⟨next, hnext⟩
        have eq : next.val = current.val + 1 := by scalar_tac
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro i hi
        rcases Nat.lt_or_eq_of_le (show i ≤ current.val by omega) with hleft | rfl
        · exact hc.accepted i hleft
        · simpa only [hchild] using below
    · rw [WP.spec_ok]
      refine ⟨hc, fun still => ?_⟩
      scalar_tac
  · exact h

theorem proper_children_spec (children : Slice Usize) (earlier : Usize) :
    macro_tree.proper_children children earlier ⦃ valid =>
      valid = true ↔ ∀ child ∈ children.val, child.val < earlier.val ⦄ := by
  unfold macro_tree.proper_children
  have initial : CheckedPrefix children earlier 0#usize := by
    refine ⟨by scalar_tac, fun i hi => ?_⟩
    scalar_tac
  step with proper_children_loop_spec children earlier 0#usize initial as ⟨index, hprefix, hstop⟩
  rw [decide_eq_true_eq]
  constructor
  · intro complete child mem
    have length : index.val = children.val.length := by scalar_tac
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
    exact hprefix.accepted i (by omega)
  · intro all
    have length : index.val = children.val.length := by
      have indexBound := hprefix.length
      by_contra less
      have hi : index.val < children.val.length := by omega
      have hb := all _ (List.getElem_mem hi)
      exact (Nat.not_lt_of_ge (hstop hi)) hb
    scalar_tac

end RwLogVerified.MacroTree
