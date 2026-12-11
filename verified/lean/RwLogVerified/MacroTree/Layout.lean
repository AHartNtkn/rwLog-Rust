import RwlogCore.Funs

/-! Checked allocation and valuation dimensions for the native summary tables. -/

open Aeneas Aeneas.Std Result ControlFlow
open rwlog_core alloc.vec

namespace RwLogVerified.MacroTree

theorem spend_spec (fuel cost : Usize) : macro_tree.spend fuel cost ⦃ paid left =>
    (paid = true ↔ cost.val ≤ fuel.val) ∧ left.val = if paid then fuel.val - cost.val else fuel.val ⦄ := by
  unfold macro_tree.spend
  split
  · rename_i hshort
    exact (WP.spec_ok _).mpr ⟨by simp; scalar_tac, rfl⟩
  · rename_i habundant
    have h : cost.val ≤ fuel.val := by scalar_tac
    step with Usize.sub_spec (x := fuel) (y := cost) h as ⟨remaining, hremaining⟩
    exact ⟨by simp [h], hremaining⟩

def PowersAt (base : Nat) (powers : Vec Usize) : Prop :=
  powers.val.map UScalar.val = (List.range powers.val.length).map (fun index => base ^ index)

structure LayoutAt (parameters states width capacity : Nat) (layout : macro_tree.Layout) : Prop where
  parameter_count : layout.powers.val.length = parameters
  powers : PowersAt width layout.powers
  width_eq : layout.width.val = width
  width_pos : 0 < width
  state_pos : 0 < states
  valuation_count : layout.valuations.val = width ^ parameters
  summary_length : layout.summary.val = states * layout.valuations.val
  summary_capacity : layout.summary.val ≤ capacity

theorem LayoutAt.valuation_positive {parameters states width capacity : Nat} {layout : macro_tree.Layout}
    (h : LayoutAt parameters states width capacity layout) : 0 < layout.valuations.val := by
  rw [h.valuation_count]
  exact Nat.pow_pos h.width_pos

theorem LayoutAt.summary_positive {parameters states width capacity : Nat} {layout : macro_tree.Layout}
    (h : LayoutAt parameters states width capacity layout) : 0 < layout.summary.val := by
  rw [h.summary_length]
  exact Nat.mul_pos h.state_pos h.valuation_positive

theorem PowersAt.lookup {base : Nat} {powers : Vec Usize} (h : PowersAt base powers)
    (index : Nat) (bound : index < powers.val.length) : powers.val[index].val = base ^ index := by
  have atIndex := congrArg (fun (entries : List Nat) => entries[index]?) h
  have inRange : index < (List.range powers.val.length).length := by simpa using bound
  simpa [List.getElem?_eq_getElem bound, List.getElem?_eq_getElem inRange] using atIndex

private abbrev BuildState := Usize × Vec Usize × Usize

private structure Building (parameters width budget : Usize) (state : BuildState) : Prop where
  count : state.2.1.val.length ≤ parameters.val
  powers : PowersAt width.val state.2.1
  valuations : state.2.2.val = width.val ^ state.2.1.val.length
  fuel : state.1.val + state.2.1.val.length = budget.val

private theorem layout_loop_spec (parameters width cap budget fuel : Usize) (powers : Vec Usize)
    (valuations : Usize) (hwidth : 0 < width.val) (hcap : cap.val < Usize.max)
    (h : Building parameters width budget (fuel, powers, valuations)) :
    macro_tree.layout_loop parameters width cap fuel powers valuations ⦃ result =>
      Building parameters width budget result ⦄ := by
  unfold macro_tree.layout_loop
  apply loop.spec_decr_nat (fun state : BuildState => parameters.val - state.2.1.val.length)
    (Building parameters width budget)
  · rintro ⟨remaining, prior, count⟩ current
    unfold macro_tree.layout_loop.body
    dsimp only
    split
    · rename_i more
      have countLt : prior.val.length < parameters.val := by scalar_tac
      step with Usize.div_spec cap (y := width) (by omega) as ⟨available, havailable⟩
      split
      · exact (WP.spec_ok _).mpr current
      · rename_i enough
        have hfit : count.val ≤ cap.val / width.val := by scalar_tac
        have productFits : count.val * width.val ≤ cap.val := (Nat.le_div_iff_mul_le hwidth).mp hfit
        step with spend_spec remaining 1#usize as ⟨paid, left, hpaid, hleft⟩
        split
        · have hasRoom : prior.val.length < Usize.max := by scalar_tac
          step with Vec.push_spec prior count hasRoom as ⟨next, hnext⟩
          step with Usize.mul_spec (x := count) (y := width) (productFits.trans hcap.le) as ⟨size, hsize⟩
          have nextSize : next.val.length = prior.val.length + 1 := by simp [hnext]
          have spent : left.val + 1 = remaining.val := by scalar_tac
          refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
          · change next.val.length ≤ parameters.val
            omega
          · change PowersAt width.val next
            unfold PowersAt
            have priorMap : PowersAt width.val prior := current.powers
            have countEq : count.val = width.val ^ prior.val.length := current.valuations
            calc
              _ = prior.val.map UScalar.val ++ [width.val ^ prior.val.length] := by
                rw [hnext, List.map_append, List.map_singleton, countEq]
              _ = _ := by
                rw [nextSize, List.range_succ, List.map_append, List.map_singleton, priorMap]
          · change size.val = width.val ^ next.val.length
            have countEq : count.val = width.val ^ prior.val.length := current.valuations
            rw [hsize, countEq, nextSize, Nat.pow_succ]
          · have h : remaining.val + prior.val.length = budget.val := current.fuel
            change left.val + next.val.length = budget.val
            omega
          · omega
        · have unchanged : left.val = remaining.val := by simp_all
          rw [WP.spec_ok]
          exact ⟨current.count, current.powers, current.valuations, by simpa [unchanged] using current.fuel⟩
    · exact (WP.spec_ok _).mpr current
  · exact h

theorem layout_spec (parameters states width cap fuel : Usize) (hcap : cap.val < Usize.max) :
    macro_tree.layout parameters states width cap fuel ⦃ result remaining =>
      remaining.val ≤ fuel.val ∧ (∀ found, result = some found →
        LayoutAt parameters.val states.val width.val cap.val found ∧ remaining.val + parameters.val = fuel.val) ⦄ := by
  unfold macro_tree.layout
  split
  · simp
  · split
    · simp
    · rename_i hstates
      split
      · simp
      · split
        · simp
        · rename_i hwidth
          have wpos : 0 < width.val := by scalar_tac
          have spos : 0 < states.val := by scalar_tac
          have initial : Building parameters width fuel (fuel, Vec.new Usize, 1#usize) := by
            constructor <;> simp [PowersAt]
          step with layout_loop_spec parameters width cap fuel fuel (Vec.new Usize) 1#usize wpos hcap initial
            as ⟨remaining, powers, valuations, checked⟩
          have spent : remaining.val + powers.val.length = fuel.val := checked.fuel
          have fuelLe : remaining.val ≤ fuel.val := by omega
          split
          · exact (WP.spec_ok _).mpr ⟨fuelLe, by simp⟩
          · rename_i complete
            have powerCount : powers.val.length = parameters.val := by scalar_tac
            step with Usize.div_spec cap (y := states) (by omega) as ⟨available, havailable⟩
            split
            · exact (WP.spec_ok _).mpr ⟨fuelLe, by simp⟩
            · have hFit : valuations.val ≤ cap.val / states.val := by scalar_tac
              have hCells : states.val * valuations.val ≤ cap.val := by
                rw [Nat.mul_comm]
                exact (Nat.le_div_iff_mul_le spos).mp hFit
              step with Usize.mul_spec (x := states) (y := valuations) (hCells.trans hcap.le) as ⟨size, hsize⟩
              refine ⟨fuelLe, ?_⟩
              intro found hf
              cases hf
              have sizeLe : size.val ≤ cap.val := by rw [hsize]; exact hCells
              refine ⟨⟨powerCount, checked.powers, rfl, wpos, spos, ?_, hsize, sizeLe⟩, by omega⟩
              simpa only [powerCount] using checked.valuations

end RwLogVerified.MacroTree
