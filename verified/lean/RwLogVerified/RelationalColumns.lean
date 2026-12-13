import RwlogRelational.Funs

/-! Ordered reads and writes of the concrete join frontier. -/
namespace RwLogVerified.RelationalColumns

open Aeneas Aeneas.Std Result ControlFlow rwlog_relational
open alloc.vec (Vec)

/-- Projection preserves the order and multiplicity of the requested addresses. -/
theorem gather_spec (ids values : Slice Usize)
    (inBounds : ∀ id ∈ ids.val, id.val < values.val.length) :
    join.gather ids values ⦃ row => row.val = ids.val.map (fun id => values.val[id.val]!) ⦄ := by
  unfold join.gather join.gather_loop
  apply loop.spec_decr_nat
    (fun (state : Vec Usize × Usize) => ids.val.length - state.2.val)
    (fun state => state.2.val ≤ ids.val.length ∧
      state.1.val = (ids.val.take state.2.val).map (fun id => values.val[id.val]!))
  · rintro ⟨row, cursor⟩ ⟨bounded, projected⟩
    dsimp only at bounded projected ⊢
    simp only [join.gather_loop.body]
    split
    · have inside : cursor.val < ids.val.length := by scalar_tac
      step with Slice.index_usize_spec ids cursor inside as ⟨id, stored⟩
      have readable : id.val < values.val.length := inBounds id (by
        rw [stored]
        exact List.getElem_mem inside)
      step with Slice.index_usize_spec values id readable as ⟨value, loaded⟩
      have room : row.val.length < Usize.max := by
        rw [projected, List.length_map, List.length_take, min_eq_left bounded]
        exact inside.trans_le ids.property
      step with Vec.push_spec row value room as ⟨nextRow, appended⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, advanced⟩
      have nextAt : next.val = cursor.val + 1 := advanced
      have projectedValue : values.val[id.val]! = value := List.getElem!_of_getElem? (by
        rw [List.getElem?_eq_getElem readable, ← loaded])
      refine ⟨by omega, ?_, by omega⟩
      rw [nextAt, appended, projected, List.take_succ_eq_append_getElem inside,
        List.map_append, ← stored, List.map_singleton, projectedValue]
    · have final : cursor.val = ids.val.length := by scalar_tac
      rw [WP.spec_ok]
      simpa only [final, List.take_length] using projected
  · exact ⟨by simp, rfl⟩

/-- Each incident component receives its corresponding value and all other components are preserved. -/
structure ScatterAt (ids values before after : List Usize) : Prop where
  length_eq : after.length = before.length
  selected : ∀ {i : Nat} {id : Usize}, ids[i]? = some id → after[id.val]? = values[i]?
  preserves : ∀ {address : Nat}, (∀ id ∈ ids, id.val ≠ address) → after[address]? = before[address]?

theorem scatter_spec (ids values : Slice Usize) (tips : Vec Usize)
    (inBounds : ∀ id ∈ ids.val, id.val < tips.val.length)
    (enough : ids.val.length ≤ values.val.length) (distinct : ids.val.Nodup) :
    join.scatter ids values tips ⦃ after => ScatterAt ids.val values.val tips.val after.val ⦄ := by
  unfold join.scatter join.scatter_loop
  apply loop.spec_decr_nat
    (fun (state : Vec Usize × Usize) => ids.val.length - state.2.val)
    (fun (current, cursor) => cursor.val ≤ ids.val.length ∧ current.val.length = tips.val.length ∧
      (∀ {j : Nat} {id : Usize}, j < cursor.val → ids.val[j]? = some id → current.val[id.val]? = values.val[j]?) ∧
      ∀ {address : Nat}, (∀ j < cursor.val, ∀ id, ids.val[j]? = some id → id.val ≠ address) →
        current.val[address]? = tips.val[address]?)
  · rintro ⟨current, cursor⟩ ⟨bounded, length, selected, other⟩
    dsimp only at bounded length selected other ⊢
    simp only [join.scatter_loop.body]
    split
    · have inside : cursor.val < ids.val.length := by scalar_tac
      have readable := inside.trans_le enough
      step with Slice.index_usize_spec values cursor readable as ⟨value, loaded⟩
      step with Slice.index_usize_spec ids cursor inside as ⟨id, stored⟩
      have selectedAt : ids.val[cursor.val]? = some id := by
        rw [List.getElem?_eq_getElem inside, ← stored]
      have target : id.val < current.val.length := by
        rw [length]
        exact inBounds id (List.mem_of_getElem? selectedAt)
      step with Vec.index_mut_usize_spec current id target as ⟨_, write, _, updated⟩
      step with Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac) as ⟨next, advanced⟩
      have nextAt : next.val = cursor.val + 1 := advanced
      refine ⟨by omega, ?_, ?_, ?_, by omega⟩
      · rw [updated, Vec.set_val_eq, List.length_set, length]
      · intro j otherId before found
        rw [updated, Vec.set_val_eq]
        by_cases now : j = cursor.val
        · subst j
          obtain rfl := Option.some.inj (selectedAt.symm.trans found)
          rw [List.getElem?_set_self target, List.getElem?_eq_getElem readable, ← loaded]
        · have earlier : j < cursor.val := by omega
          have unequal : id.val ≠ otherId.val := by
            intro same
            have sameId := UScalar.eq_of_val_eq same
            subst otherId
            have sameIndex := distinct.eq_of_getElem?_eq inside (selectedAt.trans found.symm)
            omega
          rw [List.getElem?_set_ne unequal]
          exact selected earlier found
      · intro address absent
        rw [updated, Vec.set_val_eq, List.getElem?_set_ne (absent _ (by omega) id selectedAt)]
        exact other (fun j earlier id read => absent j (by omega) id read)
    · have final : cursor.val = ids.val.length := by scalar_tac
      rw [WP.spec_ok]
      refine ⟨length, ?_, ?_⟩
      · intro j id read
        apply selected _ read
        rw [final]
        exact (List.getElem?_eq_some_iff.mp read).1
      · intro address absent
        exact other (fun _ _ id read => absent id (List.mem_of_getElem? read))
  · exact ⟨by simp, rfl, by simp, fun _ => rfl⟩

end RwLogVerified.RelationalColumns
