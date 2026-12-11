import RwLogAnswers.Model

/-! Exact projection for conjunctions of unary sort guards. -/

namespace RwLogAnswers.SortProjection

open RwLog

abbrev Guard := Nat × Name

def term (guard : Guard) : Pat :=
  .app (.sym guard.2) (.var guard.1)

theorem constraints_exact (sorts : Sorts) (guards : List Guard) (witness : Assignment) :
    ConstraintsAt sorts (guards.map term) witness ↔
      ∀ guard ∈ guards, sorts.Mem guard.2 (witness guard.1) := by
  constructor
  · intro holds guard member
    exact holds (term guard) (List.mem_map.mpr ⟨guard, member, rfl⟩)
  · intro holds constraint member
    obtain ⟨guard, present, rfl⟩ := List.mem_map.mp member
    exact holds guard present

def visible (guard : Guard) (width : Nat) : Bool :=
  decide (guard.1 < width)

/-- A choice of a witness for each hidden variable extends any visible
assignment. All sort guards on one variable must hold of the same witness. -/
theorem project_exact (sorts : Sorts) (width : Nat) (columns : List Column) (guards : List Guard)
    (external : Assignment)
    (columnVars : ∀ column ∈ columns, ∀ slot ∈ column.2.vars, slot < width)
    (witnesses : ∀ slot, width ≤ slot → ∃ value : GTerm,
      ∀ name, (slot, name) ∈ guards → sorts.Mem name value) :
    (⟨columns, (guards.filter (fun guard => visible guard width)).map term⟩ : Row).Valid sorts external ↔
      (⟨columns, guards.map term⟩ : Row).Valid sorts external := by
  constructor
  · rintro ⟨witness, agrees, visibleGuards⟩
    classical
    let full : Assignment := fun slot =>
      if hidden : width ≤ slot then Classical.choose (witnesses slot hidden) else witness slot
    refine ⟨full, ?_, (constraints_exact sorts guards full).mpr ?_⟩
    · intro column present
      have keep : ∀ slot ∈ column.2.vars, full slot = witness slot := by
        intro slot member
        exact dite_eq_right (Nat.not_le_of_lt (columnVars column present slot member))
      exact (Term.bind_congr keep).trans (agrees column present)
    · rintro ⟨slot, name⟩ member
      by_cases hidden : width ≤ slot
      · have matchesHidden := Classical.choose_spec (witnesses slot hidden) name member
        simpa only [full, dite_eq_left hidden] using matchesHidden
      · have memberVisible : (slot, name) ∈ guards.filter (fun guard => visible guard width) := by
          exact List.mem_filter.mpr ⟨member, by simp [visible, Nat.lt_of_not_ge hidden]⟩
        have matchesVisible := (constraints_exact _ _ _).mp visibleGuards _ memberVisible
        simpa only [full, dite_eq_right hidden] using matchesVisible
  · rintro ⟨witness, agrees, allGuards⟩
    refine ⟨witness, agrees, (constraints_exact _ _ _).mpr ?_⟩
    intro guard member
    exact (constraints_exact _ _ _).mp allGuards guard (List.mem_of_mem_filter member)

theorem empty_group_refutes (sorts : Sorts) (columns : List Column) (guards : List Guard)
    (external : Assignment) (slot : Nat)
    (empty : ¬ ∃ value : GTerm, ∀ name, (slot, name) ∈ guards → sorts.Mem name value) :
    ¬ (⟨columns, guards.map term⟩ : Row).Valid sorts external := by
  rintro ⟨witness, _, constraints⟩
  exact empty ⟨witness slot, fun name member =>
    (constraints_exact _ _ _).mp constraints (slot, name) member⟩

end RwLogAnswers.SortProjection
