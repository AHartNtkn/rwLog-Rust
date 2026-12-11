import RwlogSorts.Funs
import RwLogVerified.RuntimeRegistry

namespace RwLogVerified.Runtime.Sorts.Grouping

open Aeneas Aeneas.Std Result rwlog_sorts
open alloc.vec (Vec)

structure IndexLaws {I : Type} (storage : grouping.GroupIndex I)
    (view : I → Usize → Option Usize) : Prop where
  find : ∀ index slot, storage.find index slot ⦃ found => found = view index slot ⦄
  reserve_index : ∀ index, storage.reserve_index index ⦃ reserved => view reserved.2 = view index ⦄
  reserve_group : ∀ groups, storage.reserve_group groups ⦃ reserved => reserved.2 = groups ⦄
  reserve_column : ∀ columns, storage.reserve_column columns ⦃ reserved => reserved.2 = columns ⦄
  insert : ∀ index slot group, storage.insert index slot group ⦃ updated =>
    view updated slot = some group ∧ ∀ other, other ≠ slot → view updated other = view index other ⦄

def RecordAt {I : Type} (view : I → Usize → Option Usize) (groups : Vec grouping.Group) (index : I)
    (slot column : Usize) (out : core.result.Result Unit grouping.GroupingError × Vec grouping.Group × I) : Prop :=
  match out.1 with
  | .Err _ => out.2.1.val = groups.val ∧ view out.2.2 = view index
  | .Ok () =>
    match view index slot with
    | none => ∃ inserted,
      inserted.slot = slot ∧ inserted.columns.val = [column] ∧ out.2.1.val = groups.val ++ [inserted] ∧
      view out.2.2 slot = some groups.len ∧ ∀ other, other ≠ slot → view out.2.2 other = view index other
    | some loc => ∃ previous updated,
      groups.val[loc.val]? = some previous ∧ previous.slot = slot ∧ updated.slot = slot ∧
      updated.columns.val = previous.columns.val ++ [column] ∧
      out.2.1.val = groups.val.set loc.val updated ∧ view out.2.2 = view index

private theorem room {α : Type} (rows : Vec α)
    (notMax : rows.len ≠ core.num.Usize.MAX) : rows.val.length < Usize.max := by
  have unequal : rows.len.val ≠ core.num.Usize.MAX.val :=
    fun equal => notMax (UScalar.val_eq_imp _ _ equal)
  scalar_tac

/-- The live projection accumulates occurrences by slot with stable addresses.
On failure the represented column lists and slot mapping are unchanged. -/
theorem record_spec {I : Type} (storage : grouping.GroupIndex I) (view : I → Usize → Option Usize)
    (laws : IndexLaws storage view) (groups : Vec grouping.Group) (index : I) (slot column : Usize) :
    grouping.record storage groups index slot column ⦃ result =>
      RecordAt view groups index slot column result ⦄ := by
  unfold grouping.record
  refine WP.spec_bind (laws.find index slot) ?_
  intro found read
  cases found with
  | none =>
    simp only
    split
    · exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
    · rename_i available
      refine WP.spec_bind (laws.reserve_group groups) ?_
      rintro ⟨groupSpace, reservedGroups⟩ sameGroups
      change reservedGroups = groups at sameGroups
      subst reservedGroups
      change (if groupSpace = true then _ else _) ⦃ result => RecordAt view groups index slot column result ⦄
      split
      · refine WP.spec_bind (laws.reserve_index index) ?_
        rintro ⟨indexSpace, reservedIndex⟩ sameIndex
        change view reservedIndex = view index at sameIndex
        change (if indexSpace = true then _ else _) ⦃ result => RecordAt view groups index slot column result ⦄
        split
        · refine WP.spec_bind (laws.reserve_column (Vec.new Usize)) ?_
          rintro ⟨columnSpace, columns⟩ empty
          change columns = Vec.new Usize at empty
          subst columns
          change (if columnSpace = true then _ else _) ⦃ result => RecordAt view groups index slot column result ⦄
          split
          · have emptyRoom : (Vec.new Usize).val.length < Usize.max := by
              change 0 < Usize.max
              scalar_tac
            step with Vec.push_spec (Vec.new Usize) column emptyRoom as ⟨clauses, single⟩
            step with Vec.push_spec groups ⟨slot, clauses⟩ (room groups available) as ⟨updated, appended⟩
            step with laws.insert reservedIndex slot groups.len as ⟨bySlot, registered, previous⟩
            rw [RecordAt, ← read]
            exact ⟨⟨slot, clauses⟩, rfl, single, appended, registered, fun other neq =>
              (previous other neq).trans (congrFun sameIndex other)⟩
          · exact (WP.spec_ok _).mpr ⟨rfl, sameIndex⟩
        · exact (WP.spec_ok _).mpr ⟨rfl, sameIndex⟩
      · exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  | some place =>
    simp only
    split
    · exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
    · have inside : place.val < groups.val.length := by scalar_tac
      step with Vec.index_mut_usize_spec groups place inside as ⟨stored, put, current, puts⟩
      have foundGroup : groups.val[place.val]? = some stored :=
        List.getElem?_eq_some_iff.mpr ⟨inside, current.symm⟩
      have noWrite : (put stored).val = groups.val := by
        rw [puts, current]
        simpa only [Vec.set_val_eq] using List.set_getElem_self inside
      split
      · exact (WP.spec_ok _).mpr ⟨noWrite, rfl⟩
      · rename_i sameSlot
        have slotEq : stored.slot = slot := UScalar.val_eq_imp _ _ (by simpa using sameSlot)
        split
        · exact (WP.spec_ok _).mpr ⟨noWrite, rfl⟩
        · rename_i available
          refine WP.spec_bind (laws.reserve_column stored.columns) ?_
          rintro ⟨columnSpace, reserved⟩ unchanged
          change reserved = stored.columns at unchanged
          subst reserved
          change (if columnSpace = true then _ else _) ⦃ result => RecordAt view groups index slot column result ⦄
          split
          · step with Vec.push_spec stored.columns column (room stored.columns available) as ⟨clauses, appended⟩
            rw [RecordAt, ← read]
            refine ⟨stored, { stored with columns := clauses }, foundGroup, slotEq, slotEq, appended, ?_, rfl⟩
            rw [puts, Vec.set_val_eq]
          · exact (WP.spec_ok _).mpr ⟨noWrite, rfl⟩

open RuntimeRegistry (At append_directory)

theorem record_indexed_spec {I : Type} (storage : grouping.GroupIndex I) (view : I → Usize → Option Usize)
    (laws : IndexLaws storage view) (groups : Vec grouping.Group) (index : I) (slot column : Usize)
    (indexed : At (view index) (groups.val.map grouping.Group.slot)) :
    grouping.record storage groups index slot column ⦃ result =>
      At (view result.2.2) (result.2.1.val.map grouping.Group.slot) ⦄ := by
  apply WP.spec_mono (record_spec storage view laws groups index slot column)
  rintro ⟨result, updated, directory⟩ checked
  change At (view directory) (updated.val.map grouping.Group.slot)
  cases result with
  | Err _ =>
    obtain ⟨sameGroups, sameIndex⟩ := checked
    change updated.val = groups.val at sameGroups
    change view directory = view index at sameIndex
    rw [sameGroups, sameIndex]
    exact indexed
  | Ok accepted =>
    cases accepted
    cases prior : view index slot with
    | none =>
      unfold RecordAt at checked
      simp only [prior] at checked
      obtain ⟨inserted, key, _, appended, mapped, keeps⟩ := checked
      change updated.val = groups.val ++ [inserted] at appended
      rw [appended, List.map_append, List.map_singleton, key]
      exact append_directory indexed prior mapped (by simp) keeps
    | some place =>
      unfold RecordAt at checked
      simp only [prior] at checked
      obtain ⟨old, new, read, oldKey, newKey, _, written, sameIndex⟩ := checked
      change updated.val = groups.val.set place.val new at written
      change view directory = view index at sameIndex
      have inside := (List.getElem?_eq_some_iff.mp read).1
      have mappedInside : place.val < (groups.val.map grouping.Group.slot).length := by simpa using inside
      have mappedRead : (groups.val.map grouping.Group.slot)[place.val] = old.slot := by
        rw [List.getElem_map, (List.getElem?_eq_some_iff.mp read).2]
      rw [sameIndex, written, List.map_set, newKey, ← oldKey, ← mappedRead, List.set_getElem_self mappedInside]
      exact indexed

def columnsAt (view : Usize → Option Usize) (groups : List grouping.Group) (slot : Usize) : List Usize :=
  ((view slot).bind fun place => groups[place.val]?).map grouping.Group.columns |>.map Vec.val |>.getD []

/-- At a successful scan step exactly one occurrence joins the column
list of its hidden slot. Other slots still denote their prior lists. -/
theorem record_columns_spec {I : Type} (storage : grouping.GroupIndex I) (view : I → Usize → Option Usize)
    (laws : IndexLaws storage view) (groups : Vec grouping.Group) (index : I) (slot column : Usize)
    (indexed : At (view index) (groups.val.map grouping.Group.slot)) :
    grouping.record storage groups index slot column ⦃ result => result.1 = .Ok () →
      ∀ requested, columnsAt (view result.2.2) result.2.1.val requested =
        columnsAt (view index) groups.val requested ++ if requested = slot then [column] else [] ⦄ := by
  apply WP.spec_mono (record_spec storage view laws groups index slot column)
  rintro ⟨result, updated, directory⟩ checked success requested
  change result = .Ok () at success
  subst result
  change columnsAt (view directory) updated.val requested =
    columnsAt (view index) groups.val requested ++ if requested = slot then [column] else []
  unfold RecordAt at checked
  cases prior : view index slot with
  | none =>
    simp only [prior] at checked
    obtain ⟨inserted, _, singleton, appended, mapped, keeps⟩ := checked
    change updated.val = groups.val ++ [inserted] at appended
    by_cases same : requested = slot
    · subst requested
      simp only [appended, columnsAt, mapped, prior, Option.bind_some, Option.bind_none, Option.map_none,
        Option.getD_none, ite_true, List.nil_append]
      rw [List.getElem?_append_right (by simp)]
      simp [singleton]
    · simp only [appended, columnsAt, keeps requested same, ite_eq_right same, List.append_nil]
      cases found : view index requested with
      | none => rfl
      | some place =>
        have recorded := (indexed requested place).mp found
        have inside : place.val < groups.val.length := by
          simpa using (List.getElem?_eq_some_iff.mp recorded).1
        simp [List.getElem?_append_left inside]
  | some place =>
    simp only [prior] at checked
    obtain ⟨old, new, read, _, _, columns, written, sameIndex⟩ := checked
    change updated.val = groups.val.set place.val new at written
    change view directory = view index at sameIndex
    by_cases same : requested = slot
    · subst requested
      have inside := (List.getElem?_eq_some_iff.mp read).1
      simp [columnsAt, sameIndex, written, prior, List.getElem?_set_self inside, read, columns]
    · simp only [sameIndex, written, columnsAt, ite_eq_right same, List.append_nil]
      cases found : view index requested with
      | none => rfl
      | some otherPlace =>
        have distinct : place.val ≠ otherPlace.val := by
          intro sameAddress
          have equivalent := UScalar.val_eq_imp _ _ sameAddress
          subst otherPlace
          have oldSlot := (indexed slot place).mp prior
          have otherSlot := (indexed requested place).mp found
          exact same (Option.some.inj (otherSlot.symm.trans oldSlot))
        simp [List.getElem?_set_ne distinct]

end RwLogVerified.Runtime.Sorts.Grouping
