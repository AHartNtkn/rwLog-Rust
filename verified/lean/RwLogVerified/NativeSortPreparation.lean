import RwlogValidation.Funs
import RwLogVerified.Runtime.Guard

open Aeneas Aeneas.Std Result alloc.vec

namespace RwLogVerified.NativeSortPreparation

abbrev Column := rwlog.rwlog_sorts.sort_mutual_automata.DeclarationColumn

/-- An accepting bit is absent from a prepared member column. -/
def emptyColumn (member : Vec Bool) : Bool := decide (true ∉ member.val)

private theorem empty_column_spec (member : Vec Bool) :
    rwlog.rwlog_sorts.guard.column_empty member.deref ⦃ flag => flag = emptyColumn member ⦄ := by
  have same : rwlog.rwlog_sorts.guard.column_empty member.deref =
      _root_.rwlog_sorts.guard.column_empty member.deref := rfl
  rw [same]
  apply WP.spec_mono (Runtime.Guard.column_empty_spec member.deref)
  intro flag exactFlag
  apply Bool.eq_iff_iff.mpr
  rw [exactFlag]
  simp only [emptyColumn, decide_eq_true_eq, Vec.deref, Slice.from_val]
  constructor
  · intro empty present
    obtain ⟨slot, read⟩ := List.getElem?_of_mem present
    exact empty slot (List.getElem?_eq_some_iff.mp read).1 read
  · intro absent slot within read
    exact absent (List.mem_of_getElem? read)

private abbrev ScanState := Slice Column × Vec (Vec Bool) × Vec Bool × Usize

private def MembersAt (original : Slice Column) (state : ScanState) : Prop :=
  let (columns, members, empty, index) := state
  columns.val.length = original.val.length ∧
    members.val.length = index.val ∧
    index.val ≤ columns.val.length ∧
    members.val ++ (columns.val.drop index.val).map (fun column : Column => column.member) = original.val.map (fun column : Column => column.member) ∧
    empty.val = members.val.map emptyColumn

private theorem take_members_loop_spec (columns : Slice Column) :
    rwlog.validation.take_members_loop columns (Vec.new _) (Vec.new _) 0#usize ⦃ out =>
      out.2.1.val = columns.val.map (fun column : Column => column.member) ∧ out.2.2.val = out.2.1.val.map emptyColumn ⦄ := by
  unfold rwlog.validation.take_members_loop
  apply loop.spec_decr_nat (fun state : ScanState => state.1.val.length - state.2.2.2.val)
    (MembersAt columns)
  · rintro ⟨remaining, members, empty, index⟩ ⟨length, counted, bounded, retained, flags⟩
    unfold rwlog.validation.take_members_loop.body
    dsimp only
    split
    · have inside : index.val < remaining.val.length := by scalar_tac
      have memberRoom : members.val.length < Usize.max := by rw [counted]; exact inside.trans_le remaining.property
      have emptyRoom : empty.val.length < Usize.max := by simpa only [flags, List.length_map] using memberRoom
      step with Slice.index_mut_usize_spec remaining index inside as ⟨column, write, read, writes⟩
      step with empty_column_spec column.member as ⟨isEmpty, flag⟩
      step with Vec.push_spec empty isEmpty emptyRoom as ⟨nextEmpty, appendedFlag⟩
      step with Vec.push_spec members column.member memberRoom as ⟨nextMembers, appendedMember⟩
      step with Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac) as ⟨nextIndex, advanced⟩
      have next : nextIndex.val = index.val + 1 := by scalar_tac
      have sameLength : (write { column with member := Vec.new Bool }).val.length =
          remaining.val.length := by simp [writes, Slice.set_val_eq]
      have kept : (write { column with member := Vec.new Bool }).val.drop nextIndex.val =
          remaining.val.drop nextIndex.val := by
        rw [writes, Slice.set_val_eq, List.drop_set_of_lt (by omega)]
      have consumed : remaining.val.drop index.val = column :: remaining.val.drop nextIndex.val := by
        rw [List.drop_eq_getElem_cons inside, ← read, next]
      refine ⟨⟨sameLength.trans length, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [appendedMember, List.length_append, List.length_singleton, counted, next]
      · omega
      · rw [appendedMember, kept, List.append_assoc, List.singleton_append, ← List.map_cons, ← consumed]
        exact retained
      · rw [appendedFlag, appendedMember, List.map_append, List.map_singleton, flags, flag]
      · omega
    · rename_i done
      have atEnd : index.val = remaining.val.length := by scalar_tac
      refine (WP.spec_ok _).mpr ⟨?_, flags⟩
      simpa [atEnd] using retained
  · simp [MembersAt, Vec.new]

/-- The actual startup table retains exactly the checked certificate's
membership columns and stores their exact empty flags in the same order. -/
theorem take_members_spec (columns : Slice Column) :
    rwlog.validation.take_members columns ⦃ out =>
      out.1.1.val = columns.val.map (fun column : Column => column.member) ∧ out.1.2.val = out.1.1.val.map emptyColumn ⦄ := by
  unfold rwlog.validation.take_members
  simp only [Vec.with_capacity]
  apply WP.spec_bind (take_members_loop_spec columns)
  intro out exactRows
  rcases out with ⟨_, _, _⟩
  exact (WP.spec_ok _).mpr exactRows

end RwLogVerified.NativeSortPreparation
