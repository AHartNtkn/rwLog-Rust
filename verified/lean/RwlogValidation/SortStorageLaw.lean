import RwlogValidation.Funs

open Aeneas Aeneas.Std Result

namespace rwlog.validation.SortStorageLaw

open alloc.collections.btree.set.BTreeSetU32Global.Insts.RwlogValidationConstructorSet

private theorem materialize_loop (remaining : alloc.collections.btree.set.IntoIter U32 alloc.alloc.Global)
    (ordered : alloc.vec.Vec U32) (fits : ordered.val.length + remaining.length ≤ Usize.max) :
    into_ascending_loop remaining ordered ⦃ result => result.val = ordered.val ++ remaining ⦄ := by
  unfold into_ascending_loop
  apply loop.spec_decr_nat (fun state => state.1.length)
    (fun state => state.2.val ++ state.1 = ordered.val ++ remaining)
  · intro ⟨tail, already⟩ invariant
    have room : already.val.length + tail.length ≤ Usize.max := by
      simpa only [List.length_append] using (congrArg List.length invariant).trans_le (by simpa using fits)
    cases tail with
    | nil =>
      simpa [into_ascending_loop.body, alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
        _root_.alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
        StdStorage.removeFirst] using invariant
    | cons head tail =>
      simp only [List.length_cons] at room
      unfold into_ascending_loop.body
      simp only [alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
        _root_.alloc.collections.btree.set.IntoIter.Insts.CoreIterTraitsIteratorIterator.next,
        StdStorage.removeFirst, bind_ok]
      have pushed := alloc.vec.Vec.push_spec already head (by omega)
      apply WP.spec_bind pushed
      intro vector exactVector
      simp only [WP.spec_ok]
      constructor
      · simpa only [exactVector, List.append_assoc, List.singleton_append] using invariant
      · simp
  · rfl

/-- The production BTreeSet consumer emits every constructor in the physical iterator order. -/
theorem into_ascending_spec (items : alloc.collections.btree.set.BTreeSet U32 alloc.alloc.Global)
    (fits : items.length ≤ Usize.max) :
    into_ascending items ⦃ ordered => ordered.val = items ⦄ := by
  unfold into_ascending
  simp only [alloc.collections.btree.set.BTreeSet.len, _root_.alloc.collections.btree.set.BTreeSet.len,
    StdStorage.checkedIndex, dite_eq_left fits,
    alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    _root_.alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    alloc.vec.Vec.with_capacity]
  simpa using materialize_loop items (alloc.vec.Vec.new U32) (by simpa using fits)

/-- The actual constructor order is numeric and strictly increasing. -/
def Ascending (items : List U32) : Prop :=
  items.Pairwise fun left right => left.val < right.val

private theorem insertAscending_spec (items : List U32) (symbol : U32) (ordered : Ascending items) :
    ∃ fresh updated, StdStorage.insertAscending core.cmp.OrdU32 symbol items = .ok (fresh, updated) ∧
      Ascending updated ∧ ∀ item, item ∈ updated ↔ item = symbol ∨ item ∈ items := by
  induction items with
  | nil =>
    exact ⟨true, [symbol], rfl, by simp [Ascending], by simp⟩
  | cons head tail ih =>
    have ⟨below, tailOrdered⟩ := List.pairwise_cons.mp ordered
    cases compared : compare symbol.val head.val with
    | lt =>
      refine ⟨true, symbol :: head :: tail, ?_, List.pairwise_cons.mpr ⟨?_, ordered⟩, by simp⟩
      · simp [StdStorage.insertAscending, compared]
      · intro item member
        have smaller := Nat.compare_eq_lt.mp compared
        rcases List.mem_cons.mp member with rfl | inTail
        · exact smaller
        · exact Nat.lt_trans smaller (below item inTail)
    | eq =>
      have equal : symbol = head := UScalar.eq_of_val_eq (Nat.compare_eq_eq.mp compared)
      refine ⟨false, head :: tail, ?_, ordered, ?_⟩
      · simp [StdStorage.insertAscending, compared]
      · simp [equal]
    | gt =>
      obtain ⟨fresh, updated, inserted, updOrdered, members⟩ := ih tailOrdered
      refine ⟨fresh, head :: updated, ?_, List.pairwise_cons.mpr ⟨?_, updOrdered⟩, ?_⟩
      · simp [StdStorage.insertAscending, compared, inserted]
      · intro item member
        rcases (members item).mp member with rfl | inTail
        · exact Nat.compare_eq_gt.mp compared
        · exact below item inTail
      · intro item
        simp only [List.mem_cons, members]
        tauto

theorem empty_spec : empty ⦃ items => items = [] ∧ Ascending items ⦄ := by
  simp [empty, alloc.collections.btree.set.BTreeSetTGlobal.new, Ascending]

/-- The actual BTreeSet insertion retains the exact union and preserves numeric order. -/
theorem include_spec (items : alloc.collections.btree.set.BTreeSet U32 alloc.alloc.Global)
    (symbol : U32) (ordered : Ascending items) :
    «include» items symbol ⦃ updated =>
      Ascending updated ∧ ∀ item, item ∈ updated ↔ item = symbol ∨ item ∈ items ⦄ := by
  obtain ⟨fresh, updated, inserted, inOrder, members⟩ := insertAscending_spec items symbol ordered
  simpa [«include», alloc.collections.btree.set.BTreeSet.insert,
    _root_.alloc.collections.btree.set.BTreeSet.insert, inserted] using And.intro inOrder members

/-- A source constructor set with the verified insertion invariant emits a strictly
    ascending vector with exactly the same members. -/
theorem into_ascending_sorted (items : alloc.collections.btree.set.BTreeSet U32 alloc.alloc.Global)
    (ordered : Ascending items) (fits : items.length ≤ Usize.max) :
    into_ascending items ⦃ result =>
      Ascending result.val ∧ ∀ item, item ∈ result.val ↔ item ∈ items ⦄ := by
  apply WP.spec_mono (into_ascending_spec items fits)
  intro result same
  simpa [same] using ordered

end rwlog.validation.SortStorageLaw
