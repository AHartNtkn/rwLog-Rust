import RwLogVerified.Images

open Aeneas Aeneas.Std Result
open rwlog_certificate

namespace RwLogVerified.Arena

open Images (Node ArenaAt)

def RecordAt (nodes : Slice Node) (symbols : Usize) (i : Nat) : Prop :=
  match nodes.val[i]? with
  | some (.Var _) => True
  | some (.Sym s) => s.val < symbols.val
  | some (.App f x) => f.val < i ∧ x.val < i
  | none => False

def RecordsBetween (nodes : Slice Node) (symbols : Usize) (first stop : Nat) : Prop :=
  ∀ i, first ≤ i → i < stop → RecordAt nodes symbols i

private theorem check_arena_loop_spec (nodes : Slice Node) (symbols initial : Usize)
    (bound : initial.val ≤ nodes.val.length) :
    check_arena_suffix_loop nodes symbols initial ⦃ accepted =>
      accepted = true ↔ RecordsBetween nodes symbols initial.val nodes.val.length ⦄ := by
  unfold check_arena_suffix_loop
  apply loop.spec_decr_nat (fun i : Usize => nodes.val.length - i.val)
    (fun i => initial.val ≤ i.val ∧ i.val ≤ nodes.val.length ∧
      RecordsBetween nodes symbols initial.val i.val)
  · intro i ⟨first, atMost, scanned⟩
    unfold check_arena_suffix_loop.body
    dsimp only
    split
    · have inside : i.val < nodes.val.length := by scalar_tac
      let node := nodes.val[i.val]
      have found : nodes.val[i.val]? = some node := List.getElem?_eq_getElem inside
      have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Node) nodes i =
          .ok (some node) := found ▸ rfl
      rw [read, Std.bind_ok]
      have condition :
          (match node with
          | .Var _ => Result.ok true
          | .Sym s => Result.ok (decide (s < symbols))
          | .App f x => if f < i then Result.ok (decide (x < i)) else Result.ok false)
          ⦃ ok => ok = true ↔ RecordAt nodes symbols i.val ⦄ := by
        unfold RecordAt
        rw [found]
        cases node with
        | Var => simp [WP.spec_ok]
        | Sym => simp [WP.spec_ok]
        | App f x =>
          by_cases h : f.val < i.val <;> simp [h, WP.spec_ok]
      refine WP.spec_bind condition fun valid exactValid => ?_
      cases valid with
      | false =>
        have rejected : ¬ RecordsBetween nodes symbols initial.val nodes.val.length :=
          fun checked => Bool.false_ne_true (exactValid.mpr (checked i.val first inside))
        exact (WP.spec_ok _).mpr (by simp [rejected])
      | true =>
        simp only [ite_true]
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨next, nextVal⟩
        refine ⟨by omega, by omega, ?_, by omega⟩
        intro j lo hi
        by_cases h : j < i.val
        · exact scanned j lo h
        · have equal : j = i.val := by omega
          exact equal ▸ exactValid.mp rfl
    · have atEnd : i.val = nodes.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simpa [atEnd] using scanned)
  · exact ⟨le_rfl, bound, fun _ lo hi => (Nat.not_lt_of_ge lo hi).elim⟩

/-- Successful checks establish the shape of every record in the appended suffix. -/
theorem check_arena_suffix_spec (nodes : Slice Node) (symbols first : Usize) :
    check_arena_suffix nodes symbols first ⦃ accepted =>
      accepted = true ↔ first.val ≤ nodes.val.length ∧
        RecordsBetween nodes symbols first.val nodes.val.length ⦄ := by
  unfold check_arena_suffix
  dsimp only
  split
  · have failed : ¬ first.val ≤ nodes.val.length := by scalar_tac
    simp [WP.spec_ok, failed]
  · have bound : first.val ≤ nodes.val.length := by scalar_tac
    simpa only [bound, true_and] using check_arena_loop_spec nodes symbols first bound

/-- Interpret backward-linked application records as finite source terms. -/
def decode (nodes : Slice Node) (spell : Usize → RwLog.Sym) (i : Nat) : RwLog.Pat :=
  match nodes.val[i]? with
  | some (.Var slot) => .var slot.val
  | some (.Sym symbol) => .sym (spell symbol)
  | some (.App f x) =>
    if f.val < i ∧ x.val < i then .app (decode nodes spell f.val) (decode nodes spell x.val)
    else .var 0
  | none => .var 0
termination_by i

/-- Shape validation supplies the finite term interpretation used by row checks. -/
theorem arenaAt {nodes : Slice Node} {symbols : Usize}
    (records : RecordsBetween nodes symbols 0 nodes.val.length) (spell : Usize → RwLog.Sym) :
    ArenaAt nodes spell (fun id => decode nodes spell id.val) := by
  constructor
  · intro id slot found
    rw [decode, found]
  · intro id sym found
    rw [decode, found]
  · intro id f x found
    have inside := (List.getElem?_eq_some_iff.mp found).1
    have back : f.val < id.val ∧ x.val < id.val := by
      simpa [RecordAt, found] using records id.val (Nat.zero_le _) inside
    rw [decode, found]
    exact ite_eq_left back

/-- Already checked records can be reused across an immutable arena extension. -/
theorem records_extend {before after : Slice Node} {oldSymbols newSymbols : Usize}
    (appendOnly : before.val <+: after.val) (monotoneSymbols : oldSymbols.val ≤ newSymbols.val)
    (old : RecordsBetween before oldSymbols 0 before.val.length)
    (new : RecordsBetween after newSymbols before.val.length after.val.length) :
    RecordsBetween after newSymbols 0 after.val.length := by
  intro i _ inside
  by_cases earlier : i < before.val.length
  · obtain ⟨rest, h⟩ := appendOnly
    have same : after.val[i]? = before.val[i]? := by
      rw [← h, List.getElem?_append_left earlier]
    have was := old i (Nat.zero_le _) earlier
    unfold RecordAt
    rw [same]
    cases atRead : before.val[i]? with
    | none => simp [RecordAt, atRead] at was
    | some node =>
      cases node with
      | Var => trivial
      | Sym symbol =>
        have below : symbol.val < oldSymbols.val := by simpa [RecordAt, atRead] using was
        exact Nat.lt_of_lt_of_le below monotoneSymbols
      | App => simpa [RecordAt, atRead] using was
  · exact new i (Nat.le_of_not_gt earlier) inside

end RwLogVerified.Arena
