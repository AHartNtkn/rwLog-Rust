import RwLogVerified.DirectTerm.Views

/-! Stack updates and precise work-bounded replay for extracted unification. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result ControlFlow rwlog_certificate.rwlog_term

abbrev KernelState := direct.Kernel
abbrev ScanFrame := direct.ScanFrame
abbrev Phase := direct.Phase
abbrev Status := direct.Status

def Taken {α : Type} (before : List α) (item : Option α) (after : List α) : Prop :=
  match item with
  | none => before = [] ∧ after = []
  | some top => before = after ++ [top]

theorem take_last_spec {α : Type} (copy : core.marker.Copy α) (stack : alloc.vec.Vec α) :
    direct.take_last copy stack ⦃ item after => Taken stack.val item after.val ⦄ := by
  rw [direct.take_last]
  split
  · have empty : stack.val = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    exact (WP.spec_ok _).mpr ⟨empty, empty⟩
  · step with Usize.sub_spec (x := stack.len) (y := 1#usize) (by scalar_tac) as ⟨topIndex, before⟩
    have inRange : topIndex.val < stack.val.length := by scalar_tac
    step with alloc.vec.Vec.index_usize_spec stack topIndex inRange as ⟨top, read⟩
    have shrink : topIndex.val < stack.length := inRange
    rw [alloc.vec.Vec.resize, ite_eq_left shrink, bind_ok]
    apply (WP.spec_ok _).mpr
    simp only [WP.uncurry', Taken, alloc.vec.Vec.from_val]
    have last : stack.val.length = topIndex.val + 1 := by scalar_tac
    simp only [List.resize, Nat.zero_le, ite_true, Nat.sub_eq_zero_of_le inRange.le,
      List.replicate_zero, List.append_nil, read]
    rw [← List.take_succ_eq_append_getElem inRange, ← last, List.take_length]

inductive Trace (transition : KernelState → KernelState → Prop) (start : KernelState) : Nat → KernelState → Prop where
  | root : Trace transition start 0 start
  | extend {n : Nat} {current next : KernelState} (past : Trace transition start n current)
      (edge : transition current next) : Trace transition start (n + 1) next

def memoMembers (memo : alloc.vec.Vec View) : Set View := {v | v ∈ memo.val}

theorem remember_state_spec (memo : alloc.vec.Vec View) (candidate : View) :
    direct.remember memo candidate ⦃ updated => memoMembers updated ⊆ insert candidate (memoMembers memo) ∧
      updated.val.length ≤ memo.val.length + 1 ⦄ := by
  unfold direct.remember
  simp only [lift, bind_ok]
  have checked := Usize.checked_add_bv_spec memo.len 1#usize
  cases roomAt : Usize.checked_add memo.len 1#usize with
  | none => exact (WP.spec_ok _).mpr ⟨(fun _ stored => Set.mem_insert_of_mem _ stored), by omega⟩
  | some next =>
    rw [roomAt] at checked
    have room : memo.val.length < Usize.max := by scalar_tac
    apply WP.spec_mono (alloc.vec.Vec.push_spec memo candidate room)
    intro updated appended
    refine ⟨?_, by simp [appended]⟩
    intro v stored
    change v ∈ updated.val at stored
    rw [appended, List.mem_append, List.mem_singleton] at stored
    exact Set.mem_insert_iff.mpr stored.symm

theorem remember_spec (memo : alloc.vec.Vec View) (candidate : View) :
    direct.remember memo candidate ⦃ updated => memoMembers updated ⊆ insert candidate (memoMembers memo) ⦄ :=
  WP.spec_mono (remember_state_spec memo candidate) (fun _ checked => checked.1)

private theorem cursor_extend (memo : Slice View) (i : Usize) (seen candidate : View)
    (within : i.val < memo.val.length)
    (read : seen = memo.val[i.val])
    (apart : seen ≠ candidate)
    (earlier : candidate ∉ memo.val.take i.val) (after : Usize) (tick : after.val = i.val + 1) :
    candidate ∉ memo.val.take after.val := by
  rw [tick, List.take_succ_eq_append_getElem within, ← read]
  simp [earlier, Ne.symm apart]

theorem contains_spec (memo : Slice View) (candidate : View) :
    direct.contains memo candidate ⦃ found => found = true ↔ candidate ∈ memo.val ⦄ := by
  unfold direct.contains direct.contains_loop
  apply loop.spec_decr_nat (fun i : Usize => memo.val.length - i.val)
    (fun i => i.val ≤ memo.val.length ∧ candidate ∉ memo.val.take i.val)
  · intro i ⟨within, earlier⟩
    unfold direct.contains_loop.body
    dsimp only
    split
    · have room : i.val < memo.val.length := by scalar_tac
      step with Slice.index_usize_spec memo i room as ⟨seen, read⟩
      split
      · rename_i sameTerm
        split
        · rename_i sameOffset
          have equal : seen = candidate := by
            cases seen
            cases candidate
            simp_all
          exact (WP.spec_ok _).mpr (by simp [← equal, read, List.getElem_mem])
        · rename_i missed
          have apart : seen ≠ candidate := fun eq => missed (congrArg view.View.offset eq)
          step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨after, tick⟩
          exact ⟨by omega, cursor_extend memo i seen candidate room read apart earlier after tick, by omega⟩
      · rename_i missed
        have apart : seen ≠ candidate := fun eq => missed (congrArg view.View.term eq)
        step with Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac) as ⟨after, tick⟩
        exact ⟨by omega, cursor_extend memo i seen candidate room read apart earlier after tick, by omega⟩
    · have atEnd : i.val = memo.val.length := by scalar_tac
      exact (WP.spec_ok _).mpr (by simp [atEnd] at earlier ⊢; exact earlier)
  · simp

end RwLogVerified.Runtime.Term
