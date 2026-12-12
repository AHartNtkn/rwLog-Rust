import RwlogNativeGraph.Funs
import RwLog.Trusted.Syntax

/-! The compiler reuses occupied stack cells without copying owned syntax. -/

open Aeneas Aeneas.Std Result ControlFlow alloc.vec rwlog_native_graph

namespace RwLogVerified.GraphStack

abbrev Stack := lowering.Stack

/-- Occupied stack cells are in reverse order. Every spare cell is empty. -/
def StackAt {T : Type} (stack : Stack T) (items : List T) : Prop :=
  stack.used.val = items.length ∧ ∃ spare : Nat,
    stack.slots.val = items.reverse.map some ++ List.replicate spare none

theorem stack_push_spec {T : Type} (stack : Stack T) (item : T) (items : List T)
    (known : StackAt stack items) (room : items.length < Usize.max) :
    lowering.stack_push stack item ⦃ next => StackAt next (item :: items) ⦄ := by
  obtain ⟨used, spare, slots⟩ := known
  have lengthSlots : stack.slots.val.length = items.length + spare := by simp [slots]
  have stored : (if stack.used = stack.slots.len then Vec.push stack.slots (some item) else do
      let (_, write) ← Vec.index_mut_usize stack.slots stack.used
      ok (write (some item))) ⦃ out => ∃ spare : Nat,
        out.val = (item :: items).reverse.map some ++ List.replicate spare none ⦄ := by
    split
    · rename_i full
      have noSpare : spare = 0 := by scalar_tac
      step with Vec.push_spec stack.slots (some item) (by omega) as ⟨next, appended⟩
      exact ⟨0, by simp [appended, slots, noSpare]⟩
    · rename_i notFull
      have available : 0 < spare := by scalar_tac
      have inside : stack.used.val < stack.slots.val.length := by omega
      step with Vec.index_mut_usize_spec stack.slots stack.used inside as ⟨old, write, read, writeEq⟩
      refine ⟨spare - 1, ?_⟩
      simp only [writeEq, Vec.set_val_eq, slots, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil]
      have eqLength : stack.used.val = (items.reverse.map some).length := by simp [used]
      rw [List.set_append_right _ _ eqLength.ge, Nat.sub_eq_zero_of_le eqLength.le]
      cases spare with
      | zero => omega
      | succ rest => simp [List.replicate_succ, List.append_assoc]
  unfold lowering.stack_push
  step with stored as ⟨next, spareNext, slotsNext⟩
  step with Usize.add_spec (x := stack.used) (y := 1#usize) (by scalar_tac) as ⟨count, countEq⟩
  exact ⟨by simp [countEq, used], spareNext, slotsNext⟩

theorem stack_pop_spec {T : Type} (stack : Stack T) (items : List T)
    (known : StackAt stack items) : lowering.stack_pop stack ⦃ out =>
      match items with
      | [] => out.1 = none ∧ StackAt out.2 []
      | top :: tail => out.1 = some top ∧ StackAt out.2 tail ⦄ := by
  obtain ⟨used, spare, slots⟩ := known
  have lengthSlots : stack.slots.val.length = items.length + spare := by simp [slots]
  unfold lowering.stack_pop
  split
  · rename_i empty
    have noItems : items = [] := List.length_eq_zero_iff.mp (by scalar_tac)
    subst items
    exact (WP.spec_ok _).mpr ⟨rfl, used, spare, slots⟩
  · rename_i notEmpty
    cases items with
    | nil => simp at used; scalar_tac
    | cons top tail =>
      have positive : 0 < stack.used.val := by simp [used]
      step with Usize.sub_spec (x := stack.used) (y := 1#usize) (by scalar_tac) as ⟨after, afterEq⟩
      have afterLen : after.val = tail.length := by simp [afterEq, used]
      have inside : after.val < stack.slots.val.length := by simp only [List.length_cons] at lengthSlots; omega
      step with Vec.index_mut_usize_spec stack.slots after inside as ⟨old, write, read, writeEq⟩
      have side : stack.slots.val = tail.reverse.map some ++ (some top :: List.replicate spare none) := by
        simpa only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append] using slots
      have indexEq : after.val = (tail.reverse.map some).length := by simp [afterLen]
      have found : old = some top := by
        apply Option.some.inj
        rw [read, ← List.getElem?_eq_getElem inside, side, List.getElem?_append_right indexEq.ge,
          Nat.sub_eq_zero_of_le indexEq.le]
        rfl
      refine ⟨found, afterLen, spare + 1, ?_⟩
      simp only [writeEq, Vec.set_val_eq, side]
      rw [List.set_append_right _ _ indexEq.ge, Nat.sub_eq_zero_of_le indexEq.le]
      simp [List.replicate_succ]


end RwLogVerified.GraphStack
