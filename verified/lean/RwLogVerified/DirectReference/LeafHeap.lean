import RwLogVerified.DirectReference.ReadFamily

/-! Immutable arena nodes, guards, and stored rows survive protected
normalization when their arrays grow by appending. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std rwlog_certificate
open Runtime.Term (Node)

def Appends {α : Type} (before after : List α) : Prop :=
  ∃ tail, after = before ++ tail

theorem Appends.refl {α : Type} (values : List α) : Appends values values := ⟨[], by simp⟩

theorem Appends.trans {α : Type} {before middle after : List α}
    (one : Appends before middle) (two : Appends middle after) : Appends before after := by
  obtain ⟨a, rfl⟩ := one
  obtain ⟨b, rfl⟩ := two
  exact ⟨a ++ b, List.append_assoc ..⟩

theorem Appends.length_le {α : Type} {before after : List α}
    (append : Appends before after) : before.length ≤ after.length := by
  obtain ⟨tail, rfl⟩ := append
  simp

theorem Appends.keeps {α : Type} {before after : List α}
    (append : Appends before after) {atId : Nat} {item : α}
    (reads : before[atId]? = some item) : after[atId]? = some item := by
  obtain ⟨tail, rfl⟩ := append
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp reads).1]
  exact reads

theorem Appends.to_prefix {α : Type} {before after : List α} (extended : Appends before after) : before <+: after := by
  obtain ⟨tail, rfl⟩ := extended
  exact ⟨tail, rfl⟩

theorem Appends.of_prefix {α : Type} {before after : List α} (extended : before <+: after) : Appends before after := by
  obtain ⟨tail, rfl⟩ := extended
  exact ⟨tail, rfl⟩

/-- The native readback's exact old-node readback law implies a list prefix. -/
theorem Appends.of_keeps {before after : Slice Node} (reads : Keeps before after) : Appends before.val after.val := by
  have length := read_prefix_length reads
  have taken : after.val.take before.val.length = before.val := by
    apply List.ext_getElem (by simp [Nat.min_eq_left length])
    intro i ht hb
    rw [List.getElem_take]
    exact (List.getElem?_eq_some_iff.mp (reads i before.val[i] (List.getElem?_eq_getElem hb))).2
  refine ⟨after.val.drop before.val.length, ?_⟩
  have full := List.take_append_drop before.val.length after.val
  rw [taken] at full
  exact full.symm

structure LeafHeapExtends (before after : machine.Reference) : Prop where
  nodes : Appends before.nodes.val after.nodes.val
  guards : Appends before.guards.val after.guards.val
  rows : Appends before.rows.val after.rows.val

theorem LeafHeapExtends.refl (state : machine.Reference) : LeafHeapExtends state state :=
  ⟨.refl _, .refl _, .refl _⟩

theorem LeafHeapExtends.trans {before middle after : machine.Reference}
    (one : LeafHeapExtends before middle) (two : LeafHeapExtends middle after) : LeafHeapExtends before after :=
  ⟨one.nodes.trans two.nodes, one.guards.trans two.guards, one.rows.trans two.rows⟩

theorem LeafHeapExtends.node_reads {before after : machine.Reference} (expands : LeafHeapExtends before after) :
    Keeps before.nodes.deref after.nodes.deref := by
  intro i node stored
  rw [Runtime.Term.deref_list] at stored ⊢
  exact expands.nodes.keeps stored

end RwLogVerified.DirectReference
