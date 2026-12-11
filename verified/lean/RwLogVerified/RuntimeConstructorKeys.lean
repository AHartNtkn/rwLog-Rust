import RwLogVerified.RuntimeDemand
import RwLog.Runtime.ConstructorSummary

/-! The native numeric two-cell key routine can carry constructor IDs as
well as term IDs. This module defines its independent shape interpretation. -/

namespace RwLogVerified.RuntimeConstructorKeys

open Aeneas Aeneas.Std Result rwlog_graph RwLog
open RwLog.Runtime.ConstructorSummary RuntimeDemand

def decode (label : Usize → Shape) (key : Key) : Facts :=
  (cells key).map fun (slot, id) => (slot.val, label id)

def decoded (label : Usize → Shape) (summary : Option Key) : Option Facts :=
  summary.map (decode label)

def Carries (known : Usize → Prop) (key : Key) : Prop :=
  ∀ slot id, (slot, id) ∈ cells key → known id

theorem decoded_member (label : Usize → Shape) (key : Key) {slot : Usize} {id : Usize}
    (stored : (slot, id) ∈ cells key) : (slot.val, label id) ∈ decode label key :=
  List.mem_map.mpr ⟨(slot, id), stored, rfl⟩

theorem decode_subset (label : Usize → Shape) {source target : Key}
    (kept : cells source ⊆ cells target) :
    decode label source ⊆ decode label target := by
  intro cell present
  obtain ⟨raw, located, rfl⟩ := List.mem_map.mp present
  exact List.mem_map.mpr ⟨raw, kept located, rfl⟩

theorem keeps_common (label : Usize → Shape) (known : Usize → Prop) (left right : Key)
    (normalL : Normal left) (normalR : Normal right) (groundL : Carries known left) :
    demand.common left right ⦃ out =>
      Normal out ∧ Carries known out ∧
      Weakens (some (decode label left)) (some (decode label out)) ∧
      Weakens (some (decode label right)) (some (decode label out)) ⦄ := by
  step with common_spec left right normalL normalR as ⟨out, normal, common⟩
  have staysL : cells out ⊆ cells left := fun _ inside => ((common _).mp inside).1
  have staysR : cells out ⊆ cells right := fun _ inside => ((common _).mp inside).2
  refine ⟨normal, fun slot id inside => groundL slot id (staysL inside), ?_, ?_⟩
  · intro facts same
    cases same
    exact ⟨_, rfl, decode_subset label staysL⟩
  · intro facts same
    cases same
    exact ⟨_, rfl, decode_subset label staysR⟩

theorem merges_both (label : Usize → Shape) (known : Usize → Prop) (left right : Key)
    (normalL : Normal left) (normalR : Normal right)
    (groundL : Carries known left) (groundR : Carries known right)
    (canonical : ∀ a b, known a → known b → label a = label b → a = b) :
    demand.narrow left right ⦃ out =>
      (match out with | none => True | some key => Normal key ∧ Carries known key) ∧
      BothAt (some (decode label left)) (some (decode label right)) (decoded label out) ⦄ := by
  step with narrow_spec left right normalL normalR as ⟨out, numeric⟩
  cases out with
  | none =>
    obtain ⟨slot, a, b, memberL, memberR, unequal⟩ := numeric
    refine ⟨trivial, ?_⟩
    intro _ _ sameL sameR
    cases sameL
    cases sameR
    exact ⟨slot.val, label a, label b, decoded_member _ _ memberL,
      decoded_member _ _ memberR, fun equality =>
        unequal (canonical _ _ (groundL slot a memberL) (groundR slot b memberR) equality)⟩
  | some key =>
    obtain ⟨normal, _, origins⟩ := numeric
    refine ⟨⟨normal, ?_⟩, ?_⟩
    · intro slot id stored
      rcases List.mem_append.mp (origins stored) with memberL | memberR
      · exact groundL slot id memberL
      · exact groundR slot id memberR
    · intro _ _ sameL sameR
      cases sameL
      cases sameR
      intro cell present
      obtain ⟨⟨slot, id⟩, inside, rfl⟩ := List.mem_map.mp present
      rcases List.mem_append.mp (origins inside) with memberL | memberR
      · exact List.mem_append.mpr (Or.inl (decoded_member _ _ memberL))
      · exact List.mem_append.mpr (Or.inr (decoded_member _ _ memberR))

theorem exports_hidden (label : Usize → Shape) (known : Usize → Prop) (key : Key) (count : Usize)
    (normal : Normal key) (old : Carries known key) :
    demand.out_of_hidden_body key count ⦃ out =>
      Normal out ∧ Carries known out ∧
      HideAt count.val (some (decode label key)) (some (decode label out)) ⦄ := by
  step with out_of_hidden_body_spec key count normal as ⟨out, valid, observed⟩
  refine ⟨valid, ?_, ?_⟩
  · intro slot id present
    obtain ⟨source, stored, _⟩ := (observed slot id).mp present
    exact old source id stored
  · intro expected equal
    cases equal
    refine ⟨_, rfl, ?_⟩
    intro slot shape present
    obtain ⟨⟨rawSlot, id⟩, stored, same⟩ := List.mem_map.mp present
    cases same
    obtain ⟨source, found, shift⟩ := (observed rawSlot id).mp stored
    rw [← shift]
    exact decoded_member _ _ found

theorem exports_call (label : Usize → Shape) (known : Usize → Prop) (key : Key) (left right : Usize)
    (normal : Normal key) (old : Carries known key)
    (canonical : ∀ a b, known a → known b → label a = label b → a = b) :
    demand.out_of_call key left right ⦃ out =>
      (match out with | none => True | some key => Normal key ∧ Carries known key) ∧
      CallAt left.val right.val (some (decode label key)) (decoded label out) ⦄ := by
  step with out_of_call_spec key left right normal as ⟨out, observed⟩
  cases out with
  | none =>
    obtain ⟨rfl, a, b, first, second, distinct⟩ := observed
    refine ⟨trivial, ?_⟩
    intro _ equal
    cases equal
    exact ⟨rfl, label a, label b, decoded_member _ _ first, decoded_member _ _ second,
      fun equality => distinct (canonical a b (old 0#usize a first) (old 1#usize b second) equality)⟩
  | some out =>
    refine ⟨⟨observed.1, ?_⟩, ?_⟩
    · intro slot id retained
      rcases (observed.2 slot id).mp retained with ⟨_, stored⟩ | ⟨_, stored⟩
      · exact old 0#usize id stored
      · exact old 1#usize id stored
    · intro _ equal
      cases equal
      intro slot selected retained
      obtain ⟨⟨raw, id⟩, member, h⟩ := List.mem_map.mp retained
      cases h
      rcases (observed.2 raw id).mp member with ⟨rfl, stored⟩ | ⟨rfl, stored⟩
      · exact Or.inl ⟨rfl, decoded_member _ _ stored⟩
      · exact Or.inr ⟨rfl, decoded_member _ _ stored⟩

end RwLogVerified.RuntimeConstructorKeys
