import RwlogAnswers.Funs

/-! One checked native alpha decision, retaining every prior sourceSlot code. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_answers

def AlphaAt (previous : Option Usize) (assigned : Nat) : readback.Alpha → Prop
  | .Retained slot => previous = some slot ∧ slot.val < assigned
  | .Fresh slot => previous = none ∧ slot.val = assigned
  | .Invalid => ∃ slot, previous = some slot ∧ assigned ≤ slot.val

theorem alpha_spec (previous : Option Usize) (assigned : Usize) :
    readback.alpha previous assigned ⦃ result => AlphaAt previous assigned.val result ⦄ := by
  cases previous with
  | none => exact (WP.spec_ok _).mpr ⟨rfl, rfl⟩
  | some slot =>
    change (if slot < assigned then ok (.Retained slot) else ok .Invalid) ⦃ result =>
      AlphaAt (some slot) assigned.val result ⦄
    split
    · exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac⟩
    · exact (WP.spec_ok _).mpr ⟨slot, rfl, by scalar_tac⟩

/-- Reverse first-occurrence allocation. A dictionary hit is represented by
the actual corresponding reverse entry. A miss is represented by absence. -/
def PreviousAt (allocated : List Nat) (sourceSlot : Nat) : Option Usize → Prop
  | none => sourceSlot ∉ allocated
  | some slot => allocated[slot.val]? = some sourceSlot

def IssuedAt (allocated : List Nat) (sourceSlot : Nat) : readback.Alpha → Prop
  | .Retained slot => allocated[slot.val]? = some sourceSlot
  | .Fresh slot => allocated[slot.val]? = none ∧ slot.val = allocated.length ∧
      sourceSlot ∉ allocated ∧ (allocated ++ [sourceSlot])[slot.val]? = some sourceSlot
  | .Invalid => False

theorem alpha_allocates (allocated : List Nat) (sourceSlot : Nat) (previous : Option Usize) (assigned : Usize)
    (length : assigned.val = allocated.length) (lookup : PreviousAt allocated sourceSlot previous) :
    readback.alpha previous assigned ⦃ result => IssuedAt allocated sourceSlot result ⦄ := by
  apply WP.spec_mono (alpha_spec previous assigned)
  intro result exactResult
  cases result with
  | Retained slot =>
    rw [exactResult.1] at lookup
    exact lookup
  | Fresh slot =>
    rw [exactResult.1] at lookup
    have endIndex : slot.val = allocated.length := exactResult.2.trans length
    exact ⟨List.getElem?_eq_none endIndex.ge, endIndex, lookup,
      by rw [List.getElem?_append_right endIndex.ge, endIndex, Nat.sub_self]; rfl⟩
  | Invalid =>
    obtain ⟨slot, hit, outside⟩ := exactResult
    rw [hit] at lookup
    exact Nat.not_lt_of_ge (length ▸ outside) (List.getElem?_eq_some_iff.mp lookup).1

/-- Appending a fresh alpha code leaves every previously issued code valid. -/
theorem fresh_extends (allocated : List Nat) (sourceSlot : Nat) (slot : Usize)
    (nodup : allocated.Nodup) (issued : IssuedAt allocated sourceSlot (.Fresh slot)) :
    (allocated ++ [sourceSlot]).Nodup ∧
      ∀ (i old : Nat), allocated[i]? = some old → (allocated ++ [sourceSlot])[i]? = some old := by
  refine ⟨?_, fun i old seen => ?_⟩
  · rw [List.Nodup, List.pairwise_append]
    exact ⟨nodup, by simp, fun a member b found equal =>
      issued.2.2.1 (List.mem_singleton.mp found ▸ equal ▸ member)⟩
  · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp seen).1]
    exact seen

end RwLogAnswers
