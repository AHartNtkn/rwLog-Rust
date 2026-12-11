import RwLog.Optimized.RootShape

/-!
# Local endpoint checks

A caller can look for an incompatible join without examining definition
bodies or allocating the recursive shape table. Each endpoint read follows
only those branches whose value constrains that endpoint.
-/

namespace RwLog.Optimized.RootBoundary

open RootShape (Key head head_bind)

def endpoint (right : Bool) {α : Type} (pair : α × α) : α :=
  if right then pair.2 else pair.1

/-- Every ground endpoint in the relation has the reported root key. -/
def Bounds (right : Bool) (r : PRel) (key : Option Key) : Prop :=
  ∀ k, key = some k → ∀ p ∈ r, head (endpoint right p) = some k

theorem bounds_span (M : Interp) (right : Bool) (span : Span) :
    Bounds right (span.denAt M) (head (endpoint right (span.l, span.r))) := by
  rintro k h ⟨x, y⟩ ⟨σ, rfl, rfl, _⟩
  cases right <;> exact head_bind _ σ h

theorem bounds_none (right : Bool) (r : PRel) : Bounds right r none := by
  intro _ h
  contradiction

theorem bounds_of_subset {right : Bool} {r s : PRel} {key : Option Key} (h : r ⊆ s)
    (hs : Bounds right s key) : Bounds right r key :=
  fun k hk p hp => hs k hk p (h hp)

/-- One known bound suffices for a meet. -/
def meet (left : Option Key) (right : Option Key) : Option Key :=
  left.orElse fun _ => right

theorem bounds_meet {side : Bool} {r s : PRel} {left right : Option Key}
    (hl : Bounds side r left) (hr : Bounds side s right) :
    Bounds side (r ∩ s) (meet left right) := by
  cases left with
  | none => exact bounds_of_subset Set.inter_subset_right hr
  | some _ => exact bounds_of_subset Set.inter_subset_left hl

/-- A choice has a fixed root when both alternatives agree. -/
def choice (left right : Option Key) : Option Key :=
  if left = right then left else none

theorem bounds_choice {side : Bool} {r s : PRel} {left right : Option Key}
    (hl : Bounds side r left) (hr : Bounds side s right) :
    Bounds side (r ∪ s) (choice left right) := by
  by_cases h : left = right
  · rw [choice, ite_eq_left h]
    intro k hk p hp
    exact hp.elim (hl k hk p) (hr k (h ▸ hk) p)
  · rw [choice, ite_eq_right h]
    exact bounds_none _ _

theorem bounds_seq_left {r s : PRel} {key : Option Key} (h : Bounds false r key) :
    Bounds false (r.comp s) key := by
  rintro k hk ⟨x, z⟩ ⟨y, hx, _⟩
  exact h k hk (x, y) hx

theorem bounds_seq_right {r s : PRel} {key : Option Key} (h : Bounds true s key) :
    Bounds true (r.comp s) key := by
  rintro k hk ⟨x, z⟩ ⟨y, _, hy⟩
  exact h k hk (y, z) hy

theorem bounds_conv {side : Bool} {r : PRel} {key : Option Key}
    (h : Bounds (!side) r key) : Bounds side r.inv key := by
  rintro k hk ⟨x, y⟩ hp
  cases side <;> exact h k hk (y, x) hp

/-- Check whether two known keys exclude a shared value. -/
def clash : Option Key → Option Key → Bool
  | some left, some right => decide (left ≠ right)
  | _, _ => false

theorem clash_seq {r s : PRel} {left right : Option Key}
    (hl : Bounds true r left) (hr : Bounds false s right) (hc : clash left right = true) :
    r.comp s = ∅ := by
  cases left with
  | none => contradiction
  | some a =>
    cases right with
    | none => contradiction
    | some b =>
      have hne : a ≠ b := of_decide_eq_true hc
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ⟨x, z⟩ ⟨y, hx, hz⟩
      have hleft := hl a rfl (x, y) hx
      have hright := hr b rfl (y, z) hz
      exact hne (Option.some.inj (hleft.symm.trans hright))

theorem clash_and {side : Bool} {r s : PRel} {left right : Option Key}
    (hl : Bounds side r left) (hr : Bounds side s right) (hc : clash left right = true) :
    r ∩ s = ∅ := by
  cases left with
  | none => contradiction
  | some a =>
    cases right with
    | none => contradiction
    | some b =>
      have hne : a ≠ b := of_decide_eq_true hc
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨hx, hz⟩
      exact hne (Option.some.inj ((hl a rfl p hx).symm.trans (hr b rfl p hz)))

end RwLog.Optimized.RootBoundary
