import Mathlib.Data.List.Induction
import RwlogCertificate.Funs

open Aeneas Aeneas.Std Result
open rwlog_certificate.portfolio

namespace RwLogVerified.Portfolio

/-- A trace records the actual extracted selection calls, including whether
the graph policy was available for each service slot. -/
inductive Trace : Reservation → List Bool → List Lane → Prop where
  | nil (state : Reservation) : Trace state [] []
  | cons {state next : Reservation} {live : Bool} {lane : Lane}
      {available : List Bool} {selected : List Lane} :
      state.take live = .ok (lane, next) → Trace next available selected →
      Trace state (live :: available) (lane :: selected)

def referenceCount : List Lane → Nat
  | [] => 0
  | .Graph :: rest => referenceCount rest
  | .Reference :: rest => referenceCount rest + 1

/-- Two consecutive choices always reserve a reference slot, even when
graph availability changes between them. -/
theorem two_slots {state next final : Reservation} {a b : Bool} {first second : Lane}
    (step₁ : state.take a = .ok (first, next)) (step₂ : next.take b = .ok (second, final)) :
    first = .Reference ∨ second = .Reference := by
  obtain ⟨referenceNext⟩ := state
  cases referenceNext with
  | false =>
    cases a with
    | false =>
      simp [Reservation.take] at step₁
      exact .inl step₁.1.symm
    | true =>
      simp [Reservation.take] at step₁
      obtain ⟨rfl, rfl⟩ := step₁
      simp [Reservation.take] at step₂
      exact .inr step₂.1.symm
  | true =>
    simp [Reservation.take] at step₁
    exact .inl step₁.1.symm

private theorem count_of_pair (first second : Lane) (rest : List Lane)
    (reference : first = .Reference ∨ second = .Reference) :
    referenceCount rest + 1 ≤ referenceCount (first :: second :: rest) := by
  rcases reference with same | same
  · subst first
    cases second <;> simp [referenceCount]
  · subst second
    cases first <;> simp [referenceCount]

/-- The real Rust selector grants the protected policy at least half of the
service slots, rounded down, from any retained starting turn. -/
theorem reference_reservation {state : Reservation} {available : List Bool} {selected : List Lane}
    (trace : Trace state available selected) : available.length / 2 ≤ referenceCount selected := by
  induction available using List.twoStepInduction generalizing state selected with
  | nil => simp
  | singleton live => simp
  | cons_cons a b tail ih =>
    cases trace with
    | cons choose₁ next =>
      cases next with
      | cons choose₂ later =>
        have remaining := ih later
        refine Nat.le_trans ?_ (count_of_pair _ _ _ (two_slots choose₁ choose₂))
        simp only [List.length_cons]
        omega

end RwLogVerified.Portfolio
