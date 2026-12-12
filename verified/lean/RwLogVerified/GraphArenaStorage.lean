import RwLogVerified.GraphAdapterState

/-! Width readback for a pattern represented by the native graph arena. -/

open Aeneas Aeneas.Std RwLog

namespace RwLogVerified.GraphArenaStorage

open GraphAdapterState ArenaInterning

/-- A stored scope width is the least number of indexed local slots needed
for the original compiled pattern. The term handle can go directly to matching. -/
theorem width_covers_pattern {nodes : Nodes} {names : List Sym} {widths : List (Option Usize)}
    {code : Usize} {pattern : Pat} (decoded : PatternAt nodes names code pattern)
    (index : WidthIndex nodes widths) (fits : ∀ slot ∈ pattern.vars, slot < Usize.max) :
    ∃ width, widths[code.val]?.join = some width ∧
      ∀ bound : Nat, width.val ≤ bound ↔ ∀ slot ∈ pattern.vars, slot < bound := by
  induction decoded with
  | @var id slot found =>
    have less : slot.val < Usize.max := fits slot.val (by simp [Term.vars])
    have read := index.exact id.val _ found
    simp only [widthOf, ite_eq_left less] at read
    obtain ⟨width, available, exactCount⟩ := Option.map_eq_some_iff.mp read
    refine ⟨width, available, ?_⟩
    intro bound
    simp only [Term.vars, List.mem_singleton, forall_eq, exactCount]
    omega
  | @sym id code label found _ =>
    have read := index.exact id.val _ found
    simp only [widthOf] at read
    obtain ⟨width, available, exactCount⟩ := Option.map_eq_some_iff.mp read
    exact ⟨width, available, fun _ => by simp [Term.vars, exactCount]⟩
  | @app id left right a b found _ _ _ _ ihLeft ihRight =>
    have fitsLeft : ∀ slot ∈ a.vars, slot < Usize.max := fun slot here =>
      fits slot (List.mem_append_left _ here)
    have fitsRight : ∀ slot ∈ b.vars, slot < Usize.max := fun slot here =>
      fits slot (List.mem_append_right _ here)
    obtain ⟨lhs, leftWidth, leftCovers⟩ := ihLeft fitsLeft
    obtain ⟨rhs, rightWidth, rightCovers⟩ := ihRight fitsRight
    have read := index.exact id.val _ found
    have expected : widthOf widths (.App left right) = some (max lhs.val rhs.val) := by
      simp [widthOf, leftWidth, rightWidth]
    rw [expected] at read
    obtain ⟨width, available, exactCount⟩ := Option.map_eq_some_iff.mp read
    refine ⟨width, available, fun bound => ?_⟩
    rw [exactCount, max_le_iff, leftCovers, rightCovers]
    simp only [Term.vars, List.mem_append]
    exact ⟨fun ⟨l, r⟩ slot here => here.elim (l slot) (r slot),
      fun combined => ⟨fun slot here => combined slot (.inl here), fun slot here => combined slot (.inr here)⟩⟩

end RwLogVerified.GraphArenaStorage
