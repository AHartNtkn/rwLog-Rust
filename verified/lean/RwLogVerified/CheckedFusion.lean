import RwLogVerified.Generality
import RwLogVerified.SpanFusion
import RwLogVerified.SpanRefutation

open Aeneas Aeneas.Std Result RwLog
open rwlog_certificate

namespace RwLogVerified.CheckedFusion

open Images (ArenaAt Node substitution)
open SpanFusion (Realizes MeetGenerality ComposeGenerality)
open Rows (RowAt decode)

private abbrev batch (scope : Usize) (witness : rows.RowImages) (proofs : Slice Usize) :
    generality.ScopeImages :=
  ⟨scope, witness.images, proofs⟩

private def seed (left right : Nat → GTerm) (var : Refutation.Var) : GTerm :=
  if var.1 = 0#usize then left var.2 else right var.2

private theorem holds_cross (term : Usize → Pat) (a b : Nat → GTerm)
    (l r : Usize) :
    Refutation.Holds term (seed a b)
      ⟨⟨l, 0#usize⟩, ⟨r, 1#usize⟩⟩ ↔ (term l).bind a = (term r).bind b := by
  rw [Refutation.Holds, Generality.decode_bound, Generality.decode_bound]
  have distinct : (1#usize : Usize) ≠ 0#usize := by decide
  simp [seed, distinct]

private def Compatible (meet : Bool) (term : Usize → Pat) (left right : rows.Span)
    (a b : Nat → GTerm) : Prop :=
  if meet then
    (term left.left).bind a = (term right.left).bind b ∧
      (term left.right).bind a = (term right.right).bind b
  else (term left.right).bind a = (term right.left).bind b

private theorem solution (meet : Bool) (term : Usize → Pat) (left right : rows.Span)
    (a b : Nat → GTerm) (certificate : generality.Derivation)
    (exact : certificate.equations.val.take certificate.original_count.val =
      SpanRefutation.premises meet left right)
    (agrees : Compatible meet term left right a b) :
    Generality.OriginalPremises certificate term (seed a b) := by
  intro index bounded equation read
  have found : (SpanRefutation.premises meet left right)[index]? = some equation := by
    rw [← exact, List.getElem?_take_of_lt bounded]
    exact read
  have member := List.mem_of_getElem? found
  cases meet with
  | false =>
    simp [SpanRefutation.premises] at member
    subst equation
    exact (holds_cross term a b _ _).mpr agrees
  | true =>
    simp [SpanRefutation.premises] at member
    rcases member with same | same <;> subst equation
    · exact (holds_cross term a b _ _).mpr agrees.1
    · exact (holds_cross term a b _ _).mpr agrees.2

private theorem factorizes (meet : Bool) (nodes : Slice Node)
    {left right leftOutput rightOutput : rows.Span} {lw rw : rows.RowImages}
    (certificate : generality.Derivation) (leftProofs rightProofs : Slice Usize)
    {spell : Usize → Sym} {term : Usize → Pat}
    (arena : ArenaAt nodes spell term)
    (leftAt : RowAt term left leftOutput lw) (rightAt : RowAt term right rightOutput rw)
    (exact : certificate.equations.val.take certificate.original_count.val =
      SpanRefutation.premises meet left right)
    (checked : generality.check_generality nodes certificate
      (batch 0#usize lw leftProofs) (batch 1#usize rw rightProofs) = .ok true)
    (a b : Nat → GTerm) (agrees : Compatible meet term left right a b) :
    ∃ values : Nat → GTerm, Realizes (decode term left) (substitution lw.slots term) values a ∧
      Realizes (decode term right) (substitution rw.slots term) values b := by
  have evidence := Generality.check_generality_spec nodes certificate
    (batch 0#usize lw leftProofs) (batch 1#usize rw rightProofs) arena (seed a b)
    (solution meet term left right a b certificate exact agrees)
  rw [checked, WP.spec_ok] at evidence
  obtain ⟨leftFresh, rightFresh, extended, kept, leftImage, rightImage⟩ := evidence rfl
  refine ⟨fun slot => extended (certificate.result_scope, slot),
    SpanFusion.realizes_of_slot_images leftAt ?_, SpanFusion.realizes_of_slot_images rightAt ?_⟩
  · intro i entry slot found reason decoded
    have matching := leftImage entry (List.mem_of_getElem? found) reason
    simpa [seed] using Generality.slot_image_factor term (seed a b) extended
      0#usize certificate.result_scope entry slot kept leftFresh decoded matching
  · intro i entry slot found reason decoded
    have matching := rightImage entry (List.mem_of_getElem? found) reason
    have distinct : (1#usize : Usize) ≠ 0#usize := by decide
    simpa [seed, distinct] using Generality.slot_image_factor term (seed a b) extended
      1#usize certificate.result_scope entry slot kept rightFresh decoded matching

/-- All three accepted certificates give exact intersection under the source interpretation. -/
theorem intersection_exact (nodes : Slice Node) (left right result : rows.Span)
    (lw rw : rows.RowImages) (backlinks : Slice rows.GuardBacklink) (certificate : generality.Derivation)
    (leftProofs rightProofs : Slice Usize) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : ArenaAt nodes spell term)
    (exact : certificate.equations.val.take certificate.original_count.val =
      SpanRefutation.premises true left right)
    (accepted : rows.check_intersection nodes left right result lw rw = .ok true)
    (covered : rows.check_guard_coverage result lw.guards rw.guards backlinks = .ok true)
    (general : generality.check_generality nodes certificate
      (batch 0#usize lw leftProofs) (batch 1#usize rw rightProofs) = .ok true) (M : Interp) :
    (decode term result).denAt M = (decode term left).denAt M ∩ (decode term right).denAt M := by
  have checked := GuardCoverage.intersection_coverage_spec nodes left right result lw rw backlinks arena accepted
  rw [covered, WP.spec_ok] at checked
  obtain ⟨leftAt, rightAt, _⟩ := checked rfl
  have whole : MeetGenerality term left right lw rw := fun a b head tail =>
    factorizes true nodes certificate leftProofs rightProofs arena leftAt rightAt exact general
      a b ⟨head, tail⟩
  have specification := SpanFusion.intersection_exact_spec nodes left right result lw rw backlinks
    arena whole accepted M
  rw [covered, WP.spec_ok] at specification
  exact specification rfl

/-- A shared result valuation gives exact composition, including the existential middle. -/
theorem composition_exact (nodes : Slice Node) (left right result : rows.Span) (middle : Usize)
    (lw rw : rows.RowImages) (backlinks : Slice rows.GuardBacklink) (certificate : generality.Derivation)
    (leftProofs rightProofs : Slice Usize) {spell : Usize → Sym} {term : Usize → Pat}
    (arena : ArenaAt nodes spell term)
    (exact : certificate.equations.val.take certificate.original_count.val =
      SpanRefutation.premises false left right)
    (accepted : rows.check_composition nodes left right result middle lw rw = .ok true)
    (covered : rows.check_guard_coverage result lw.guards rw.guards backlinks = .ok true)
    (general : generality.check_generality nodes certificate
      (batch 0#usize lw leftProofs) (batch 1#usize rw rightProofs) = .ok true) (M : Interp) :
    (decode term result).denAt M = PRel.comp ((decode term left).denAt M) ((decode term right).denAt M) := by
  have checked := GuardCoverage.composition_coverage_spec nodes left right result middle lw rw backlinks
    arena accepted
  rw [covered, WP.spec_ok] at checked
  obtain ⟨leftAt, rightAt, _⟩ := checked rfl
  have whole : ComposeGenerality term left right lw rw := fun a b shared =>
    factorizes false nodes certificate leftProofs rightProofs arena leftAt rightAt exact general a b shared
  have specification := SpanFusion.composition_exact_spec nodes left right result middle lw rw backlinks
    arena whole accepted M
  rw [covered, WP.spec_ok] at specification
  exact specification rfl

end RwLogVerified.CheckedFusion
