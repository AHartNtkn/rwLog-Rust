import RwLog.SpanLayer.Bridge
import RwLogVerified.Refutation
import RwLogVerified.Rows

open Aeneas Aeneas.Std Result RwLog
open rwlog_certificate rwlog_certificate.refutation

namespace RwLogVerified.SpanRefutation

private def cross (left right : Usize) : Equation :=
  ⟨⟨left, 0#usize⟩, ⟨right, 1#usize⟩⟩

def premises (meet : Bool) (left right : rows.Span) : List Equation :=
  if meet then [cross left.left right.left, cross left.right right.right]
  else [cross left.right right.left]

/-- The extracted endpoint builder supplies exactly the scoped matching
premises of the operation, even when the two spans reuse local slot numbers. -/
theorem span_equations_spec (meet : Bool) (left right : rows.Span) :
    span_equations meet left.left left.right right.left right.right ⦃ equations =>
      equations.val.filterMap id = premises meet left right ⦄ := by
  cases meet <;> simp [span_equations, span_equation, premises, cross, Array.make, WP.spec_ok]

private def assignment (left right : Nat → GTerm) (var : Refutation.Var) : GTerm :=
  if var.1 = 0#usize then left var.2 else right var.2

private theorem cross_holds (term : Usize → Pat) (a b : Nat → GTerm) (l r : Usize) :
    Refutation.Holds term (assignment a b) (cross l r) ↔
      (term l).bind a = (term r).bind b := by
  have distinct : (1#usize : Usize) ≠ 0#usize := by decide
  simp [Refutation.Holds, Refutation.decodeScoped, cross, assignment, Term.rename,
    Term.bind_bind, distinct]

def referenceFusion (meet : Bool) (left right : Span) : Option Span :=
  if meet then left.meet right else left.compose right

private theorem solution_of_reference_match (meet : Bool) (left right : rows.Span)
    (term : Usize → Pat) (inputs : Slice Equation) (exact : inputs.val = premises meet left right)
    (matchExists : (referenceFusion meet (Rows.decode term left) (Rows.decode term right)).isSome = true) :
    ∃ σ : Refutation.Var → GTerm, Refutation.Premises inputs term σ := by
  cases meet with
  | false =>
    have matched := (Span.compose_matches (Rows.decode term left) (Rows.decode term right)).mp
      matchExists
    obtain ⟨a, b, boundary⟩ := matched
    use assignment a b
    intro eqn observed
    simp [exact, premises] at observed
    subst eqn
    exact (cross_holds term a b _ _).mpr boundary
  | true =>
    have matched := (Span.meet_matches (Rows.decode term left) (Rows.decode term right)).mp matchExists
    obtain ⟨a, b, head, tail⟩ := matched
    use assignment a b
    intro eqn observed
    simp [exact, premises] at observed
    rcases observed with same | same <;> subst eqn
    · exact (cross_holds term a b _ _).mpr head
    · exact (cross_holds term a b _ _).mpr tail

private theorem prunes {meet : Bool} {left right : rows.Span} {term : Usize → Pat}
    {inputs : Slice Equation} (exact : inputs.val = premises meet left right)
    (rejected : ¬ ∃ σ : Refutation.Var → GTerm, Refutation.Premises inputs term σ) :
    referenceFusion meet (Rows.decode term left) (Rows.decode term right) = none := by
  cases observed : referenceFusion meet (Rows.decode term left) (Rows.decode term right) with
  | none => rfl
  | some row =>
    have someRow : (referenceFusion meet (Rows.decode term left) (Rows.decode term right)).isSome = true := by
      rw [observed]
      rfl
    exact (rejected (solution_of_reference_match meet left right term inputs exact someRow)).elim

/-- A checked rigid contradiction on the emitted span premises justifies
the pinned normalizer's failure branch. -/
theorem clash_prunes (meet : Bool) (left right : rows.Span) (nodes : Slice Images.Node)
    (inputs : Slice Equation) (tape : Slice EqualityStep) (index : Usize)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : Images.ArenaAt nodes spell term)
    (distinct : Function.Injective spell) (exact : inputs.val = premises meet left right)
    (accepted : check_clash nodes inputs tape index = .ok true) :
    referenceFusion meet (Rows.decode term left) (Rows.decode term right) = none :=
  prunes exact (Refutation.check_clash_sound nodes inputs tape index arena distinct accepted)

/-- A checked occurrence cycle on the same premises also justifies pruning. -/
theorem occurs_prunes (meet : Bool) (left right : rows.Span) (nodes : Slice Images.Node)
    (inputs : Slice Equation) (tape : Slice EqualityStep) (root : ScopedTerm) (path : Slice Link)
    {spell : Usize → Sym} {term : Usize → Pat} (arena : Images.ArenaAt nodes spell term)
    (exact : inputs.val = premises meet left right)
    (accepted : check_occurs nodes inputs tape root path = .ok true) :
    referenceFusion meet (Rows.decode term left) (Rows.decode term right) = none :=
  prunes exact (Refutation.check_occurs_sound nodes inputs tape root path arena accepted)

end RwLogVerified.SpanRefutation
