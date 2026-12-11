import RwLog.Trusted.Semantics

/-! # Finite circuits of equality-linked tree pair alternatives -/

namespace RwLog.Optimized.TreePair

inductive Mode where
  | independent
  | linked

inductive Operation where
  | union
  | intersection

def clause (mode : Mode) (left right : Set GTerm) : PRel :=
  {pair | pair.1 ∈ left ∧ pair.2 ∈ right ∧
    match mode with
    | .independent => True
    | .linked => pair.1 = pair.2}

def combine (operation : Operation) (left right : PRel) : PRel :=
  match operation with
  | .union => left ∪ right
  | .intersection => left ∩ right

/-- Each leaf has its own endpoint domains and equality rule. A gate
combines relations over the same two ground endpoints. -/
inductive Family where
  | empty
  | leaf (mode : Mode) (left right : Set GTerm)
  | gate (operation : Operation) (left right : Family)

def Family.den : Family → PRel
  | .empty => ∅
  | .leaf mode left right => clause mode left right
  | .gate op left right => combine op left.den right.den

def Family.nodes : Family → Nat
  | .empty | .leaf .. => 1
  | .gate _ left right => 1 + left.nodes + right.nodes

def Family.depth : Family → Nat
  | .empty | .leaf .. => 1
  | .gate _ left right => 1 + max left.depth right.depth

theorem Family.gate_union_exact (left right : Family) :
    (Family.gate .union left right).den = left.den ∪ right.den := rfl

theorem Family.gate_intersection_exact (left right : Family) :
    (Family.gate .intersection left right).den = left.den ∩ right.den := rfl

def leftProjection (relation : PRel) : Set GTerm := {term | ∃ other, (term, other) ∈ relation}
def rightProjection (relation : PRel) : Set GTerm := {term | ∃ other, (other, term) ∈ relation}

/-- The diagonal and square over the same domain have identical endpoint projections. -/
theorem diagonal_square_projections (domain : Set GTerm) :
    leftProjection (clause .linked domain domain) = leftProjection (clause .independent domain domain) ∧
    rightProjection (clause .linked domain domain) = rightProjection (clause .independent domain domain) := by
  constructor
  · ext term
    change (∃ other, term ∈ domain ∧ other ∈ domain ∧ term = other) ↔
      ∃ other, term ∈ domain ∧ other ∈ domain ∧ True
    exact ⟨fun ⟨other, left, right, _⟩ => ⟨other, left, right, trivial⟩,
      fun ⟨_, left, _, _⟩ => ⟨term, left, left, rfl⟩⟩
  · ext term
    change (∃ other, other ∈ domain ∧ term ∈ domain ∧ other = term) ↔
      ∃ other, other ∈ domain ∧ term ∈ domain ∧ True
    exact ⟨fun ⟨other, left, right, _⟩ => ⟨other, left, right, trivial⟩,
      fun ⟨_, _, right, _⟩ => ⟨term, right, right, rfl⟩⟩

/-- Distinct members of the domain witness the difference between the square
and the shared-variable diagonal. -/
theorem diagonal_square_separated (domain : Set GTerm) {left right : GTerm}
    (hl : left ∈ domain) (hr : right ∈ domain) (hne : left ≠ right) :
    (left, right) ∈ clause .independent domain domain ∧ (left, right) ∉ clause .linked domain domain :=
  ⟨⟨hl, hr, trivial⟩, fun h => hne h.2.2⟩

end RwLog.Optimized.TreePair
