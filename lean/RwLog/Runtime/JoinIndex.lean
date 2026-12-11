import RwLog.Trusted.Syntax

namespace RwLog.Runtime

/-- An absent column and a variable at the root both leave the head open. -/
inductive HeadKey where
  | openSlot
  | symbol (name : Sym)
  | application
  deriving DecidableEq

namespace HeadKey

def ofColumn : Option Pat → HeadKey
  | some (.sym name) => .symbol name
  | some (.app _ _) => .application
  | _ => .openSlot

def Compatible (left right : HeadKey) : Prop :=
  left = .openSlot ∨ right = .openSlot ∨ left = right

/-- Any pair that can produce a common value is in the exact-head or open
bucket on the opposite side. An open arrival needs the entire prefix. -/
theorem compatible_of_bind_eq {left right : Pat} {σ τ : Nat → GTerm}
    (same : left.bind σ = right.bind τ) :
    Compatible (ofColumn (some left)) (ofColumn (some right)) := by
  cases left <;> cases right <;> simp_all [Compatible, ofColumn]

def ColumnHolds (column : Option Pat) (σ : Nat → GTerm) (value : GTerm) : Prop :=
  ∀ pattern, column = some pattern → pattern.bind σ = value

theorem compatible_of_common_column {left right : Option Pat} {σ τ : Nat → GTerm}
    {value : GTerm} (hl : ColumnHolds left σ value) (hr : ColumnHolds right τ value) :
    Compatible (ofColumn left) (ofColumn right) := by
  cases left with
  | none => exact Or.inl rfl
  | some l =>
    cases right with
    | none => exact Or.inr (Or.inl rfl)
    | some r => exact compatible_of_bind_eq ((hl l rfl).trans (hr r rfl).symm)

end HeadKey
end RwLog.Runtime
