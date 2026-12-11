import RwLog.Optimized.MsoTree.LabelMismatch

/-! Regularly constrained marked inputs for an ordered MSO label disagreement. -/

namespace RwLog.Optimized.MsoTree

open Formula MacroTree

variable {Symbol : Type} {labels copies₁ copies₂ slots₁ slots₂ size : Nat}
variable (left : Interpretation Symbol labels copies₁ slots₁) (right : Interpretation Symbol labels copies₂ slots₂)

abbrev ComparisonMarks (leftCopies rightCopies : Nat) := leftCopies * 1 + rightCopies * 1

private def leftMark {copies₁ copies₂ : Nat} : Fin (copies₁ * 1) → Fin (ComparisonMarks copies₁ copies₂) :=
  Fin.castAdd (copies₂ * 1)

private def rightMark {copies₁ copies₂ : Nat} : Fin (copies₂ * 1) → Fin (ComparisonMarks copies₁ copies₂) :=
  Fin.natAdd (copies₁ * 1)

def comparisonLeft {copies₁ copies₂ : Nat} (masks : Fin (ComparisonMarks copies₁ copies₂) → Fin size → Bool) :
    Fin (copies₁ * 1) → Fin size → Bool := masks ∘ leftMark

def comparisonRight {copies₁ copies₂ : Nat} (masks : Fin (ComparisonMarks copies₁ copies₂) → Fin size → Bool) :
    Fin (copies₂ * 1) → Fin size → Bool := masks ∘ rightMark

private def combine {copies₁ copies₂ : Nat} (leftMasks : Fin (copies₁ * 1) → Fin size → Bool)
    (rightMasks : Fin (copies₂ * 1) → Fin size → Bool) : Fin (ComparisonMarks copies₁ copies₂) → Fin size → Bool :=
  Fin.addCases (motive := fun _ => Fin size → Bool) leftMasks rightMasks

@[simp] private theorem combine_left {copies₁ copies₂ : Nat} (leftMasks : Fin (copies₁ * 1) → Fin size → Bool)
    (rightMasks : Fin (copies₂ * 1) → Fin size → Bool) : comparisonLeft (combine leftMasks rightMasks) = leftMasks := by
  funext i
  simp only [comparisonLeft, Function.comp_def, combine, leftMark, Fin.addCases_left]

@[simp] private theorem combine_right {copies₁ copies₂ : Nat} (leftMasks : Fin (copies₁ * 1) → Fin size → Bool)
    (rightMasks : Fin (copies₂ * 1) → Fin size → Bool) : comparisonRight (combine leftMasks rightMasks) = rightMasks := by
  funext i
  simp only [comparisonRight, Function.comp_def, combine, rightMark, Fin.addCases_right]

private def tags (copies labels : Nat) : List (Fin copies × Fin labels) :=
  (List.finRange copies).flatMap fun copy => (List.finRange labels).map (copy, ·)

private theorem mem_tags {copies labels : Nat} (tag : Fin copies × Fin labels) : tag ∈ tags copies labels := by
  obtain ⟨copy, label⟩ := tag
  exact List.mem_flatMap.mpr ⟨copy, List.mem_finRange _, List.mem_map.mpr ⟨label, List.mem_finRange _, rfl⟩⟩

private def distinctTags (copies₁ copies₂ labels : Nat) : List ((Fin copies₁ × Fin labels) × (Fin copies₂ × Fin labels)) :=
  (tags copies₁ labels).flatMap fun first => ((tags copies₂ labels).filter (fun second => first.2 != second.2)).map (first, ·)

private theorem mem_distinctTags {copies₁ copies₂ labels : Nat} (first : Fin copies₁ × Fin labels) (second : Fin copies₂ × Fin labels) :
    (first, second) ∈ distinctTags copies₁ copies₂ labels ↔ first.2 ≠ second.2 := by
  simp [distinctTags, mem_tags]

private def pairFormula (first : Fin copies₁ × Fin labels) (second : Fin copies₂ × Fin labels) :
    Formula Symbol 0 (ComparisonMarks copies₁ copies₂) :=
  .chooseNode (.chooseNode (.both
    ((left.predecessorMarks first.1 first.2).rename (fun _ => (1 : Fin 2)) leftMark)
    ((right.predecessorMarks second.1 second.2).rename (fun _ => (0 : Fin 2)) rightMark)))

private theorem pairFormula_exact (first : Fin copies₁ × Fin labels) (second : Fin copies₂ × Fin labels)
    (input : Input Symbol size) (masks : Fin (ComparisonMarks copies₁ copies₂) → Fin size → Bool) :
    (pairFormula left right first second).Holds input Fin.elim0 masks ↔ ∃ x y : Fin size,
      (left.predecessorMarks first.1 first.2).Holds input (Fin.cons x Fin.elim0) (comparisonLeft masks) ∧
      (right.predecessorMarks second.1 second.2).Holds input (Fin.cons y Fin.elim0) (comparisonRight masks) := by
  simp only [pairFormula, Holds]
  refine exists_congr fun x => exists_congr fun y => ?_
  have firstNode : (Fin.cons y (Fin.cons x Fin.elim0)) ∘ (fun _ : Fin 1 => (1 : Fin 2)) = Fin.cons x Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun impossible => impossible.elim0) i
  have secondNode : (Fin.cons y (Fin.cons x Fin.elim0)) ∘ (fun _ : Fin 1 => (0 : Fin 2)) = Fin.cons y Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun impossible => impossible.elim0) i
  simp only [← holdsOn_input, holdsOn_rename, firstNode, secondNode, comparisonLeft, comparisonRight]

/-- The marked language guesses one differently labeled output vertex from each interpretation. -/
def markedLabelWitness : Formula Symbol 0 (ComparisonMarks copies₁ copies₂) :=
  anyOf ((distinctTags copies₁ copies₂ labels).map (fun (first, second) => pairFormula left right first second))

theorem markedLabelWitness_exact (input : Input Symbol size) (masks : Fin (ComparisonMarks copies₁ copies₂) → Fin size → Bool) :
    (markedLabelWitness left right).Holds input Fin.elim0 masks ↔
      ∃ (first : Vertex copies₁ size) (second : Vertex copies₂ size) (firstName secondName : Fin labels),
        firstName ≠ secondName ∧
        (left.predecessorMarks first.1 firstName).Holds input (Fin.cons first.2 Fin.elim0) (comparisonLeft masks) ∧
        (right.predecessorMarks second.1 secondName).Holds input (Fin.cons second.2 Fin.elim0) (comparisonRight masks) := by
  rw [markedLabelWitness, ← holdsOn_input, holdsOn_anyOf]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨first, second⟩, members, rfl⟩, holds⟩
    obtain ⟨x, y, before, after⟩ := (pairFormula_exact left right first second input masks).mp
      ((holdsOn_input input _ _ _).mp holds)
    exact ⟨(first.1, x), (second.1, y), first.2, second.2, (mem_distinctTags first second).mp members, before, after⟩
  · rintro ⟨⟨firstCopy, x⟩, ⟨secondCopy, y⟩, a, b, differs, before, after⟩
    refine ⟨_, ⟨((firstCopy, a), (secondCopy, b)), (mem_distinctTags _ _).mpr differs, rfl⟩, ?_⟩
    exact (holdsOn_input input _ _ _).mpr ((pairFormula_exact left right _ _ input masks).mpr ⟨x, y, before, after⟩)

/-- Equality of the two predecessor-mark counts aligns the guessed vertices at the same preorder position. -/
def alignedMarks (masks : Fin (ComparisonMarks copies₁ copies₂) → Fin size → Bool) : Prop :=
  predecessorMarkCount (comparisonLeft masks) = predecessorMarkCount (comparisonRight masks)

theorem reconstructed_marked_mismatch {input : Input Symbol size}
    {firstGraph : Relations labels copies₁ slots₁ size} {secondGraph : Relations labels copies₂ slots₂ size}
    (firstInterprets : Interprets left input firstGraph) (secondInterprets : Interprets right input secondGraph)
    {arity : Fin labels → Nat} {first second : Tree arity}
    (firstBuilt : firstGraph.reconstruct arity = some first) (secondBuilt : secondGraph.reconstruct arity = some second) :
    first ≠ second ↔ first.addresses.length ≠ second.addresses.length ∨
      ∃ masks, (markedLabelWitness left right).Holds input Fin.elim0 masks ∧ alignedMarks masks := by
  rw [left.markedDifference_exact right firstInterprets secondInterprets firstBuilt secondBuilt]
  apply or_congr_right
  constructor
  · rintro ⟨x, y, a, b, leftMasks, rightMasks, unequal, before, after, aligned⟩
    refine ⟨combine leftMasks rightMasks, (markedLabelWitness_exact left right input _).mpr ⟨x, y, a, b, unequal, ?_, ?_⟩, ?_⟩
    · simpa only [combine_left] using before
    · simpa only [combine_right] using after
    · simpa only [alignedMarks, combine_left, combine_right] using aligned
  · rintro ⟨masks, holds, aligned⟩
    obtain ⟨x, y, a, b, unequal, before, after⟩ := (markedLabelWitness_exact left right input masks).mp holds
    exact ⟨x, y, a, b, comparisonLeft masks, comparisonRight masks, unequal, before, after, aligned⟩

end RwLog.Optimized.MsoTree
