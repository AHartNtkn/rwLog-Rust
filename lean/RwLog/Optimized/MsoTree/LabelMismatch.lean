import RwLog.Optimized.MsoTree.PreorderMarks

/-! Exact marker-count constraints for a disagreement at one ordered output position. -/

namespace RwLog.Optimized.MsoTree

open MacroTree

variable {copies size : Nat}

/-- Count all input marks across copies. Marks for inactive output vertices are ruled out by the formula. -/
def predecessorMarkCount (masks : Fin (copies * 1) → Fin size → Bool) : Nat :=
  (Finset.univ.filter (fun vertex : Vertex copies size => masksOn masks 0 vertex)).card

private def marksOf (vertices : Finset (Vertex copies size)) : Fin (copies * 1) → Fin size → Bool :=
  fun mark node => decide ((mark.cast (Nat.mul_one copies), node) ∈ vertices)

private theorem marksOf_exact (vertices : Finset (Vertex copies size)) (vertex : Vertex copies size) :
    masksOn (marksOf vertices) 0 vertex = true ↔ vertex ∈ vertices := by
  obtain ⟨copy, node⟩ := vertex
  have index : (setSlot (0 : Fin 1) copy).cast (Nat.mul_one copies) = copy := by
    apply Fin.ext
    simp [setSlot]
  simp only [masksOn, marksOf, index, decide_eq_true_eq]

variable {Symbol : Type} {labels slots : Nat} (spec : Interpretation Symbol labels copies slots)

private theorem predecessorMarkCount_eq {masks : Fin (copies * 1) → Fin size → Bool}
    (vertices : Finset (Vertex copies size))
    (exact : ∀ vertex, masksOn masks 0 vertex = true ↔ vertex ∈ vertices) : predecessorMarkCount masks = vertices.card := by
  unfold predecessorMarkCount
  congr 1
  ext vertex
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, exact]

theorem Interpretation.predecessorMarks_count {input : Input Symbol size} {output : Relations labels copies slots size}
    (interpreted : Interprets spec input output) (selected : Vertex copies size) (name : Fin labels)
    (masks : Fin (copies * 1) → Fin size → Bool)
    (holds : (spec.predecessorMarks selected.1 name).Holds input (Fin.cons selected.2 Fin.elim0) masks) :
    predecessorMarkCount masks = (output.preorderPredecessors selected).card :=
  predecessorMarkCount_eq _ ((spec.predecessorMarks_exact interpreted selected.1 name selected.2 masks).mp holds).2

variable {otherCopies otherSlots : Nat} (other : Interpretation Symbol labels otherCopies otherSlots)

/-- A size mismatch or a marked label mismatch at an equal preorder position distinguishes two ranked outputs. -/
theorem Interpretation.markedDifference_exact {input : Input Symbol size}
    {leftGraph : Relations labels copies slots size} {rightGraph : Relations labels otherCopies otherSlots size}
    (leftInterprets : Interprets spec input leftGraph) (rightInterprets : Interprets other input rightGraph)
    {arity : Fin labels → Nat} {left right : Tree arity}
    (leftBuilt : leftGraph.reconstruct arity = some left) (rightBuilt : rightGraph.reconstruct arity = some right) :
    left ≠ right ↔ left.addresses.length ≠ right.addresses.length ∨
      ∃ (first : Vertex copies size) (second : Vertex otherCopies size) (firstName secondName : Fin labels)
         (leftMarks : Fin (copies * 1) → Fin size → Bool) (rightMarks : Fin (otherCopies * 1) → Fin size → Bool),
        firstName ≠ secondName ∧
        (spec.predecessorMarks first.1 firstName).Holds input (Fin.cons first.2 Fin.elim0) leftMarks ∧
        (other.predecessorMarks second.1 secondName).Holds input (Fin.cons second.2 Fin.elim0) rightMarks ∧
        predecessorMarkCount leftMarks = predecessorMarkCount rightMarks := by
  obtain ⟨firstRoot, firstRootCheck, firstView⟩ := leftGraph.reconstruct_finiteView leftBuilt
  obtain ⟨secondRoot, secondRootCheck, secondView⟩ := rightGraph.reconstruct_finiteView rightBuilt
  rw [leftGraph.reconstruct_difference rightGraph firstRootCheck secondRootCheck leftBuilt rightBuilt]
  apply or_congr_right
  constructor
  · rintro ⟨i, j, a, b, positions, firstLabel, secondLabel, unequal⟩
    let first := leftGraph.atIndex firstRoot left i
    let second := rightGraph.atIndex secondRoot right j
    let leftMarks := marksOf (leftGraph.preorderPredecessors first)
    let rightMarks := marksOf (rightGraph.preorderPredecessors second)
    refine ⟨first, second, a, b, leftMarks, rightMarks, unequal, ?_, ?_, ?_⟩
    · exact (spec.predecessorMarks_exact leftInterprets first.1 a first.2 leftMarks).mpr
        ⟨firstLabel, marksOf_exact _⟩
    · exact (other.predecessorMarks_exact rightInterprets second.1 b second.2 rightMarks).mpr
        ⟨secondLabel, marksOf_exact _⟩
    · exact (predecessorMarkCount_eq _ (marksOf_exact _)).trans (positions.trans (predecessorMarkCount_eq _ (marksOf_exact _)).symm)
  · rintro ⟨first, second, a, b, leftMarks, rightMarks, different, leftHolds, rightHolds, aligned⟩
    obtain ⟨firstLabel, exactLeft⟩ := (spec.predecessorMarks_exact leftInterprets first.1 a first.2 leftMarks).mp leftHolds
    obtain ⟨secondLabel, exactRight⟩ := (other.predecessorMarks_exact rightInterprets second.1 b second.2 rightMarks).mp rightHolds
    obtain ⟨i, rfl⟩ := firstView.covers first ⟨a, firstLabel⟩
    obtain ⟨j, rfl⟩ := secondView.covers second ⟨b, secondLabel⟩
    exact ⟨i, j, a, b, (predecessorMarkCount_eq _ exactLeft).symm.trans (aligned.trans (predecessorMarkCount_eq _ exactRight)),
      firstLabel, secondLabel, different⟩

end RwLog.Optimized.MsoTree
