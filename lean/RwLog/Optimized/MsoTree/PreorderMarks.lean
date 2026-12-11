import RwLog.Optimized.MsoTree.PreorderCount

/-! Pull back exact marks for the predecessors of one named output vertex. -/

namespace RwLog.Optimized.MsoTree

open Formula

namespace Formula

private def agrees {Symbol : Type} {nodes sets : Nat} (left right : Formula Symbol nodes sets) : Formula Symbol nodes sets :=
  .both (implies left right) (implies right left)

private theorem holdsOn_agrees {Symbol Node : Type} {nodes sets : Nat} (left right : Formula Symbol nodes sets)
    (graph : RelationalStructure Symbol Node) (values : Fin nodes → Node) (masks : Fin sets → Node → Bool) :
    (agrees left right).HoldsOn graph values masks ↔ (left.HoldsOn graph values masks ↔ right.HoldsOn graph values masks) := by
  simp only [agrees, HoldsOn, holdsOn_implies, iff_def]

private def hasLabel (labels : Nat) : Formula (Fin labels) 1 0 :=
  anyOf ((List.finRange labels).map (fun label => .labeled label 0))

private theorem hasLabel_exact {labels copies slots size : Nat} (output : Relations labels copies slots size)
    (node : Vertex copies size) : (hasLabel labels).HoldsOn output.structure (Fin.cons node Fin.elim0) Fin.elim0 ↔
      output.Active node := by
  rw [hasLabel, holdsOn_anyOf]
  simp only [List.mem_map, List.mem_finRange, true_and]
  exact ⟨fun ⟨_, ⟨label, rfl⟩, holds⟩ => ⟨label, holds⟩, fun ⟨label, holds⟩ => ⟨_, ⟨label, rfl⟩, holds⟩⟩

private def predecessorSet {labels : Nat} (slots : Nat) (name : Fin labels) : Formula (Fin labels) 1 1 :=
  .both (.labeled name 0) (everyNode (agrees (.member 0 0)
    ((preorderBefore (sets := 0) slots (0 : Fin 2) 1).rename id Fin.elim0)))

private theorem predecessorSet_exact {labels copies slots size : Nat} (output : Relations labels copies slots size)
    (node : Vertex copies size) (name : Fin labels) (masks : Fin 1 → Vertex copies size → Bool) :
    (predecessorSet slots name).HoldsOn output.structure (Fin.cons node Fin.elim0) masks ↔
      output.label node name = true ∧ ∀ candidate, output.Active candidate →
        (masks 0 candidate = true ↔ candidate ∈ output.preorderPredecessors node) := by
  classical
  rw [predecessorSet, HoldsOn, holdsOn_everyNode]
  have marks : masks ∘ (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 := funext fun j => j.elim0
  simp only [holdsOn_agrees, HoldsOn, holdsOn_rename, Function.comp_id, marks, Fin.cons_zero, Relations.structure]
  apply and_congr_right
  intro _
  refine forall_congr' fun candidate => imp_congr_right fun active => ?_
  simp only [Relations.preorderPredecessors, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right active]
  rfl

end Formula

variable {Symbol : Type} {labels copies slots size : Nat} (spec : Interpretation Symbol labels copies slots)

private def Interpretation.onlyActiveMarks : Formula Symbol 1 (copies * 1) :=
  everyNode (everyFin copies fun copy => implies (.member 0 (setSlot (0 : Fin 1) copy))
    ((spec.pullback (Formula.hasLabel labels) (fun _ => copy)).rename (fun _ => 0) Fin.elim0))

private theorem Interpretation.onlyActiveMarks_exact {input : Input Symbol size} {output : Relations labels copies slots size}
    (interpreted : Interprets spec input output) (target : Fin size) (masks : Fin (copies * 1) → Fin size → Bool) :
    spec.onlyActiveMarks.Holds input (Fin.cons target Fin.elim0) masks ↔
      ∀ vertex, masksOn masks 0 vertex = true → output.Active vertex := by
  rw [← Formula.holdsOn_input, onlyActiveMarks, holdsOn_everyNode]
  simp only [holdsOn_everyFin, holdsOn_implies, HoldsOn, holdsOn_rename, Fin.cons_zero, Input.structure, true_implies]
  have active (node : Fin size) (copy : Fin copies) :
      (spec.pullback (Formula.hasLabel labels) (fun _ => copy)).HoldsOn input.structure
          ((Fin.cons node (Fin.cons target Fin.elim0)) ∘ (fun _ : Fin 1 => 0)) (masks ∘ Fin.elim0) ↔
        output.Active (copy, node) := by
    rw [spec.pullback_exact interpreted]
    have fixed : (fun _ : Fin 1 => (copy, node)) = Fin.cons (copy, node) Fin.elim0 := by
      funext index
      exact Fin.cases rfl (fun impossible => impossible.elim0) index
    change (Formula.hasLabel labels).HoldsOn output.structure (fun _ => (copy, node)) (masksOn (masks ∘ Fin.elim0)) ↔ _
    rw [fixed, show masksOn (masks ∘ Fin.elim0) = Fin.elim0 from funext fun j => j.elim0, Formula.hasLabel_exact]
  exact ⟨fun good ⟨copy, node⟩ marked => (active node copy).mp (good node copy marked),
    fun good node copy marked => (active node copy).mpr (good (copy, node) marked)⟩

/-- One input mark per copy names precisely the output vertices before the selected labeled node. -/
def Interpretation.predecessorMarks (selected : Fin copies) (name : Fin labels) : Formula Symbol 1 (copies * 1) :=
  .both (spec.pullback (Formula.predecessorSet slots name) (fun _ => selected)) spec.onlyActiveMarks

theorem Interpretation.predecessorMarks_exact {input : Input Symbol size} {output : Relations labels copies slots size}
    (interpreted : Interprets spec input output) (selected : Fin copies) (name : Fin labels) (target : Fin size)
    (masks : Fin (copies * 1) → Fin size → Bool) :
    (spec.predecessorMarks selected name).Holds input (Fin.cons target Fin.elim0) masks ↔
      output.label (selected, target) name = true ∧
        ∀ vertex, masksOn masks 0 vertex = true ↔ vertex ∈ output.preorderPredecessors (selected, target) := by
  classical
  rw [predecessorMarks, Holds, spec.onlyActiveMarks_exact interpreted, ← Formula.holdsOn_input, spec.pullback_exact interpreted]
  have chosen : (fun i : Fin 1 => (selected, Fin.cons (α := fun _ : Fin 1 => Fin size) target Fin.elim0 i)) = Fin.cons (α := fun _ => Vertex copies size) (selected, target) Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun impossible => impossible.elim0) i
  rw [chosen, Formula.predecessorSet_exact, and_assoc]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨exactActive, onlyActive⟩ vertex
    constructor
    · intro marked
      exact (exactActive vertex (onlyActive vertex marked)).mp marked
    · intro present
      exact (exactActive vertex (Finset.mem_filter.mp present).2.1).mpr present
  · intro exactAll
    exact ⟨fun vertex _ => exactAll vertex, fun vertex marked => (Finset.mem_filter.mp ((exactAll vertex).mp marked)).2.1⟩

end RwLog.Optimized.MsoTree
