import RwLog.Optimized.MsoTree.Domain

/-! Exact inclusion and equality of regular tree domains. -/

namespace RwLog.Optimized.MsoTree

open MacroTree

variable {Symbol : Type} {arity : Symbol → Nat}

def FiniteMachine.isSubset [Fintype Symbol] (left right : FiniteMachine arity) : Bool :=
  (left.meet right.complement).empty

theorem FiniteMachine.isSubset_exact [Fintype Symbol] (left right : FiniteMachine arity) :
    left.isSubset right = true ↔ ∀ tree, left.accepts tree = true → right.accepts tree = true := by
  rw [isSubset, FiniteMachine.empty_exact]
  simp only [FiniteMachine.accepts_meet, FiniteMachine.accepts_complement, Bool.and_eq_false_iff,
    Bool.not_eq_false']
  exact forall_congr' fun tree => by cases left.accepts tree <;> cases right.accepts tree <;> simp

def FiniteMachine.sameLanguage [Fintype Symbol] (left right : FiniteMachine arity) : Bool :=
  left.isSubset right && right.isSubset left

theorem FiniteMachine.sameLanguage_exact [Fintype Symbol] (left right : FiniteMachine arity) :
    left.sameLanguage right = true ↔ ∀ tree, left.accepts tree = right.accepts tree := by
  rw [sameLanguage, Bool.and_eq_true, left.isSubset_exact, right.isSubset_exact]
  exact ⟨fun ⟨forward, backward⟩ tree => Bool.eq_iff_iff.2 ⟨forward tree, backward tree⟩,
    fun equal => ⟨fun tree present => (equal tree) ▸ present, fun tree present => (equal tree).symm ▸ present⟩⟩

def Interpretation.compileDomain [DecidableEq Symbol] {labels copies slots : Nat}
    (spec : Interpretation Symbol labels copies slots) : FiniteMachine arity := spec.domain.compileSimplified arity

theorem Interpretation.compileDomain_exact [DecidableEq Symbol] {labels copies slots : Nat}
    (spec : Interpretation Symbol labels copies slots) (tree : Tree arity) :
    spec.compileDomain.accepts tree = true ↔ ∃ graph, spec.evaluate tree.flatten = some graph := by
  rw [compileDomain, Formula.compileSimplified_exact, ← Formula.holds_flatten]
  have evaluated := spec.evaluate_spec tree.flatten
  cases found : spec.evaluate tree.flatten with
  | none =>
    rw [found] at evaluated
    exact ⟨fun accepted => (evaluated accepted).elim, by simp⟩
  | some graph =>
    rw [found] at evaluated
    exact ⟨fun _ => ⟨graph, rfl⟩, fun _ => evaluated.1⟩

def Interpretation.sameDomain [Fintype Symbol] [DecidableEq Symbol]
    {leftLabels leftCopies leftSlots rightLabels rightCopies rightSlots : Nat}
    (left : Interpretation Symbol leftLabels leftCopies leftSlots) (right : Interpretation Symbol rightLabels rightCopies rightSlots)
    (arity : Symbol → Nat) : Bool :=
  (left.compileDomain (arity := arity)).sameLanguage right.compileDomain

theorem Interpretation.sameDomain_exact [Fintype Symbol] [DecidableEq Symbol]
    {leftLabels leftCopies leftSlots rightLabels rightCopies rightSlots : Nat}
    (left : Interpretation Symbol leftLabels leftCopies leftSlots) (right : Interpretation Symbol rightLabels rightCopies rightSlots) :
    left.sameDomain right arity = true ↔ ∀ tree : Tree arity,
      (∃ graph, left.evaluate tree.flatten = some graph) ↔ ∃ graph, right.evaluate tree.flatten = some graph := by
  rw [sameDomain, FiniteMachine.sameLanguage_exact]
  refine forall_congr' fun tree => ?_
  rw [← left.compileDomain_exact tree, ← right.compileDomain_exact tree, Bool.eq_iff_iff]

private def fullDomain : Interpretation Unit 1 0 0 where
  domain := .truth
  label copy := copy.elim0
  child copy := copy.elim0

#guard fullDomain.sameDomain fullDomain (fun _ => 0)
#guard !(fullDomain.sameDomain { fullDomain with domain := .negate .truth } (fun _ => 0))

end RwLog.Optimized.MsoTree
