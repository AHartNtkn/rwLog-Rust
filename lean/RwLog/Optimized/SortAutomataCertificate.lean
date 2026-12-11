import RwLog.Optimized.SortAutomata

/-!
# Checked finite tables for explicit sort automata

A proposed table carries a projection of its states into the source
compiler's state space. Checking the projection needs only the proposed
states and their ordered application pairs. It can certify a closed
reachable subset without enumerating the full source carrier.
-/

namespace RwLog.Optimized.SortAutomata

open RwLog.Optimized.TreeAutomata (Automaton)

variable {Candidate : Type}

/-- The default and the union of both finite symbol sets account for the
entire open alphabet. -/
def Projects (sorts : Sorts) (sort : Name) (candidate : Automaton Candidate)
    (project : Candidate → State sorts) : Prop :=
  let source := automaton sorts sort
  project (candidate.atom none) = source.atom none ∧
    (∀ symbol ∈ candidate.tracked ∪ source.tracked,
      project (candidate.symbol symbol) = source.symbol symbol) ∧
    (∀ left right, project (candidate.apply left right) =
      source.apply (project left) (project right)) ∧
    (∀ state, candidate.accepting state = source.accepting (project state))

theorem Projects.symbol {sorts : Sorts} {sort : Name} {candidate : Automaton Candidate}
    {project : Candidate → State sorts} (h : Projects sorts sort candidate project) (symbol : Sym) :
    project (candidate.symbol symbol) = (automaton sorts sort).symbol symbol := by
  let source := automaton sorts sort
  by_cases known : symbol ∈ candidate.tracked ∪ source.tracked
  · exact h.2.1 symbol known
  · obtain ⟨hc, hs⟩ := Finset.notMem_union.mp known
    rw [candidate.symbol_untracked hc, source.symbol_untracked hs]
    exact h.1

theorem Projects.run {sorts : Sorts} {sort : Name} {candidate : Automaton Candidate}
    {project : Candidate → State sorts} (h : Projects sorts sort candidate project) (term : GTerm) :
    project (candidate.run term) = (automaton sorts sort).run term := by
  induction term with
  | var impossible => nomatch impossible
  | sym symbol => exact h.symbol symbol
  | app left right hl hr =>
    change project (candidate.apply (candidate.run left) (candidate.run right)) =
      (automaton sorts sort).apply ((automaton sorts sort).run left) ((automaton sorts sort).run right)
    rw [h.2.2.1, hl, hr]

theorem Projects.accepts {sorts : Sorts} {sort : Name} {candidate : Automaton Candidate}
    {project : Candidate → State sorts} (h : Projects sorts sort candidate project) (term : GTerm) :
    candidate.accepts term = (automaton sorts sort).accepts term := by
  unfold Automaton.accepts
  rw [h.2.2.2, h.run]

variable [Fintype Candidate]

/-- Refusal depends on the proposed carrier, unsupported declarations, or a
failed transition check. The source compiler's theoretical carrier is
never enumerated by this checker. -/
def checkProjection (sorts : Sorts) (sort : Name) (candidate : Automaton Candidate)
    (project : Candidate → State sorts) (stateCap : Nat) : Bool :=
  if Fintype.card Candidate ≤ stateCap && explicit sorts then
    let source := automaton sorts sort
    decide (project (candidate.atom none) = source.atom none ∧
      (∀ symbol ∈ candidate.tracked ∪ source.tracked,
        project (candidate.symbol symbol) = source.symbol symbol) ∧
      (∀ left right, project (candidate.apply left right) =
        source.apply (project left) (project right)) ∧
      (∀ state, candidate.accepting state = source.accepting (project state)))
  else false

theorem checkProjection_iff (sorts : Sorts) (sort : Name) (candidate : Automaton Candidate)
    (project : Candidate → State sorts) (stateCap : Nat) :
    checkProjection sorts sort candidate project stateCap = true ↔
      Fintype.card Candidate ≤ stateCap ∧ explicit sorts = true ∧ Projects sorts sort candidate project := by
  unfold checkProjection Projects
  simp [and_assoc]

theorem checkProjection_exact {sorts : Sorts} {sort : Name} {candidate : Automaton Candidate}
    {project : Candidate → State sorts} {stateCap : Nat}
    (h : checkProjection sorts sort candidate project stateCap = true) (term : GTerm) :
    candidate.accepts term = true ↔ sorts.Mem sort term := by
  obtain ⟨_, he, hp⟩ := (checkProjection_iff sorts sort candidate project stateCap).mp h
  rw [hp.accepts]
  exact accepts_exact (explicit_sound he) sort term

def checkDense {states : Nat} (sorts : Sorts) (sort : Name)
    (candidate : TreeAutomata.DenseRows states) (project : Vector (State sorts) states)
    (stateCap : Nat) : Bool :=
  checkProjection sorts sort candidate.automaton project.get stateCap

theorem checkDense_exact {states : Nat} {sorts : Sorts} {sort : Name}
    {candidate : TreeAutomata.DenseRows states} {project : Vector (State sorts) states}
    {stateCap : Nat} (h : checkDense sorts sort candidate project stateCap = true) (term : GTerm) :
    candidate.automaton.accepts term = true ↔ sorts.Mem sort term :=
  checkProjection_exact h term

theorem checkDense_empty_iff {states : Nat} {sorts : Sorts} {sort : Name}
    {candidate : TreeAutomata.DenseRows states} {project : Vector (State sorts) states}
    {stateCap : Nat} (h : checkDense sorts sort candidate project stateCap = true) :
    candidate.automaton.isEmpty = true ↔ ∀ term, ¬ sorts.Mem sort term := by
  rw [candidate.automaton.isEmpty_iff]
  exact forall_congr' fun term => by
    rw [← checkDense_exact h term]
    cases candidate.automaton.accepts term <;> simp

namespace CertificateExamples

private def cycle : Sorts := [("loop", ⟨[("s", [some "loop"])], none⟩)]

private def candidate : Automaton (Bool × Fin 3) where
  tracked := {"s"}
  atom symbol := (symbol.isSome, 0)
  apply left _ := (left.1, ⟨min (left.2.val + 1) 2, (Nat.min_le_right _ _).trans_lt (by decide)⟩)
  accepting _ := false

private def project (state : Bool × Fin 3) : State cycle :=
  (if state.1 then headClass cycle "s" else none,
    boundedArity cycle state.2.val, if state.2.val = 0 then Finset.univ else ∅)

theorem smaller_certificate_checks : checkProjection cycle "loop" candidate project 6 = true := by decide
theorem smaller_certificate_declines : checkProjection cycle "loop" candidate project 5 = false := by decide
theorem smaller_than_source_carrier : Fintype.card (Bool × Fin 3) < stateCount cycle := by decide

end CertificateExamples

end RwLog.Optimized.SortAutomata
