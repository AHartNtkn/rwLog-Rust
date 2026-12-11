import RwLog.Optimized.SortAutomata
import RwLog.Optimized.TreeCardinality

/-!
# Checked well-formedness for explicit recursive sorts

Named sort intersections share the automaton's carrier and transition
functions. Choosing a subset of names only changes its accepting states.
Undeclared names make the intersection empty, and duplicate references
do not change membership. An allowance bounds both the state carrier
and the number of subsets checked.
-/

namespace RwLog.Optimized.SortAutomata

open TreeAutomata (Automaton)
open TreeAutomata.Cardinality (admissible admissibleFrom admissible_iff)

def intersection (sorts : Sorts) (names : Finset Name) : Automaton (State sorts) :=
  { automaton sorts "" with
    accepting := fun state => decide (∀ name ∈ names, readSort sorts state name = true) }

theorem intersection_run (sorts : Sorts) (names : Finset Name) (term : GTerm) :
    (intersection sorts names).run term = (automaton sorts "").run term := by
  induction term with
  | var impossible => nomatch impossible
  | sym name => rfl
  | app left right hl hr =>
    simp only [Automaton.run, hl, hr]
    rfl

theorem intersection_accepts {sorts : Sorts} (he : Explicit sorts)
    (names : Finset Name) (term : GTerm) :
    (intersection sorts names).accepts term = true ↔ ∀ name ∈ names, sorts.Mem name term := by
  unfold Automaton.accepts
  rw [intersection_run]
  change decide (∀ name ∈ names, readSort sorts ((automaton sorts "").run term) name = true) = true ↔ _
  simp only [decide_eq_true_eq]
  exact forall_congr' fun name => imp_congr_right fun _ =>
    readSort_exact he (run_at he "" term) name term (groundSpine_eq term)

/-- The admissible cardinalities for a source sort intersection. -/
def ValidSet (members : Set GTerm) : Prop :=
  members = ∅ ∨ (∃ term, members = {term}) ∨ members.Infinite

theorem intersection_admissible {sorts : Sorts} (he : Explicit sorts) (names : Finset Name) :
    admissible (intersection sorts names) = true ↔
      ValidSet {term | ∀ name ∈ names, sorts.Mem name term} := by
  have hlang : (intersection sorts names).language = {term | ∀ name ∈ names, sorts.Mem name term} :=
    Set.ext (intersection_accepts he names)
  simpa only [hlang, ValidSet] using admissible_iff (intersection sorts names)

def declared (sorts : Sorts) : Finset Name := (sorts.map Prod.fst).toFinset

private theorem undeclared_not_mem {sorts : Sorts} {name : Name} {term : GTerm}
    (outside : name ∉ declared sorts) : ¬sorts.Mem name term := by
  have hnone : sorts.lookup name = none := by
    apply List.lookup_eq_none_iff.mpr
    intro row hrow
    apply bne_iff_ne.mpr
    intro he
    apply outside
    rw [he]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hrow)
  intro hm
  cases hm with
  | case lookup => rw [hnone] at lookup; cases lookup
  | rest lookup => rw [hnone] at lookup; cases lookup

theorem wellFormed_iff_declared_subsets (sorts : Sorts) :
    sorts.WellFormed ↔ ∀ keys ∈ (declared sorts).powerset,
      ValidSet {term | ∀ name ∈ keys, sorts.Mem name term} := by
  constructor
  · intro wf keys _
    have hs : {term : GTerm | ∀ name ∈ keys.toList, sorts.Mem name term} =
      {term | ∀ name ∈ keys, sorts.Mem name term} := by
      ext term
      simp
    exact hs ▸ wf keys.toList
  · intro checked names
    by_cases contained : names.toFinset ⊆ declared sorts
    · have h := checked _ (Finset.mem_powerset.mpr contained)
      simpa only [ValidSet, List.mem_toFinset] using h
    · obtain ⟨name, present, outside⟩ := Finset.not_subset.mp contained
      refine .inl (Set.eq_empty_iff_forall_notMem.mpr ?_)
      intro term occurs
      exact undeclared_not_mem outside (occurs name (List.mem_toFinset.mp present))

theorem wellFormed_iff_subsets {sorts : Sorts} (he : Explicit sorts) :
    sorts.WellFormed ↔ ∀ keys ∈ (declared sorts).powerset,
      admissible (intersection sorts keys) = true := by
  rw [wellFormed_iff_declared_subsets]
  simp only [intersection_admissible he]

end RwLog.Optimized.SortAutomata
