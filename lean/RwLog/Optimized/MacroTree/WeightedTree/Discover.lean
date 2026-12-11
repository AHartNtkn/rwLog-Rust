import RwLog.Optimized.MacroTree.WeightedTree
import Mathlib.SetTheory.Cardinal.Finite

/-! Discover only witnessed weighted states, without enumerating the ambient state carrier. -/

namespace RwLog.Optimized.MacroTree.WeightedTree

variable {Label State : Type} {arity : Label → Nat} [DecidableEq State]
variable (machine : WeightedTree arity State)

private theorem admit_bounds {records : Records State} (size : WellSized records) (fact : State × Int) :
    WellSized (admit records fact) ∧ records.length ≤ (admit records fact).length := by
  unfold admit
  split
  · exact ⟨size, Nat.le_refl _⟩
  · rename_i declined
    have fresh : fact ∉ records := fun h => declined (Or.inl h)
    have below : (weightsAt records fact.1).card < 2 := Nat.lt_of_not_ge (fun h => declined (Or.inr h))
    refine ⟨⟨List.nodup_cons.mpr ⟨fresh, size.1⟩, fun q => ?_⟩, Nat.le_succ _⟩
    unfold weightsAt
    rw [List.toFinset_cons, Finset.filter_insert]
    by_cases key : fact.1 = q
    · subst q
      rw [ite_eq_left rfl]
      exact (Finset.card_insert_le _ _).trans (by unfold weightsAt at below; omega)
    · rw [ite_eq_right key]
      exact size.2 q

private theorem admitAll_bounds (facts : Records State) {records : Records State} (size : WellSized records) :
    WellSized (admitAll facts records) ∧ records.length ≤ (admitAll facts records).length := by
  induction facts generalizing records with
  | nil => exact ⟨size, Nat.le_refl _⟩
  | cons fact rest ih =>
    have first := admit_bounds size fact
    have later := ih first.1
    exact ⟨later.1, first.2.trans later.2⟩

private theorem advance_bounds (symbols : List Label) {records : Records State} (size : WellSized records) :
    WellSized (machine.advance symbols records) ∧ records.length ≤ (machine.advance symbols records).length :=
  admitAll_bounds (machine.candidates symbols records) size

private theorem advance_decreases [Finite State] (symbols : List Label) {records : Records State} (size : WellSized records)
    (grows : (machine.advance symbols records).length ≠ records.length) :
    2 * Nat.card State - (machine.advance symbols records).length < 2 * Nat.card State - records.length := by
  let _ := Fintype.ofFinite State
  rw [Nat.card_eq_fintype_card]
  have next := machine.advance_bounds symbols size
  have currentBound := records_bound size
  have nextBound := records_bound next.1
  omega

def discover [finiteness : Finite State] (symbols : List Label) (records : Records State) (size : WellSized records) : Records State :=
  if _h : (machine.advance symbols records).length = records.length then records else
    discover symbols (machine.advance symbols records) (machine.advance_bounds symbols size).1
termination_by 2 * Nat.card State - records.length
decreasing_by exact machine.advance_decreases symbols size _h

theorem discover_eq_saturate [Fintype State] (symbols : List Label) (fuel : Nat) (records : Records State)
    (size : WellSized records) (enough : 2 * Fintype.card State ≤ records.length + fuel) :
    machine.discover symbols records size = machine.saturate symbols fuel records := by
  induction fuel generalizing records with
  | zero =>
    have bounds := machine.advance_bounds symbols size
    have max := records_bound bounds.1
    have same : (machine.advance symbols records).length = records.length := by omega
    rw [saturate, discover, dite_eq_left same]
  | succ n ih =>
    by_cases same : (machine.advance symbols records).length = records.length
    · rw [saturate, discover, dite_eq_left same, ite_eq_left same]
    · rw [saturate, discover, dite_eq_right same, ite_eq_right same]
      have bounds := machine.advance_bounds symbols size
      exact ih _ bounds.1 (by omega)

private theorem discover_empty_sized : WellSized ([] : Records State) := by
  simp [WellSized, weightsAt]

def retainedDiscovered [Finite State] (symbols : List Label) : Records State :=
  machine.discover symbols [] discover_empty_sized

theorem retainedDiscovered_eq [Fintype State] (symbols : List Label) :
    machine.retainedDiscovered symbols = machine.retained symbols :=
  machine.discover_eq_saturate symbols _ _ discover_empty_sized (by simp)

def hasNonzeroDiscovered [Finite State] (symbols : List Label) : Bool :=
  (machine.retainedDiscovered symbols).any (fun fact => machine.automaton.accepting fact.1 && decide (fact.2 ≠ 0))

theorem hasNonzeroDiscovered_exact [Finite State] (symbols : List Label) (complete : ∀ label, label ∈ symbols) :
    machine.hasNonzeroDiscovered symbols = true ↔ ∃ tree : Tree arity,
      machine.automaton.accepts tree = true ∧ (machine.evaluate tree).2 ≠ 0 := by
  let _ := Fintype.ofFinite State
  rw [hasNonzeroDiscovered, retainedDiscovered_eq]
  exact machine.hasNonzero_exact symbols complete

end RwLog.Optimized.MacroTree.WeightedTree
