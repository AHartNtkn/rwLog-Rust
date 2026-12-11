import RwLog.Optimized.MacroTreeEmpty
import Mathlib.SetTheory.Cardinal.Finite

/-! Finish finite bottom-up discovery without enumerating the ambient state type. -/

namespace RwLog.Optimized.Table

variable {Fact : Type} [DecidableEq Fact]

private theorem discovery_measure [Finite Fact] (table : Table Fact) (separate : Disjoint table.processed table.pending)
    (pending : table.pending ≠ ∅) : Nat.card Fact - table.known.card < Nat.card Fact - table.processed.card := by
  let _ := Fintype.ofFinite Fact
  have within : table.known.card ≤ Nat.card Fact := by
    rw [Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have grown : table.known.card = table.processed.card + table.pending.card := Finset.card_union_of_disjoint separate
  have positive : 0 < table.pending.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr pending)
  omega

/-- Process pending generations until no new state remains. Only the discovered table is allocated. -/
def runDiscovered [Finite Fact] (transfer : SemiNaive Fact) (table : Table Fact) (_separate : Disjoint table.processed table.pending) :
    Table Fact :=
  if table.pending = ∅ then table else
    runDiscovered transfer (table.advance transfer) (table.advance_disjoint transfer)
termination_by Nat.card Fact - table.processed.card
decreasing_by exact discovery_measure table _separate ‹table.pending ≠ ∅›

theorem runDiscovered_done [Finite Fact] (transfer : SemiNaive Fact) (table : Table Fact)
    (separate : Disjoint table.processed table.pending) : (runDiscovered transfer table separate).pending = ∅ := by
  rw [runDiscovered]
  split
  · assumption
  · exact runDiscovered_done transfer (table.advance transfer) (table.advance_disjoint transfer)
termination_by Nat.card Fact - table.processed.card
decreasing_by exact discovery_measure table separate ‹table.pending ≠ ∅›

theorem Invariant.runDiscovered [Finite Fact] {transfer : SemiNaive Fact} {seed : Finset Fact} {table : Table Fact}
    (initial : Invariant transfer seed table) : Invariant transfer seed (runDiscovered transfer table initial.disjoint) := by
  rw [Table.runDiscovered]
  split
  · exact initial
  · exact Invariant.runDiscovered initial.advance
termination_by Nat.card Fact - table.processed.card
decreasing_by exact discovery_measure table initial.disjoint ‹table.pending ≠ ∅›

def discover [Finite Fact] (transfer : SemiNaive Fact) (seed : Finset Fact) : Finset Fact :=
  (runDiscovered transfer (initial transfer seed) (initial_invariant transfer seed).disjoint).known

theorem discover_eq_saturate [Finite Fact] (transfer : SemiNaive Fact) (seed carrier : Finset Fact)
    (closed : Closed transfer seed carrier) : discover transfer seed = (saturate transfer seed carrier).known := by
  have initialState := initial_invariant transfer seed
  have finalState := initialState.runDiscovered
  have done := runDiscovered_done transfer (initial transfer seed) initialState.disjoint
  obtain ⟨oldClosed, oldLeast⟩ := saturate_least closed
  exact Finset.Subset.antisymm (finalState.least oldClosed) (oldLeast (finalState.closed_of_done done))

end RwLog.Optimized.Table

namespace RwLog.Optimized.MacroTree.BottomUp

variable {Label State : Type} {arity : Label → Nat} [Fintype Label] [DecidableEq State] [Finite State]

def isEmptyDiscovered (machine : BottomUp arity State) : Bool :=
  decide (∀ state ∈ Table.discover machine.transfer ∅, machine.accepting state = false)

theorem isEmptyDiscovered_exact (machine : BottomUp arity State) :
    machine.isEmptyDiscovered = true ↔ ∀ tree, machine.accepts tree = false := by
  have reachable (state : State) : state ∈ Table.discover machine.transfer ∅ ↔ ∃ tree, machine.run tree = state := by
    let _ := Fintype.ofFinite State
    have closed : Table.Closed machine.transfer ∅ Finset.univ := ⟨Finset.subset_univ _, Finset.subset_univ _⟩
    rw [Table.discover_eq_saturate machine.transfer ∅ Finset.univ closed]
    exact machine.mem_reachable state
  rw [isEmptyDiscovered, decide_eq_true_eq]
  constructor
  · intro rejected tree
    exact rejected _ ((reachable _).mpr ⟨tree, rfl⟩)
  · intro rejected state known
    obtain ⟨tree, rfl⟩ := (reachable state).mp known
    exact rejected tree

end RwLog.Optimized.MacroTree.BottomUp
