import RwLog.Optimized.MacroTree.WeightedTree
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Ranked production histograms

A production records a constructor and its ordered tuple of child states.
Its result and signed weight are recovered from the weighted automaton.
The histogram counts occurrences and records the conditions every rooted
tree imposes on those counts. -/

namespace RwLog.Optimized.MacroTree.WeightedTree

open scoped BigOperators

noncomputable section

variable {Label State : Type} {arity : Label → Nat}

/-- An ordered ranked production. Repeated child states still occupy
distinct slots. -/
abbrev Production (arity : Label → Nat) (State : Type) :=
  Σ label : Label, Fin (arity label) → State

abbrev Histogram (arity : Label → Nat) (State : Type) := Production arity State →₀ Nat

/-- The finite linear combination of coefficients with the production
multiplicities. -/
def Histogram.aggregate {A : Type} [AddCommMonoid A] (coefficient : Production arity State → A) :
    Histogram arity State →+ A :=
  Finsupp.liftAddHom fun production =>
    { toFun := fun n => n • coefficient production
      map_zero' := zero_nsmul _
      map_add' := fun n m => add_nsmul _ n m }

theorem Histogram.aggregate_eq_sum {A : Type} [AddCommMonoid A] (h : Histogram arity State)
    (coefficient : Production arity State → A) :
    h.aggregate coefficient = h.sum fun production n => n • coefficient production :=
  Finsupp.liftAddHom_apply _ _

@[simp] theorem Histogram.aggregate_one {A : Type} [AddCommMonoid A]
    (coefficient : Production arity State → A) (production : Production arity State) :
    Histogram.aggregate coefficient (Finsupp.single production 1) = coefficient production := by
  rw [Histogram.aggregate, Finsupp.liftAddHom_apply_single]
  exact one_nsmul _

variable (machine : WeightedTree arity State)

/-- Result state of a production in the bottom-up automaton. -/
def result (production : Production arity State) : State :=
  machine.automaton.transition production.1 production.2

/-- The same fold records the root state and a sparse occurrence count. -/
private def countStep (label : Label) (children : Fin (arity label) → State × Histogram arity State) :
    State × Histogram arity State :=
  let production : Production arity State := ⟨label, fun i => (children i).1⟩
  (machine.result production, Finsupp.single production 1 + ∑ i, (children i).2)

private theorem foldCount_state (tree : Tree arity) :
    (tree.fold machine.countStep).1 = machine.automaton.run tree := by
  induction tree with
  | node label children ih =>
    simp only [Tree.fold_node, countStep, result, BottomUp.run] at ih ⊢
    exact congrArg (machine.automaton.transition label) (funext ih)

/-- Exact occurrence counts of all ranked productions in a tree. -/
def histogram (tree : Tree arity) : Histogram arity State :=
  (tree.fold machine.countStep).2

/-- The production at a node, including the state of every ordered child. -/
def nodeProduction (label : Label) (children : Fin (arity label) → Tree arity) : Production arity State :=
  ⟨label, fun i => machine.automaton.run (children i)⟩

@[simp] theorem histogram_node (label : Label) (children : Fin (arity label) → Tree arity) :
    machine.histogram (.node label children) =
      Finsupp.single (machine.nodeProduction label children) 1 + ∑ i, machine.histogram (children i) := by
  simp only [histogram, Tree.fold_node, countStep, nodeProduction, foldCount_state]

@[simp] theorem result_nodeProduction (label : Label) (children : Fin (arity label) → Tree arity) :
    machine.result (machine.nodeProduction label children) = machine.automaton.run (.node label children) :=
  by simp [result, nodeProduction, BottomUp.run]

def indicator [DecidableEq State] (state value : State) : Nat :=
  if value = state then 1 else 0

/-- Count nodes supplying a state. -/
def produced [DecidableEq State] (state : State) : Histogram arity State →+ Nat :=
  Histogram.aggregate fun production => indicator state (machine.result production)

/-- Count the child slots requesting a state, with their multiplicities. -/
def requested [DecidableEq State] (state : State) : Histogram arity State →+ Nat :=
  Histogram.aggregate fun production => ∑ i, indicator state (production.2 i)

/-- The root accounts for the single produced occurrence with no parent
slot. -/
def Balanced [DecidableEq State] (h : Histogram arity State) (root : State) : Prop :=
  ∀ state, machine.produced state h = requested state h + indicator state root

theorem histogram_balanced [DecidableEq State] (tree : Tree arity) :
    machine.Balanced (machine.histogram tree) (machine.automaton.run tree) := by
  induction tree with
  | node label children ih =>
    intro state
    simp only [histogram_node, map_add, map_sum]
    have childrenBalanced :
        (∑ i, machine.produced state (machine.histogram (children i))) =
          ∑ i, (requested state (machine.histogram (children i)) +
            indicator state (machine.automaton.run (children i))) :=
      Finset.sum_congr rfl (fun i _ => ih i state)
    have rootProduced : machine.produced state (Finsupp.single (machine.nodeProduction label children) 1) =
        indicator state (machine.automaton.run (.node label children)) := by
      simp only [produced, Histogram.aggregate_one, result_nodeProduction]
    have rootRequested : requested state (Finsupp.single (machine.nodeProduction label children) 1) =
        ∑ i, indicator state (machine.automaton.run (children i)) := by
      simp only [requested, Histogram.aggregate_one, nodeProduction]
    rw [rootProduced, rootRequested, childrenBalanced, Finset.sum_add_distrib]
    omega

/-- An edge is available only through a production with a positive count. -/
def SupportEdge (h : Histogram arity State) (source target : State) : Prop :=
  ∃ production, 0 < h production ∧ machine.result production = source ∧
    ∃ slot, production.2 slot = target

/-- Every used production is attached to the root's supported state
component. This excludes an isolated balanced cycle. -/
def Reachable (h : Histogram arity State) (root : State) : Prop :=
  ∀ production ∈ h.support, Relation.ReflTransGen (machine.SupportEdge h) root (machine.result production)

private theorem SupportEdge.mono {first last : Histogram arity State}
    (included : ∀ production, first production ≤ last production) :
    machine.SupportEdge first ≤ machine.SupportEdge last := by
  intro source target
  rintro ⟨production, hp, hFrom, hTo⟩
  exact ⟨production, hp.trans_le (included production), hFrom, hTo⟩

private theorem histogram_child_le (label : Label) (children : Fin (arity label) → Tree arity)
    (slot : Fin (arity label)) (p : Production arity State) :
    machine.histogram (children slot) p ≤ machine.histogram (.node label children) p := by
  rw [histogram_node, Finsupp.add_apply, Finsupp.finsetSum_apply]
  exact (Finset.single_le_sum (fun i _ => Nat.zero_le (machine.histogram (children i) p))
    (Finset.mem_univ slot)).trans (Nat.le_add_left _ _)

theorem histogram_reachable (tree : Tree arity) :
    machine.Reachable (machine.histogram tree) (machine.automaton.run tree) := by
  classical
  induction tree with
  | node label children ih =>
    intro p hp
    let top := machine.nodeProduction label children
    by_cases he : p = top
    · subst p
      rw [result_nodeProduction]
    · have hsum : 0 < ∑ i, machine.histogram (children i) p := by
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        rw [histogram_node, Finsupp.add_apply, Finsupp.single_eq_of_ne he, Nat.zero_add,
          Finsupp.finsetSum_apply] at hpos
        exact hpos
      obtain ⟨slot, _, hChild⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum.ne'
      have hTop : 0 < machine.histogram (.node label children) top := by
        rw [histogram_node, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      have firstEdge : machine.SupportEdge (machine.histogram (.node label children))
          (machine.automaton.run (.node label children)) (machine.automaton.run (children slot)) :=
        ⟨top, hTop, machine.result_nodeProduction label children, slot, rfl⟩
      have later := ih slot p (Finsupp.mem_support_iff.mpr hChild)
      exact (Relation.ReflTransGen.single firstEdge).trans
        (Relation.ReflTransGen.mono (SupportEdge.mono machine (machine.histogram_child_le label children slot)) _ _ later)

/-- Therefore every state requested by a used production is also
reachable, including states used at multiple different child slots. -/
theorem Reachable.slot {h : Histogram arity State} {root : State} (reachable : machine.Reachable h root)
    {production : Production arity State} (used : production ∈ h.support) (slot : Fin (arity production.1)) :
    Relation.ReflTransGen (machine.SupportEdge h) root (production.2 slot) :=
  (reachable production used).tail
    ⟨production, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp used), rfl, slot, rfl⟩

/-- Aggregate weights without replaying tree order. -/
def signedWeight : Histogram arity State →+ Int :=
  Histogram.aggregate fun production => machine.localWeight production.1 production.2

theorem signedWeight_eq_sum (h : Histogram arity State) :
    machine.signedWeight h = h.sum fun production n =>
      (n : Int) * machine.localWeight production.1 production.2 := by
  rw [signedWeight, Histogram.aggregate_eq_sum]
  exact Finsupp.sum_congr (fun _ _ => by simp)

theorem histogram_weight_exact (tree : Tree arity) :
    machine.signedWeight (machine.histogram tree) = (machine.evaluate tree).2 := by
  induction tree with
  | node label children ih =>
    rw [histogram_node, map_add, map_sum, evaluate_weight_node]
    have hRoot : machine.signedWeight (Finsupp.single (machine.nodeProduction label children) 1) =
        machine.localWeight label (fun i => machine.automaton.run (children i)) := by
      simp only [signedWeight, Histogram.aggregate_one, nodeProduction]
    rw [hRoot]
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun i _ => ih i))

/-- A necessary condition for a tree with an accepting zero-weight run. -/
def ZeroCandidate [DecidableEq State] (h : Histogram arity State) (root : State) : Prop :=
  machine.automaton.accepting root = true ∧ machine.Balanced h root ∧ machine.Reachable h root ∧
    machine.signedWeight h = 0

theorem accepted_zero_has_histogram [DecidableEq State] (tree : Tree arity)
    (accepting : machine.automaton.accepts tree = true) (zero : (machine.evaluate tree).2 = 0) :
    machine.ZeroCandidate (machine.histogram tree) (machine.automaton.run tree) :=
  ⟨accepting, machine.histogram_balanced tree, machine.histogram_reachable tree,
    (machine.histogram_weight_exact tree).trans zero⟩

end

end RwLog.Optimized.MacroTree.WeightedTree
