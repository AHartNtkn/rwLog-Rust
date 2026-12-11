import RwLog.Optimized.MacroTree.WeightedHistogram
import Mathlib.Data.List.OfFn

/-! A constructive converse for a single automaton state.

The nullary constructors form an initial forest. Each remaining constructor
takes its ordered children from the front of the forest and puts one new
tree back. Slot balance leaves one tree when all constructors are used. -/

namespace RwLog.Optimized.MacroTree.WeightedTree

open scoped BigOperators

noncomputable section
variable {Label : Type} {arity : Label → Nat}

private def unitProduction (label : Label) : Production arity Unit :=
  ⟨label, fun _ => ()⟩

private theorem unitProduction_eta (production : Production arity Unit) :
    unitProduction (arity := arity) production.1 = production := by
  obtain ⟨label, states⟩ := production
  unfold unitProduction
  congr 1

private def labelHistogram (labels : List Label) : Histogram arity Unit :=
  (labels.map fun label => Finsupp.single (unitProduction label) 1).sum

@[simp] private theorem labelHistogram_nil : labelHistogram (arity := arity) [] = 0 := rfl

@[simp] private theorem labelHistogram_cons (label : Label) (labels : List Label) :
    labelHistogram (arity := arity) (label :: labels) =
      Finsupp.single (unitProduction label) 1 + labelHistogram labels := rfl

private theorem labelHistogram_append (first last : List Label) :
    labelHistogram (arity := arity) (first ++ last) = labelHistogram first + labelHistogram last := by
  simp only [labelHistogram, List.map_append, List.sum_append]

private theorem labelHistogram_perm {first last : List Label} (h : first.Perm last) :
    labelHistogram (arity := arity) first = labelHistogram last :=
  (h.map _).sum_eq

private theorem labelHistogram_replicate (label : Label) (n : Nat) :
    labelHistogram (arity := arity) (List.replicate n label) =
      Finsupp.single (unitProduction label) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, labelHistogram_cons, ih, ← Finsupp.single_add]
    rw [Nat.add_comm 1 n]

private theorem labels_of_histogram (h : Histogram arity Unit) :
    ∃ labels, labelHistogram (arity := arity) labels = h := by
  classical
  induction h using Finsupp.induction with
  | zero => exact ⟨[], rfl⟩
  | single_add production n previous _ _ ih =>
    obtain ⟨labels, hLabels⟩ := ih
    refine ⟨List.replicate n production.1 ++ labels, ?_⟩
    rw [labelHistogram_append, labelHistogram_replicate, unitProduction_eta, hLabels]

variable (machine : WeightedTree arity Unit)

private theorem produced_eq_length (labels : List Label) :
    machine.produced () (labelHistogram labels) = labels.length := by
  induction labels with
  | nil => simp
  | cons label labels ih =>
    rw [labelHistogram_cons, map_add, ih]
    simp [produced, indicator, Nat.add_comm]

private theorem requested_eq_sum (labels : List Label) :
    requested () (labelHistogram (arity := arity) labels) = (labels.map arity).sum := by
  induction labels with
  | nil => simp
  | cons label labels ih =>
    rw [labelHistogram_cons, map_add, ih]
    simp [requested, indicator, unitProduction]

private theorem histogram_unit_node (label : Label) (children : Fin (arity label) → Tree arity) :
    machine.histogram (.node label children) =
      Finsupp.single (unitProduction label) 1 + ∑ i, machine.histogram (children i) := by
  rw [histogram_node]
  exact congrArg (· + ∑ i, machine.histogram (children i))
    (congrArg (fun p => Finsupp.single p 1) (unitProduction_eta (machine.nodeProduction label children)).symm)

private def forestHistogram (forest : List (Tree arity)) : Histogram arity Unit :=
  (forest.map machine.histogram).sum

@[simp] private theorem forestHistogram_nil : forestHistogram machine [] = 0 := rfl

@[simp] private theorem forestHistogram_cons (tree : Tree arity) (forest : List (Tree arity)) :
    forestHistogram machine (tree :: forest) = machine.histogram tree + forestHistogram machine forest := rfl

private theorem forestHistogram_append (first last : List (Tree arity)) :
    forestHistogram machine (first ++ last) = forestHistogram machine first + forestHistogram machine last := by
  simp only [forestHistogram, List.map_append, List.sum_append]

private theorem leaf_forest (labels : List Label) (nullary : ∀ label ∈ labels, arity label = 0) :
    ∃ forest : List (Tree arity), forest.length = labels.length ∧
      forestHistogram machine forest = labelHistogram labels := by
  induction labels with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons label labels ih =>
    obtain ⟨forest, hLength, hHistogram⟩ := ih (fun l hl => nullary l (List.mem_cons_of_mem _ hl))
    have rank : arity label = 0 := nullary label List.mem_cons_self
    let children (i : Fin (arity label)) : Tree arity := Fin.elim0 (i.cast rank)
    refine ⟨Tree.node label children :: forest, by simp [hLength], ?_⟩
    rw [forestHistogram_cons, histogram_unit_node, hHistogram, labelHistogram_cons]
    have hSum : (∑ i, machine.histogram (children i)) = 0 :=
      Finset.sum_eq_zero (fun i _ => Fin.elim0 (i.cast rank))
    rw [hSum, add_zero]

/-- After nullary nodes have been made, each positive constructor consumes
this many additional trees beyond the one that it returns to the forest. -/
private def needed (arity : Label → Nat) (labels : List Label) : Nat :=
  (labels.map (fun label => arity label - 1)).sum

private theorem list_sum_ofFn {A : Type} [AddCommMonoid A] {n : Nat} (f : Fin n → A) :
    (List.ofFn f).sum = ∑ i, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let next : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, fun _ _ h => Fin.succ_inj.mp h⟩
    let rest := (Finset.univ : Finset (Fin n)).map next
    have outside : (0 : Fin (n + 1)) ∉ rest := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact Fin.succ_ne_zero i hi
    have all : (Finset.univ : Finset (Fin (n + 1))) = insert 0 rest := by
      ext i
      constructor
      · intro _
        refine Fin.cases (Finset.mem_insert_self _ _) (fun j => ?_) i
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      · intro _
        exact Finset.mem_univ _
    rw [List.ofFn_succ, List.sum_cons, ih, all, Finset.sum_insert outside]
    congr 1
    exact (Finset.sum_map (Finset.univ : Finset (Fin n)) next f).symm

private theorem consume_branch (label : Label) (forest : List (Tree arity))
    (hRoom : arity label ≤ forest.length) :
    ∃ next : List (Tree arity), next.length = forest.length - arity label + 1 ∧
      forestHistogram machine next =
        Finsupp.single (unitProduction label) 1 + forestHistogram machine forest := by
  let selected := forest.take (arity label)
  have sizeSelected : selected.length = arity label := by
    simp only [selected, List.length_take, Nat.min_eq_left hRoom]
  let child (i : Fin (arity label)) : Tree arity := selected[i.val]'(sizeSelected.symm ▸ i.isLt)
  have childList : List.ofFn child = selected := by
    apply List.ext_getElem (by simp [sizeSelected])
    intro j hj _
    simp only [List.getElem_ofFn, child]
  have hSelected : forestHistogram machine selected = ∑ i, machine.histogram (child i) := by
    rw [← childList, forestHistogram, List.map_ofFn, list_sum_ofFn]
    rfl
  have hSplit : forestHistogram machine selected + forestHistogram machine (forest.drop (arity label)) =
      forestHistogram machine forest := by
    rw [← forestHistogram_append]
    exact congrArg (forestHistogram machine) (List.take_append_drop (arity label) forest)
  refine ⟨Tree.node label child :: forest.drop (arity label), ?_, ?_⟩
  · simp
  · rw [forestHistogram_cons, histogram_unit_node, ← hSelected, add_assoc, hSplit]

private theorem finish_forest (labels : List Label) (forest : List (Tree arity))
    (positive : ∀ label ∈ labels, 0 < arity label)
    (enough : forest.length = 1 + needed arity labels) :
    ∃ tree, machine.histogram tree = labelHistogram labels + forestHistogram machine forest := by
  induction labels generalizing forest with
  | nil =>
    obtain ⟨tree, rfl⟩ := List.length_eq_one_iff.mp (by simpa [needed] using enough)
    exact ⟨tree, by simp⟩
  | cons label rest ih =>
    have rank : 0 < arity label := positive label List.mem_cons_self
    have hNeed : forest.length = 1 + (arity label - 1 + needed arity rest) := enough
    obtain ⟨next, hNext, hHistogram⟩ := machine.consume_branch label forest (by omega)
    have hRoom : next.length = 1 + needed arity rest := by omega
    obtain ⟨tree, hTree⟩ := ih next (fun l hl => positive l (List.mem_cons_of_mem _ hl)) hRoom
    refine ⟨tree, ?_⟩
    rw [hTree, hHistogram, labelHistogram_cons]
    ac_rfl

private theorem ranks_eq_needed (labels : List Label) (positive : ∀ label ∈ labels, 0 < arity label) :
    (labels.map arity).sum = needed arity labels + labels.length := by
  induction labels with
  | nil => rfl
  | cons label labels ih =>
    have rank : 0 < arity label := positive label List.mem_cons_self
    have hRest := ih fun l hl => positive l (List.mem_cons_of_mem _ hl)
    simp only [needed, List.map_cons, List.sum_cons, List.length_cons] at hRest ⊢
    omega

private theorem sum_nullary (labels : List Label) (nullary : ∀ label ∈ labels, arity label = 0) :
    (labels.map arity).sum = 0 := by
  induction labels with
  | nil => rfl
  | cons label labels ih =>
    have hHead := nullary label List.mem_cons_self
    have hTail := ih fun l hl => nullary l (List.mem_cons_of_mem _ hl)
    simp [hHead, hTail]

private theorem build_labels (labels : List Label) (balanced : labels.length = (labels.map arity).sum + 1) :
    ∃ tree, machine.histogram tree = labelHistogram labels := by
  let positive := labels.filter (fun label => decide (0 < arity label))
  let leaves := labels.filter (fun label => !decide (0 < arity label))
  have hPositive (label : Label) (hm : label ∈ positive) : 0 < arity label :=
    of_decide_eq_true (List.mem_filter.mp hm).2
  have hNullary (label : Label) (hm : label ∈ leaves) : arity label = 0 := by
    have he : (!decide (0 < arity label)) = true := (List.mem_filter.mp hm).2
    simpa using he
  have hOrder : (positive ++ leaves).Perm labels := List.filter_append_perm _ _
  have hLength : positive.length + leaves.length = labels.length := by simpa using hOrder.length_eq
  have hArity : (positive.map arity).sum = (labels.map arity).sum := by
    simpa only [List.map_append, List.sum_append, sum_nullary leaves hNullary, add_zero] using
      (hOrder.map arity).sum_eq
  have hRank := ranks_eq_needed positive hPositive
  obtain ⟨forest, hForest, hHistogram⟩ := machine.leaf_forest leaves hNullary
  obtain ⟨tree, hTree⟩ := machine.finish_forest positive forest hPositive (by omega)
  refine ⟨tree, ?_⟩
  rw [hTree, hHistogram, ← labelHistogram_append]
  exact labelHistogram_perm hOrder

/-- A balance certificate is sufficient when every constructor has the
same result and child state. All constructor ranks remain available. -/
theorem unit_histogram_of_balanced {h : Histogram arity Unit} (balanced : machine.Balanced h ()) :
    ∃ tree : Tree arity, machine.histogram tree = h := by
  obtain ⟨labels, hLabels⟩ := labels_of_histogram h
  have hEq := balanced ()
  rw [← hLabels, machine.produced_eq_length, requested_eq_sum] at hEq
  simp only [indicator] at hEq
  obtain ⟨tree, hTree⟩ := machine.build_labels labels hEq
  exact ⟨tree, hTree.trans hLabels⟩

/-- Exact existence characterization for the single-state fragment.
The histogram quantifies unbounded natural production counts.
Feasibility of its equations is a separate decision problem. -/
theorem unit_accepted_zero_iff_histogram :
    (∃ tree : Tree arity, machine.automaton.accepts tree = true ∧ (machine.evaluate tree).2 = 0) ↔
      ∃ h, machine.ZeroCandidate h () := by
  constructor
  · rintro ⟨tree, hAccept, hZero⟩
    have hRoot : machine.automaton.run tree = () := Subsingleton.elim _ _
    exact ⟨machine.histogram tree, hRoot ▸ machine.accepted_zero_has_histogram tree hAccept hZero⟩
  · rintro ⟨h, hAccept, hBalance, _, hZero⟩
    obtain ⟨tree, hTree⟩ := machine.unit_histogram_of_balanced hBalance
    have hRoot : machine.automaton.run tree = () := Subsingleton.elim _ _
    refine ⟨tree, ?_, ?_⟩
    · simpa only [BottomUp.accepts, hRoot] using hAccept
    · rw [← machine.histogram_weight_exact, hTree]
      exact hZero

/-- In the single-state fragment the balance and signed weight equations
suffice directly, since all used states are the root state. -/
theorem unit_accepted_zero_iff_balance_weight :
    (∃ tree : Tree arity, machine.automaton.accepts tree = true ∧ (machine.evaluate tree).2 = 0) ↔
      ∃ h, machine.automaton.accepting () = true ∧ machine.Balanced h () ∧ machine.signedWeight h = 0 := by
  rw [machine.unit_accepted_zero_iff_histogram]
  constructor
  · rintro ⟨h, hAccept, hBalance, _, hWeight⟩
    exact ⟨h, hAccept, hBalance, hWeight⟩
  · rintro ⟨h, hAccept, hBalance, hWeight⟩
    refine ⟨h, hAccept, hBalance, ?_, hWeight⟩
    intro production _
    have hResult : machine.result production = () := Subsingleton.elim _ _
    rw [hResult]

end

end RwLog.Optimized.MacroTree.WeightedTree
