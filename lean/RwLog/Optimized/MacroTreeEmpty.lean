import RwLog.Optimized.DeltaJoin
import RwLog.Optimized.MacroTree

/-!
# Reachability for ranked macro-tree preimages

Nullary constructors seed the table. Every other transition is tried when
its child states first coexist, owned by the first new child position.
The state budget is checked from the dimensions of the machine before
the reachability table is constructed.
-/

namespace RwLog.Optimized.MacroTree

variable {Label State : Type} {arity : Label → Nat}

private def equivalentVector (n : Nat) (A : Type) : (Fin n → A) ≃ Vector A n where
  toFun := Vector.ofFn
  invFun := Vector.get
  left_inv f := by
    funext i
    change (Vector.ofFn f)[i.val]'i.isLt = f i
    exact Vector.getElem_ofFn i.isLt
  right_inv rows := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    rfl

@[instance_reducible] private def finiteVector (n : Nat) (A : Type) [Fintype A] : Fintype (Vector A n) :=
  Fintype.ofEquiv _ (equivalentVector n A)

private theorem finiteVector_card (n : Nat) (A : Type) [Fintype A] :
    @Fintype.card (Vector A n) (finiteVector n A) = Fintype.card A ^ n := by
  let _ : Fintype (Vector A n) := finiteVector n A
  rw [← Fintype.card_congr (equivalentVector n A), Fintype.card_fun]
  simp

instance valuesDecidableEq (width n : Nat) : DecidableEq (Values width n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq (Fin width))
  | succ n ih =>
    letI : DecidableEq (Values width n) := ih
    exact inferInstanceAs (DecidableEq (Vector (Values width n) width))

instance valuesFintype (width n : Nat) : Fintype (Values width n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin width))
  | succ n ih =>
    letI : Fintype (Values width n) := ih
    exact finiteVector width (Values width n)

theorem values_card (width n : Nat) : Fintype.card (Values width n) = width ^ (width ^ n) := by
  induction n with
  | zero =>
    change Fintype.card (Fin width) = width ^ (width ^ 0)
    simpa only [Nat.pow_zero, Nat.pow_one] using Fintype.card_fin width
  | succ n ih =>
    change @Fintype.card (Vector (Values width n) width) (finiteVector width (Values width n)) = _
    rw [finiteVector_card, ih, ← Nat.pow_mul, Nat.pow_succ]

instance summaryFintype (states width params : Nat) : Fintype (Summary states width params) :=
  finiteVector states (Values width params)

theorem summary_card (states width params : Nat) :
    Fintype.card (Summary states width params) = width ^ (width ^ params * states) := by
  change @Fintype.card _ (finiteVector states (Values width params)) = _
  rw [finiteVector_card, values_card, ← Nat.pow_mul]

namespace BottomUp

variable [DecidableEq State] [Fintype Label] (a : BottomUp arity State)

private def full (states : Finset State) : Finset State :=
  Finset.univ.biUnion fun label => (Fintype.piFinset fun _ : Fin (arity label) => states).image (a.transition label)

private def delta (old fresh : Finset State) : Finset State :=
  Finset.univ.biUnion fun label =>
    (DeltaJoin.owners (fun _ : Fin (arity label) => old) (fun _ => old ∪ fresh)).image (a.transition label)

private theorem mem_full {states : Finset State} {result : State} :
    result ∈ a.full states ↔
      ∃ label : Label, ∃ children : Fin (arity label) → State,
        (∀ i, children i ∈ states) ∧ a.transition label children = result := by
  simp [full, Fintype.mem_piFinset]

private theorem mem_delta {old fresh : Finset State} {result : State} :
    result ∈ a.delta old fresh ↔
      ∃ label : Label, ∃ children : Fin (arity label) → State,
        ((∀ i, children i ∈ old ∪ fresh) ∧ ∃ i, children i ∉ old) ∧ a.transition label children = result := by
  simp only [delta, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  simp only [DeltaJoin.owners_exact (fun _ => Finset.subset_union_left), DeltaJoin.New]

/-- The worklist generates only tuples with a new child, including when
more than one child state was added in the current round. -/
def transfer : SemiNaive State where
  full := a.full
  delta := a.delta
  mono := by
    intro old current h out ho
    obtain ⟨label, children, hm, rfl⟩ := a.mem_full.mp ho
    exact a.mem_full.mpr ⟨label, children, fun i => h (hm i), rfl⟩
  exact_delta := by
    intro old fresh
    ext out
    rw [Finset.mem_union, a.mem_delta, a.mem_full, a.mem_full]
    constructor
    · rintro ⟨label, children, hm, rfl⟩
      by_cases h : ∀ i, children i ∈ old
      · exact Or.inl ⟨label, children, h, rfl⟩
      · exact Or.inr ⟨label, children, ⟨hm, not_forall.mp h⟩, rfl⟩
    · rintro (⟨label, children, hm, rfl⟩ | ⟨label, children, hm, rfl⟩)
      · exact ⟨label, children, fun i => Finset.mem_union_left _ (hm i), rfl⟩
      · exact ⟨label, children, hm.1, rfl⟩

variable [Fintype State]

private theorem carrier_closed : Table.Closed a.transfer ∅ Finset.univ :=
  ⟨Finset.subset_univ _, Finset.subset_univ _⟩

def reachable : Finset State := (Table.saturate a.transfer ∅ Finset.univ).known

theorem mem_reachable (state : State) : state ∈ a.reachable ↔ ∃ tree, a.run tree = state := by
  unfold reachable
  refine Table.mem_saturate_iff a.carrier_closed (fun q => ∃ tree, a.run tree = q) ?_ ?_ ?_ state
  · intro q h
    exact False.elim (Finset.notMem_empty q h)
  · intro states hs q hq
    obtain ⟨label, values, hm, rfl⟩ := a.mem_full.mp hq
    have children (i) : ∃ child, a.run child = values i := hs _ (hm i)
    choose child hchild using children
    refine ⟨.node label child, ?_⟩
    change Tree.fold a.transition (.node label child) = _
    rw [Tree.fold_node]
    exact congrArg (a.transition label) (funext hchild)
  · rintro closed h q ⟨tree, rfl⟩
    induction tree with
    | node label children ih =>
      change Tree.fold a.transition (.node label children) ∈ closed
      rw [Tree.fold_node]
      exact h.2 (a.mem_full.mpr ⟨label, fun i => a.run (children i), ih, rfl⟩)

def isEmpty : Bool := decide (∀ q ∈ a.reachable, a.accepting q = false)

theorem isEmpty_iff : a.isEmpty = true ↔ ∀ tree, a.accepts tree = false := by
  rw [isEmpty, decide_eq_true_eq]
  constructor
  · intro h tree
    exact h _ ((a.mem_reachable _).mpr ⟨tree, rfl⟩)
  · intro h q hq
    obtain ⟨tree, rfl⟩ := (a.mem_reachable q).mp hq
    exact h tree

end BottomUp

variable {states width params Input : Nat} [Fintype Label]

def Machine.tryRestrictedEmpty (machine : Machine arity states params) (domain : BottomUp arity (Fin Input))
    (output : TreeAutomata.Automaton (Fin width)) (initial : Fin params → GTerm) (capacity : Nat) : Option Bool :=
  if Input * width ^ (width ^ params * states) ≤ capacity then
    some (domain.intersection (machine.preimage output initial)).isEmpty
  else none

/-- The returned decision covers all finite ranked inputs. A capacity
refusal is identified by the product automaton's finite carrier size. -/
theorem Machine.tryRestrictedEmpty_spec (machine : Machine arity states params)
    (domain : BottomUp arity (Fin Input)) (output : TreeAutomata.Automaton (Fin width))
    (initial : Fin params → GTerm) (capacity : Nat) :
    match machine.tryRestrictedEmpty domain output initial capacity with
    | none => capacity < Fintype.card (Fin Input × Summary states width params)
    | some result => (result = true ↔ ∀ tree, domain.accepts tree = true →
        output.accepts (machine.evaluate tree machine.start initial) = false) := by
  unfold Machine.tryRestrictedEmpty
  by_cases hcap : Input * width ^ (width ^ params * states) ≤ capacity
  · simp only [ite_eq_left hcap, BottomUp.isEmpty_iff]
    simp only [machine.restricted_preimage_accepts, Bool.and_eq_false_iff]
    constructor
    · intro h tree allowed
      rcases h tree with denied | rejected
      · simp [denied] at allowed
      · exact rejected
    · intro h tree
      cases he : domain.accepts tree
      · exact Or.inl rfl
      · exact Or.inr (h tree he)
  · simp only [ite_eq_right hcap, Fintype.card_prod, Fintype.card_fin, summary_card]
    exact Nat.lt_of_not_ge hcap

/-- A source recognizer must establish the exact graph under the current program interpretation. -/
def SourceAt (program : Program) (query : Rel) (symbols : Label → Sym)
    (machine : Machine arity states params) (domain : BottomUp arity (Fin Input))
    (initial : Fin params → GTerm) : Prop :=
  ∀ pair, pair ∈ program.pairs query ↔ ∃ tree,
    pair.1 = tree.encode symbols ∧ domain.accepts tree = true ∧
    pair.2 = machine.evaluate tree machine.start initial

theorem SourceAt.tryRestrictedEmpty_spec {program : Program} {query : Rel} {symbols : Label → Sym}
    {machine : Machine arity states params} {domain : BottomUp arity (Fin Input)}
    {initial : Fin params → GTerm} (h : SourceAt program query symbols machine domain initial)
    (output : TreeAutomata.Automaton (Fin width)) (capacity : Nat) :
    match machine.tryRestrictedEmpty domain output initial capacity with
    | none => capacity < Fintype.card (Fin Input × Summary states width params)
    | some result => (result = true ↔ ∀ pair ∈ program.pairs query, output.accepts pair.2 = false) := by
  have checked := machine.tryRestrictedEmpty_spec domain output initial capacity
  cases outcome : machine.tryRestrictedEmpty domain output initial capacity with
  | none => simpa only [outcome] using checked
  | some result =>
    rw [outcome] at checked
    refine checked.trans ⟨?_, ?_⟩
    · intro disjoint pair hp
      obtain ⟨tree, _, allowed, right⟩ := (h pair).mp hp
      rw [right]
      exact disjoint tree allowed
    · intro disjoint tree allowed
      exact disjoint (tree.encode symbols, machine.evaluate tree machine.start initial)
        ((h _).mpr ⟨tree, rfl, allowed, rfl⟩)

private def unaryArity : Bool → Nat
  | false => 0
  | true => 1

private def unaryStep (tree : Tree unaryArity) : Tree unaryArity := .node true (fun _ => tree)

private def unaryLeaf : Tree unaryArity := .node false Fin.elim0

private def parameterMachine : Machine unaryArity 1 1 where
  start := 0
  rule
    | false, _ => .var (.parameter 0)
    | true, _ => .var (.call 0 ⟨0, by decide⟩ (fun _ => .app (.sym "s") (.var 0)))

private def evenApplications : TreeAutomata.Automaton (Fin 2) where
  tracked := ∅
  atom _ := 0
  apply _ r := if r = 0 then 1 else 0
  accepting r := r == 0

private def oddDepth : BottomUp unaryArity (Fin 2) where
  transition
    | false, _ => 0
    | true, children => if children ⟨0, by decide⟩ = 0 then 1 else 0
  accepting r := r == 1

#guard (parameterMachine.preimage evenApplications (fun _ => .sym "z")).accepts (unaryStep (unaryStep unaryLeaf))
#guard !(parameterMachine.preimage evenApplications (fun _ => .sym "z")).accepts (unaryStep unaryLeaf)
#guard parameterMachine.tryRestrictedEmpty oddDepth evenApplications (fun _ => .sym "z") 7 == none
#guard parameterMachine.tryRestrictedEmpty oddDepth evenApplications (fun _ => .sym "z") 8 == some true

end RwLog.Optimized.MacroTree
