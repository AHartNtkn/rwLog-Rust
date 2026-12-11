import RwLog.Optimized.MsoTree.AcceptanceFormula
import RwLog.Optimized.MsoTree.Domain
import RwLog.Optimized.MsoTree.Reconstruction
import RwLog.Optimized.MsoTree.FiniteView
import RwLog.Optimized.MacroTree.WeightedTree.Discover
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Check unbounded MSO output sizes by annotating each input node with its active copies. -/

namespace RwLog.Optimized.MsoTree.OutputSize

open MacroTree
open scoped BigOperators

variable {Symbol : Type} {arity : Symbol → Nat}
variable {leftLabels leftCopies leftSlots rightLabels rightCopies rightSlots : Nat}
variable (left : Interpretation Symbol leftLabels leftCopies leftSlots)
variable (right : Interpretation Symbol rightLabels rightCopies rightSlots)

def InDomain {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots)
    (tree : Tree arity) : Prop :=
  spec.domain.HoldsOn tree.structure Fin.elim0 Fin.elim0

def ActiveAt {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots)
    (tree : Tree arity) (copy : Fin copies) (path : List Nat) : Prop :=
  ∃ label, (spec.label copy label).HoldsOn tree.structure (Fin.cons path Fin.elim0) Fin.elim0

def activeFormula {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots)
    (copy : Fin copies) : Formula Symbol 1 0 :=
  Formula.anyOf ((List.finRange labels).map (spec.label copy))

theorem activeFormula_exact {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots)
    (copy : Fin copies) (tree : Tree arity) (path : List Nat) :
    (activeFormula spec copy).HoldsOn tree.structure (Fin.cons path Fin.elim0) Fin.elim0 ↔
      ActiveAt spec tree copy path := by
  simp only [activeFormula, ActiveAt, Formula.holdsOn_anyOf, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, ⟨label, rfl⟩, holds⟩
    exact ⟨label, holds⟩
  · rintro ⟨label, holds⟩
    exact ⟨_, ⟨label, rfl⟩, holds⟩

def copyCheck {labels copies slots sets : Nat} (spec : Interpretation Symbol labels copies slots)
    (copy : Fin copies) (set : Fin sets) : Formula Symbol 0 sets :=
  let active := (activeFormula spec copy).rename id Fin.elim0
  let marker := Formula.member 0 set
  Formula.everyNode (.both (marker.implies active) (active.implies marker))

theorem copyCheck_exact {labels copies slots sets : Nat} (spec : Interpretation Symbol labels copies slots)
    (copy : Fin copies) (set : Fin sets) (tree : Tree arity) (masks : Fin sets → List Nat → Bool) :
    (copyCheck spec copy set).HoldsOn tree.structure Fin.elim0 masks ↔
      ∀ path, tree.structure.active path → (masks set path = true ↔ ActiveAt spec tree copy path) := by
  have noSets : masks ∘ (Fin.elim0 : Fin 0 → Fin sets) = Fin.elim0 := funext fun i => i.elim0
  simp only [copyCheck, Formula.holdsOn_everyNode, Formula.HoldsOn, Formula.holdsOn_implies,
    Formula.holdsOn_rename, Function.comp_id, noSets, activeFormula_exact, Fin.cons_zero]
  exact forall_congr' fun _ => imp_congr_right fun _ => Iff.symm iff_iff_implies_and_implies

private def copyChecks {labels copies slots sets : Nat} (spec : Interpretation Symbol labels copies slots)
    (setOf : Fin copies → Fin sets) : Formula Symbol 0 sets :=
  Formula.allOf ((List.finRange copies).map fun copy => copyCheck spec copy (setOf copy))

private theorem copyChecks_exact {labels copies slots sets : Nat} (spec : Interpretation Symbol labels copies slots)
    (setOf : Fin copies → Fin sets) (tree : Tree arity) (masks : Fin sets → List Nat → Bool) :
    (copyChecks spec setOf).HoldsOn tree.structure Fin.elim0 masks ↔
      ∀ copy path, tree.structure.active path → (masks (setOf copy) path = true ↔ ActiveAt spec tree copy path) := by
  rw [copyChecks, Formula.holdsOn_allOf]
  constructor
  · intro all copy
    exact (copyCheck_exact spec copy _ tree masks).mp
      (all _ (List.mem_map.mpr ⟨copy, List.mem_finRange _, rfl⟩))
  · intro every formula hf
    obtain ⟨copy, _, rfl⟩ := List.mem_map.mp hf
    exact (copyCheck_exact spec copy _ tree masks).mpr (every copy)

abbrev Marked (arity : Symbol → Nat) (sets : Nat) := Tree (markedArity arity 0 sets)

def jointCheck : Formula Symbol 0 (leftCopies + rightCopies) :=
  .both ((left.domain.rename id Fin.elim0).both (right.domain.rename id Fin.elim0))
    (.both (copyChecks left (Fin.castAdd rightCopies)) (copyChecks right (Fin.natAdd leftCopies)))

def JointAt (tree : Tree arity) (masks : Fin (leftCopies + rightCopies) → List Nat → Bool) : Prop :=
  (∀ copy path, tree.structure.active path →
    (masks (Fin.castAdd rightCopies copy) path = true ↔ ActiveAt left tree copy path)) ∧
  (∀ copy path, tree.structure.active path →
    (masks (Fin.natAdd leftCopies copy) path = true ↔ ActiveAt right tree copy path))

theorem jointCheck_exact (tree : Tree arity) (masks : Fin (leftCopies + rightCopies) → List Nat → Bool) :
    (jointCheck left right).HoldsOn tree.structure Fin.elim0 masks ↔
      (InDomain left tree ∧ InDomain right tree) ∧ JointAt left right tree masks := by
  have noSets : masks ∘ (Fin.elim0 : Fin 0 → Fin (leftCopies + rightCopies)) = Fin.elim0 :=
    funext fun i => i.elim0
  simp only [jointCheck, Formula.HoldsOn, Formula.holdsOn_rename, Function.comp_id,
    noSets, copyChecks_exact, InDomain, JointAt]

def readMasks {sets : Nat} (tree : Marked arity sets) (index : Fin sets) (path : List Nat) : Bool :=
  (extraAt tree ⟨Fin.elim0, fun _ => false⟩ path).set index

theorem annotated_readMasks {sets : Nat} (tree : Marked arity sets) :
    AnnotatedAt tree.unmark tree Fin.elim0 (readMasks tree) := by
  intro path
  rw [Tree.unmark_atAddress]
  cases found : tree.atAddress path with
  | none => rfl
  | some entry =>
    rcases entry with ⟨symbol, ⟨nodes, sets⟩⟩
    have nodesEmpty : nodes = Fin.elim0 := funext fun i => i.elim0
    subst nodes
    simp only [Option.map_some, marksFor]
    have setsEqual : (fun i => readMasks tree i path) = sets := by
      funext i
      simp [readMasks, extraAt, found]
    rw [setsEqual]
    exact congrArg (fun node => some (symbol, (⟨node, sets⟩ : Marks 0 _))) (funext fun i => i.elim0)

def compile [DecidableEq Symbol] (arity : Symbol → Nat) : FiniteMachine (markedArity arity 0 (leftCopies + rightCopies)) :=
  (jointCheck left right).simplify.compileMarked arity

theorem compile_exact [DecidableEq Symbol] (tree : Marked arity (leftCopies + rightCopies)) :
    (compile left right arity).accepts tree = true ↔
      (InDomain left tree.unmark ∧ InDomain right tree.unmark) ∧ JointAt left right tree.unmark (readMasks tree) := by
  rw [compile, Formula.compileMarked_exact, Formula.markedDenote_exact _ (annotated_readMasks tree) (fun i => i.elim0),
    Formula.simplify_exact, jointCheck_exact]

noncomputable def actualMasks (tree : Tree arity) : Fin (leftCopies + rightCopies) → List Nat → Bool := by
  classical
  exact Fin.addCases (fun copy path => decide (ActiveAt left tree copy path))
    (fun copy path => decide (ActiveAt right tree copy path))

noncomputable def markActual (tree : Tree arity) : Marked arity (leftCopies + rightCopies) :=
  tree.decoratePaths (fun path => ⟨Fin.elim0, fun set => actualMasks left right tree set path⟩) []

@[simp] theorem unmark_markActual (tree : Tree arity) : (markActual left right tree).unmark = tree :=
  Tree.unmark_decoratePaths tree _ []

theorem readMasks_markActual (tree : Tree arity) (set : Fin (leftCopies + rightCopies))
    {path : List Nat} {symbol : Symbol} (present : tree.atAddress path = some symbol) :
    readMasks (markActual left right tree) set path = actualMasks left right tree set path := by
  simp [readMasks, extraAt, markActual, Tree.decoratePaths_atAddress, present]

theorem markActual_accepted [DecidableEq Symbol] (tree : Tree arity)
    (domainL : InDomain left tree) (domainR : InDomain right tree) :
    (compile left right arity).accepts (markActual left right tree) = true := by
  rw [compile_exact, unmark_markActual]
  refine ⟨⟨domainL, domainR⟩, ?_, ?_⟩
  · rintro copy path ⟨symbol, present⟩
    rw [readMasks_markActual left right tree _ present]
    classical
    simp [actualMasks]
  · rintro copy path ⟨symbol, present⟩
    rw [readMasks_markActual left right tree _ present]
    classical
    simp [actualMasks]


section Cardinality

variable [DecidableEq Symbol]

def activeIndices {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots)
    (tree : Tree arity) (copy : Fin copies) : Finset (Fin tree.addresses.length) :=
  Finset.univ.filter fun index =>
    ∃ label, (spec.label copy label).evaluate tree.flatten (Fin.cons index Fin.elim0) Fin.elim0 = true

theorem mem_activeIndices {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots)
    (tree : Tree arity) (copy : Fin copies) (index : Fin tree.addresses.length) :
    index ∈ activeIndices spec tree copy ↔ ActiveAt spec tree copy (tree.coordinate index) := by
  have address : tree.coordinate ∘ (Fin.cons index Fin.elim0) = Fin.cons (tree.coordinate index) Fin.elim0 := by
    funext i
    exact Fin.cases rfl (fun j => j.elim0) i
  simp only [activeIndices, Finset.mem_filter, Finset.mem_univ, true_and, Formula.evaluate_iff, ActiveAt]
  apply exists_congr
  intro label
  rw [← address]
  exact tree.flatten_exact.holds_exact _ _ _ _ (fun set => set.elim0)

def activeVertices {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots)
    (tree : Tree arity) : Finset (Vertex copies tree.addresses.length) :=
  Finset.univ.filter fun vertex => vertex.2 ∈ activeIndices spec tree vertex.1

def activeSize {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots)
    (tree : Tree arity) : Nat := (activeVertices spec tree).card

theorem activeSize_sum {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots)
    (tree : Tree arity) : activeSize spec tree = ∑ copy, (activeIndices spec tree copy).card := by
  rw [activeSize, Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (t := Finset.univ) (fun x _ => Finset.mem_univ x.1)]
  apply Finset.sum_congr rfl
  intro copy _
  have image :
      (activeIndices spec tree copy).image (Prod.mk copy) =
        (activeVertices spec tree).filter (fun vertex => vertex.1 = copy) := by
    ext ⟨c, i⟩
    simp only [Finset.mem_image, Prod.mk.injEq, Finset.mem_filter, activeVertices, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, present, rfl, rfl⟩
      exact ⟨present, rfl⟩
    · rintro ⟨present, rfl⟩
      exact ⟨i, present, rfl, rfl⟩
  rw [← image, Finset.card_image_of_injective _ (fun _ _ same => congrArg Prod.snd same)]

theorem activeVertices_evaluated {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots)
    (tree : Tree arity) {output : Relations labels copies slots tree.addresses.length}
    (evaluated : spec.evaluate tree.flatten = some output) :
    activeVertices spec tree = Finset.univ.filter output.Active := by
  have exactOutput := spec.evaluate_spec tree.flatten
  rw [evaluated] at exactOutput
  ext ⟨copy, index⟩
  simp only [activeVertices, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [activeIndices, Finset.mem_filter, Finset.mem_univ, true_and, Relations.Active, Formula.evaluate_iff]
  exact exists_congr fun label => (exactOutput.2.1 copy index label).symm

private theorem markCount_active {labels copies slots sets : Nat}
    (spec : Interpretation Symbol labels copies slots) (tree : Marked arity sets)
    (copy : Fin copies) (set : Fin sets)
    (agree : ∀ path, tree.unmark.structure.active path →
      (readMasks tree set path = true ↔ ActiveAt spec tree.unmark copy path)) :
    markCount (fun entry => entry.2.set set) tree = (activeIndices spec tree.unmark copy).card := by
  have image : (activeIndices spec tree.unmark copy).image tree.unmark.coordinate =
      (tree.markedPaths (fun entry => entry.2.set set)).toFinset := by
    ext path
    rw [Finset.mem_image, List.mem_toFinset, Tree.mem_markedPaths]
    constructor
    · rintro ⟨index, valid, rfl⟩
      obtain ⟨symbol, present⟩ := tree.unmark.flatten_exact.active index
      have actual := label_extraAt (fallback := ⟨Fin.elim0, fun _ => false⟩) present
      exact ⟨_, actual, (agree _ ⟨symbol, present⟩).mpr ((mem_activeIndices spec _ _ _).mp valid)⟩
    · rintro ⟨⟨symbol, masks⟩, present, active⟩
      have unmarked : tree.unmark.atAddress path = some symbol := by
        rw [Tree.unmark_atAddress, present]
        rfl
      have selected : readMasks tree set path = true := by
        simpa [readMasks, extraAt, present] using active
      obtain ⟨index, rfl⟩ := tree.unmark.flatten_exact.covers path ⟨symbol, unmarked⟩
      exact ⟨index, (mem_activeIndices spec _ _ _).mpr ((agree _ ⟨symbol, unmarked⟩).mp selected), rfl⟩
  rw [← Tree.markedPaths_length, ← List.toFinset_card_of_nodup (tree.markedPaths_nodup _), ← image,
    Finset.card_image_of_injective _ tree.unmark.flatten_exact.unique]

end Cardinality

def markTally {sets copies : Nat} (index : Fin copies → Fin sets) (tree : Marked arity sets) : Nat :=
  ∑ c, markCount (fun entry => entry.2.set (index c)) tree

private theorem nat_sum_ofFn {n : Nat} (f : Fin n → Nat) : (List.ofFn f).sum = ∑ i, f i := by
  rw [List.ofFn_eq_map, ← List.sum_toFinset f (List.nodup_finRange n), List.toFinset_finRange]

theorem markTally_node {sets copies : Nat} (index : Fin copies → Fin sets) (label : Symbol × Marks 0 sets)
    (children : Fin (arity label.1) → Marked arity sets) :
    markTally index (.node label children) =
      (∑ c, (label.2.set (index c)).toNat) + ∑ j, markTally index (children j) := by
  have copy_node (c : Fin copies) :
      markCount (fun entry => entry.2.set (index c)) (.node label children : Marked arity sets) =
        (label.2.set (index c)).toNat + (List.ofFn (fun i =>
          markCount (fun entry => entry.2.set (index c)) (children i))).sum :=
    Tree.fold_node _ _ _
  simp only [markTally, copy_node, nat_sum_ofFn, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

theorem markTally_activeSize [DecidableEq Symbol] {labels copies slots sets : Nat}
    (spec : Interpretation Symbol labels copies slots) (index : Fin copies → Fin sets) (tree : Marked arity sets)
    (agree : ∀ copy path, tree.unmark.structure.active path →
      (readMasks tree (index copy) path = true ↔ ActiveAt spec tree.unmark copy path)) :
    markTally index tree = activeSize spec tree.unmark := by
  rw [markTally, activeSize_sum]
  exact Finset.sum_congr rfl fun c _ => markCount_active spec tree c (index c) (agree c)

def signedContribution (leftCopies rightCopies : Nat) (marks : Marks 0 (leftCopies + rightCopies)) : Int :=
  ((∑ c : Fin leftCopies, (marks.set (Fin.castAdd rightCopies c)).toNat : Nat) : Int) -
    ((∑ c : Fin rightCopies, (marks.set (Fin.natAdd leftCopies c)).toNat : Nat) : Int)

def weighted [DecidableEq Symbol] (arity : Symbol → Nat) :
    WeightedTree (markedArity arity 0 (leftCopies + rightCopies)) (compile left right arity).State :=
  ⟨(compile left right arity).machine, fun entry _ => signedContribution leftCopies rightCopies entry.2⟩

private theorem total_eq_tallies [DecidableEq Symbol] (tree : Marked arity (leftCopies + rightCopies)) :
    ((weighted left right arity).evaluate tree).2 =
      (markTally (Fin.castAdd rightCopies) tree : Int) - (markTally (Fin.natAdd leftCopies) tree : Int) := by
  induction tree with
  | node label children ih =>
    rw [WeightedTree.evaluate_weight_node, markTally_node, markTally_node]
    change signedContribution _ _ label.2 + (∑ i, ((weighted left right arity).evaluate (children i)).2) = _
    unfold signedContribution
    simp only [ih, Int.natCast_add, Nat.cast_sum, Finset.sum_sub_distrib]
    let rootL : Int := ∑ c : Fin leftCopies, ((label.2.set (Fin.castAdd rightCopies c)).toNat : Int)
    let rootR : Int := ∑ c : Fin rightCopies, ((label.2.set (Fin.natAdd leftCopies c)).toNat : Int)
    let childL : Int := ∑ i : Fin (arity label.1), (markTally (Fin.castAdd rightCopies) (children i) : Int)
    let childR : Int := ∑ i : Fin (arity label.1), (markTally (Fin.natAdd leftCopies) (children i) : Int)
    change rootL - rootR + (childL - childR) = rootL + childL - (rootR + childR)
    omega

theorem total_eq_size_difference [DecidableEq Symbol] (tree : Marked arity (leftCopies + rightCopies))
    (accepted : (compile left right arity).accepts tree = true) :
    ((weighted left right arity).evaluate tree).2 =
      (activeSize left tree.unmark : Int) - (activeSize right tree.unmark : Int) := by
  obtain ⟨_, checkL, checkR⟩ := (compile_exact left right tree).mp accepted
  rw [total_eq_tallies, markTally_activeSize left _ tree checkL, markTally_activeSize right _ tree checkR]

def markedSymbols (symbols : List Symbol) (sets : Nat) : List (Symbol × Marks 0 sets) :=
  symbols.flatMap fun name => (assignments 2 sets).map fun assignment =>
    (name, ⟨Fin.elim0, fun i => decide (assignment i = 1)⟩)

theorem mem_markedSymbols (symbols : List Symbol) (complete : ∀ name, name ∈ symbols)
    (sets : Nat) (entry : Symbol × Marks 0 sets) : entry ∈ markedSymbols symbols sets := by
  rcases entry with ⟨symbol, ⟨nodeBits, setBits⟩⟩
  have noNodes : nodeBits = Fin.elim0 := funext fun i => i.elim0
  subst nodeBits
  refine List.mem_flatMap.mpr ⟨symbol, complete symbol, List.mem_map.mpr ?_⟩
  let assignment (i : Fin sets) : Fin 2 := if setBits i then 1 else 0
  refine ⟨assignment, mem_assignments 2 sets assignment, ?_⟩
  have sameSetBits : (fun i => decide (assignment i = 1)) = setBits := by
    funext i
    cases h : setBits i <;> simp [assignment, h]
  rw [sameSetBits]

def hasSizeDifference [DecidableEq Symbol] (arity : Symbol → Nat) (symbols : List Symbol) : Bool :=
  letI := (compile left right arity).equality
  letI : Finite (compile left right arity).State := @Finite.of_fintype _ ((compile left right arity).finite ())
  (weighted left right arity).hasNonzeroDiscovered (markedSymbols symbols (leftCopies + rightCopies))

theorem hasSizeDifference_exact [DecidableEq Symbol] (symbols : List Symbol) (complete : ∀ name, name ∈ symbols) :
    hasSizeDifference left right arity symbols = true ↔
      ∃ tree : Tree arity, (InDomain left tree ∧ InDomain right tree) ∧ activeSize left tree ≠ activeSize right tree := by
  let _ := (compile left right arity).equality
  let _ : Finite (compile left right arity).State := @Finite.of_fintype _ ((compile left right arity).finite ())
  rw [hasSizeDifference, WeightedTree.hasNonzeroDiscovered_exact _ _ (mem_markedSymbols symbols complete _)]
  constructor
  · rintro ⟨tree, (accepted : (compile left right arity).accepts tree = true), nonzero⟩
    have domains := ((compile_exact left right tree).mp accepted).1
    rw [total_eq_size_difference left right tree accepted] at nonzero
    exact ⟨tree.unmark, domains, by omega⟩
  · rintro ⟨tree, ⟨domainL, domainR⟩, different⟩
    have accepted := markActual_accepted left right tree domainL domainR
    refine ⟨markActual left right tree, accepted, ?_⟩
    rw [total_eq_size_difference left right _ accepted, unmark_markActual]
    omega


theorem activeSize_evaluateTree [DecidableEq Symbol] {labels copies slots : Nat}
    (spec : Interpretation Symbol labels copies slots) (outputArity : Fin labels → Nat)
    (tree : Tree arity) {output : Tree outputArity}
    (evaluated : spec.evaluateTree outputArity tree = some output) :
    activeSize spec tree = output.addresses.length := by
  obtain ⟨graph, graphAt, reconstructed⟩ := Option.bind_eq_some_iff.mp evaluated
  obtain ⟨root, _, view⟩ := Relations.reconstruct_finiteView graph reconstructed
  have image : (Finset.univ : Finset (Fin output.addresses.length)).image (graph.atIndex root output) =
      Finset.univ.filter graph.Active := by
    ext node
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, eq⟩ => eq ▸ view.active i, view.covers node⟩
  rw [activeSize, activeVertices_evaluated spec tree graphAt, ← image, Finset.card_image_of_injective _ view.unique]
  simp

theorem evaluateTree_of_valid [Fintype Symbol] [DecidableEq Symbol] {labels copies slots : Nat}
    (spec : Interpretation Symbol labels copies slots) (outputArity : Fin labels → Nat)
    (tree : Tree arity) (valid : spec.checkDomain arity outputArity = true) (domain : InDomain spec tree) :
    ∃ output, spec.evaluateTree outputArity tree = some output := by
  have allow := (Formula.holds_flatten tree spec.domain).mpr domain
  cases graphAt : spec.evaluate tree.flatten with
  | none =>
    have impossible := spec.evaluate_spec tree.flatten
    rw [graphAt] at impossible
    exact (impossible allow).elim
  | some graph =>
    have ranked := (spec.checkDomain_exact outputArity).mp valid tree graph graphAt
    obtain ⟨_, checked⟩ := (graph.check_some_iff outputArity).mpr ranked
    obtain ⟨output, reconstruct, _⟩ := graph.reconstruct_checked checked
    exact ⟨output, by simp [Interpretation.evaluateTree, graphAt, reconstruct]⟩

theorem hasSizeDifference_evaluateTree_exact [Fintype Symbol] [DecidableEq Symbol]
    (symbols : List Symbol) (complete : ∀ name, name ∈ symbols)
    (leftArity : Fin leftLabels → Nat) (rightArity : Fin rightLabels → Nat)
    (validLeft : left.checkDomain arity leftArity = true) (validRight : right.checkDomain arity rightArity = true) :
    hasSizeDifference left right arity symbols = true ↔
      ∃ (tree : Tree arity) (outL : Tree leftArity) (outR : Tree rightArity),
        left.evaluateTree leftArity tree = some outL ∧ right.evaluateTree rightArity tree = some outR ∧
          outL.addresses.length ≠ outR.addresses.length := by
  rw [hasSizeDifference_exact left right symbols complete]
  constructor
  · rintro ⟨tree, ⟨leftDomain, rightDomain⟩, diff⟩
    obtain ⟨outL, atL⟩ := evaluateTree_of_valid left leftArity tree validLeft leftDomain
    obtain ⟨outR, atR⟩ := evaluateTree_of_valid right rightArity tree validRight rightDomain
    rw [activeSize_evaluateTree left leftArity tree atL, activeSize_evaluateTree right rightArity tree atR] at diff
    exact ⟨tree, outL, outR, atL, atR, diff⟩
  · rintro ⟨tree, outL, outR, atL, atR, diff⟩
    have domain_of_evaluated {labels copies slots : Nat} (spec : Interpretation Symbol labels copies slots)
        (outArity : Fin labels → Nat) {output : Tree outArity}
        (success : spec.evaluateTree outArity tree = some output) : InDomain spec tree := by
      obtain ⟨graph, graphAt, _⟩ := Option.bind_eq_some_iff.mp success
      have permitted := spec.evaluate_spec tree.flatten
      rw [graphAt] at permitted
      exact (Formula.holds_flatten tree spec.domain).mp permitted.1
    refine ⟨tree, ⟨domain_of_evaluated left leftArity atL, domain_of_evaluated right rightArity atR⟩, ?_⟩
    rw [activeSize_evaluateTree left leftArity tree atL, activeSize_evaluateTree right rightArity tree atR]
    exact diff

section Examples

private def exampleArity (symbol : Fin 2) : Nat := if symbol = 0 then 0 else 2

private def identity : Interpretation (Fin 2) 2 1 2 where
  domain := .truth
  label _ symbol := .labeled symbol 0
  child _ _ slot := .child slot.val 0 1

private def justRoot : Formula (Fin 2) 1 0 :=
  .negate (.chooseNode (Formula.anyOf [.child 0 0 1, .child 1 0 1]))

private def single : Interpretation (Fin 2) 2 1 0 where
  domain := .truth
  label _ symbol := if symbol = 0 then justRoot else .negate .truth
  child _ _ slot := slot.elim0

private def exampleLeaf : Tree exampleArity := .node 0 Fin.elim0

private def exampleFork : Tree exampleArity := .node 1 (fun _ => exampleLeaf)

#guard (identity.evaluateTree exampleArity exampleFork |>.map (fun tree => tree.addresses.length)) == some 3
#guard (single.evaluateTree exampleArity exampleFork |>.map (fun tree => tree.addresses.length)) == some 1
private def forkMarks (path : List Nat) : Marks 0 2 :=
  ⟨Fin.elim0, fun i => if i = 0 then true else decide (path = [])⟩

#guard (compile identity single exampleArity).accepts (exampleFork.decoratePaths forkMarks [])
#guard !(compile identity single exampleArity).accepts
  (exampleFork.decoratePaths (fun _ => (⟨Fin.elim0, fun _ => true⟩ : Marks 0 2)) [])

private def constantLeaf : Interpretation Unit 2 1 0 where
  domain := .truth
  label _ name := if name = 0 then .truth else .negate .truth
  child _ _ slot := slot.elim0

private def constantEdge : Interpretation Unit 2 2 1 where
  domain := .truth
  label copy name := if copy.val + name.val = 1 then .truth else .negate .truth
  child first second _ := if first = 0 ∧ second = 1 then .same 0 1 else .negate .truth

private def unaryArity (symbol : Fin 2) : Nat := symbol.val
private def nullaryArity (_ : Unit) : Nat := 0
private def unitTree : Tree nullaryArity := .node () Fin.elim0

#guard (constantLeaf.evaluateTree unaryArity unitTree |>.map (fun tree => tree.addresses.length)) == some 1
#guard (constantEdge.evaluateTree unaryArity unitTree |>.map (fun tree => tree.addresses.length)) == some 2
#guard hasSizeDifference constantLeaf constantEdge nullaryArity [()]
#guard !(hasSizeDifference constantLeaf constantLeaf nullaryArity [()])

end Examples

end RwLog.Optimized.MsoTree.OutputSize
