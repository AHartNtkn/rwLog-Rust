import RwLog.Optimized.MsoTree.OutputCatalog

/-! Transport the ordered output of an MSO pipeline through the active copies. -/

namespace RwLog.Optimized.MsoTree

open MacroTree

namespace Relations

variable {labels oldCopies newCopies slots oldSize newSize : Nat}

structure GraphMap (old : Relations labels oldCopies slots oldSize) (new : Relations labels newCopies slots newSize)
    (lift : Vertex oldCopies oldSize → Vertex newCopies newSize) : Prop where
  injective : Function.Injective lift
  coversActive : ∀ x, new.Active x → ∃ y, lift y = x
  coversEdge : ∀ slot x y, new.child slot x y = true → (∃ x', lift x' = x) ∧ (∃ y', lift y' = y)
  label : ∀ x name, new.label (lift x) name = true ↔ old.label x name = true
  edge : ∀ slot x y, new.child slot (lift x) (lift y) = true ↔ old.child slot x y = true

variable {old : Relations labels oldCopies slots oldSize} {new : Relations labels newCopies slots newSize}
variable {lift : Vertex oldCopies oldSize → Vertex newCopies newSize} (map : GraphMap old new lift)

include map

theorem GraphMap.active (node : Vertex oldCopies oldSize) : new.Active (lift node) ↔ old.Active node := by
  exact exists_congr (map.label node)

theorem GraphMap.rank {arity : Fin labels → Nat} {root : Vertex oldCopies oldSize} (ranked : old.Ranked arity root) :
    new.Ranked arity (lift root) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x a b first second
    obtain ⟨source, rfl⟩ := map.coversActive x ⟨a, first⟩
    exact ranked.localRules.1 source a b ((map.label source a).mp first) ((map.label source b).mp second)
  · intro x label named
    obtain ⟨source, rfl⟩ := map.coversActive x ⟨label, named⟩
    obtain ⟨bound, all⟩ := ranked.localRules.2.1 source label ((map.label source label).mp named)
    refine ⟨bound, fun slot valid => ?_⟩
    obtain ⟨child, exactEdge⟩ := all slot valid
    exact ⟨lift child, (map.edge slot source child).mpr exactEdge⟩
  · intro slot x y edge
    obtain ⟨⟨first, rfl⟩, ⟨second, rfl⟩⟩ := map.coversEdge slot x y edge
    obtain ⟨firstActive, secondActive, legal⟩ := ranked.localRules.2.2.1 slot first second ((map.edge _ _ _).mp edge)
    exact ⟨(map.active first).mpr firstActive, (map.active second).mpr secondActive,
      fun a labeled => legal a ((map.label first a).mp labeled)⟩
  · intro slot x y z first second
    obtain ⟨⟨parent, rfl⟩, ⟨left, rfl⟩⟩ := map.coversEdge slot x y first
    obtain ⟨_, ⟨right, rfl⟩⟩ := map.coversEdge slot (lift parent) z second
    exact congrArg lift (ranked.localRules.2.2.2.1 slot parent left right ((map.edge _ _ _).mp first) ((map.edge _ _ _).mp second))
  · intro slot other x y z first second
    obtain ⟨⟨parent, rfl⟩, ⟨child, rfl⟩⟩ := map.coversEdge slot x z first
    obtain ⟨⟨otherParent, rfl⟩, _⟩ := map.coversEdge other y (lift child) second
    obtain ⟨parents, positions⟩ := ranked.localRules.2.2.2.2 slot other parent otherParent child
      ((map.edge _ _ _).mp first) ((map.edge _ _ _).mp second)
    exact ⟨congrArg lift parents, positions⟩
  · refine ⟨(map.active root).mpr ranked.rootRules.1, fun parent slot => ?_⟩
    by_cases incoming : new.child slot parent (lift root) = true
    · obtain ⟨⟨source, rfl⟩, _⟩ := map.coversEdge slot parent (lift root) incoming
      have forbidden := (map.edge _ _ _).mp incoming
      rw [ranked.rootRules.2 source slot] at forbidden
      contradiction
    · exact Bool.eq_false_iff.mpr incoming
  · intro x active
    obtain ⟨source, rfl⟩ := map.coversActive x active
    have path := ranked.connected source ((map.active source).mp active)
    induction path with
    | start => exact .start
    | extend _ edge ih =>
      obtain ⟨slot, found⟩ := edge
      have live := (ranked.localRules.2.2.1 slot _ _ found).1
      exact .extend (ih ((map.active _).mpr live)) ⟨slot, (map.edge _ _ _).mpr found⟩

theorem GraphMap.view {size : Nat} {inView : Input (Fin labels) size} {assign : Fin size → Vertex oldCopies oldSize}
    (original : FiniteView old.structure inView assign) : FiniteView new.structure inView (lift ∘ assign) where
  active x := (map.active (assign x)).mpr (original.active x)
  covers x active := by
    obtain ⟨source, found⟩ := map.coversActive x active
    obtain ⟨i, exactSource⟩ := original.covers source ((map.active source).mp (found.symm ▸ active))
    exact ⟨i, (congrArg lift exactSource).trans found⟩
  unique := map.injective.comp original.unique
  label x name := (original.label x name).trans (map.label (assign x) name).symm
  child position parent node := (original.child position parent node).trans
    (exists_congr fun slot => and_congr_right fun _ => (map.edge slot (assign parent) (assign node)).symm)

omit map in
private theorem rankView_sameTree {arity : Fin labels → Nat} {first second : Tree arity}
    (bounds : ∀ label, arity label ≤ slots)
    {firstIndex : Fin first.addresses.length → Vertex newCopies newSize}
    {secondIndex : Fin second.addresses.length → Vertex newCopies newSize}
    (firstView : FiniteView new.structure first.flatten firstIndex)
    (secondView : FiniteView new.structure second.flatten secondIndex) : first = second := by
  let shape := treeSentence slots first
  have trueOnFirst : shape.HoldsOn first.structure Fin.elim0 Fin.elim0 := (treeSentence_exact slots bounds first first).mpr rfl
  have trueOnGraph := (firstView.holds_closed shape).mp ((Formula.holds_flatten first shape).mpr trueOnFirst)
  have trueOnSecond := (Formula.holds_flatten second shape).mp ((secondView.holds_closed shape).mpr trueOnGraph)
  exact ((treeSentence_exact slots bounds first second).mp trueOnSecond).symm

theorem GraphMap.reconstruct {arity : Fin labels → Nat} (bounds : ∀ label, arity label ≤ slots)
    {tree : Tree arity} (oldResult : old.reconstruct arity = some tree) : new.reconstruct arity = some tree := by
  obtain ⟨root, checked, firstView⟩ := old.reconstruct_finiteView oldResult
  have ranked := map.rank (old.check_sound arity checked)
  obtain ⟨newRoot, newCheck⟩ := (new.check_some_iff arity).mpr ⟨lift root, ranked⟩
  obtain ⟨result, newResult, secondView⟩ := new.reconstruct_checked newCheck
  have same := rankView_sameTree (new := new) bounds (map.view firstView) secondView
  rwa [← same] at newResult

end Relations

private theorem FiniteView.holds_withoutSets {Symbol Node : Type} {size nodes : Nat}
    {graph : RelationalStructure Symbol Node} {input : Input Symbol size} {assign : Fin size → Node}
    (view : FiniteView graph input assign) (formula : Formula Symbol nodes 0) (values : Fin nodes → Fin size) :
    formula.Holds input values Fin.elim0 ↔ formula.HoldsOn graph (assign ∘ values) Fin.elim0 :=
  view.holds_exact formula values Fin.elim0 Fin.elim0 (fun impossible => impossible.elim0)

private theorem liftedOne {size : Nat} {Node : Type} (assign : Fin size → Node) (node : Fin size) :
    assign ∘ Fin.cons node Fin.elim0 = Fin.cons (assign node) Fin.elim0 :=
  funext fun i => Fin.cases rfl (fun empty => empty.elim0) i

private theorem liftedTwo {size : Nat} {Node : Type} (assign : Fin size → Node) (first second : Fin size) :
    assign ∘ Fin.cons first (Fin.cons second Fin.elim0) = Fin.cons (assign first) (Fin.cons (assign second) Fin.elim0) :=
  funext fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun empty => empty.elim0) j) i


section Composition

variable {Symbol : Type} [DecidableEq Symbol]
variable {middleLabels upstreamCopies middleSlots labels downstreamCopies slots inputSize middleSize : Nat}
variable (upstream : Interpretation Symbol middleLabels upstreamCopies middleSlots)
variable (downstream : Interpretation (Fin middleLabels) labels downstreamCopies slots)

private def composeVertex (assign : Fin middleSize → Vertex upstreamCopies inputSize)
    (vertex : Vertex downstreamCopies middleSize) : Vertex (downstreamCopies * upstreamCopies) inputSize :=
  (finProdFinEquiv (vertex.1, (assign vertex.2).1), (assign vertex.2).2)

private theorem evaluate_none_iff {Label : Type} [DecidableEq Label] {ls cs ss n : Nat}
    (spec : Interpretation Label ls cs ss) (input : Input Label n) :
    spec.evaluate input = none ↔ ¬ spec.domain.Holds input Fin.elim0 Fin.elim0 := by
  have checked := spec.evaluate_spec input
  cases result : spec.evaluate input with
  | none =>
    rw [result] at checked
    simp [checked]
  | some graph =>
    rw [result] at checked
    simp [checked.1]

theorem Interpretation.compose_none_iff (input : Input Symbol inputSize) (middleInput : Input (Fin middleLabels) middleSize)
    {middle : Relations middleLabels upstreamCopies middleSlots inputSize}
    (first : upstream.evaluate input = some middle) {assign : Fin middleSize → Vertex upstreamCopies inputSize}
    (view : FiniteView middle.structure middleInput assign) :
    (upstream.compose downstream).evaluate input = none ↔ downstream.evaluate middleInput = none := by
  rw [evaluate_none_iff, evaluate_none_iff, upstream.compose_domain downstream input first, view.holds_closed]

theorem Interpretation.compose_graphMap (input : Input Symbol inputSize) (middleInput : Input (Fin middleLabels) middleSize)
    {middle : Relations middleLabels upstreamCopies middleSlots inputSize}
    {sequential : Relations labels downstreamCopies slots middleSize}
    {combined : Relations labels (downstreamCopies * upstreamCopies) slots inputSize}
    (first : upstream.evaluate input = some middle) (last : downstream.evaluate middleInput = some sequential)
    (both : (upstream.compose downstream).evaluate input = some combined)
    {assign : Fin middleSize → Vertex upstreamCopies inputSize} (view : FiniteView middle.structure middleInput assign) :
    Relations.GraphMap sequential combined (composeVertex assign) := by
  have localFormulas := downstream.interprets_of_evaluate middleInput last
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y same
    have packed : (x.1, (assign x.2).1) = (y.1, (assign y.2).1) := finProdFinEquiv.injective (congrArg Prod.fst same)
    have sameCopy : x.1 = y.1 := congrArg (fun pair : Fin downstreamCopies × Fin upstreamCopies => pair.1) packed
    have sameSource : (assign x.2).1 = (assign y.2).1 :=
      congrArg (fun pair : Fin downstreamCopies × Fin upstreamCopies => pair.2) packed
    have sameIndex : (assign x.2).2 = (assign y.2).2 :=
      congrArg (fun pair : Vertex (downstreamCopies * upstreamCopies) inputSize => pair.2) same
    exact Prod.ext sameCopy (view.unique (Prod.ext sameSource sameIndex))
  · rintro ⟨copy, node⟩ ⟨label, present⟩
    obtain ⟨⟨down, up⟩, rfl⟩ := finProdFinEquiv.surjective copy
    have found := (upstream.compose_labels downstream input first both up down node label).mp present
    obtain ⟨index, exactIndex⟩ := view.covers (up, node) found.1
    exact ⟨(down, index), by simp [composeVertex, exactIndex]⟩
  · rintro slot ⟨firstCopy, firstNode⟩ ⟨secondCopy, secondNode⟩ present
    obtain ⟨⟨firstDown, firstUp⟩, rfl⟩ := finProdFinEquiv.surjective firstCopy
    obtain ⟨⟨secondDown, secondUp⟩, rfl⟩ := finProdFinEquiv.surjective secondCopy
    have found := (upstream.compose_children downstream input first both firstUp secondUp firstDown secondDown firstNode secondNode slot).mp present
    obtain ⟨i, foundI⟩ := view.covers (firstUp, firstNode) found.1
    obtain ⟨j, foundJ⟩ := view.covers (secondUp, secondNode) found.2.1
    exact ⟨⟨(firstDown, i), by simp [composeVertex, foundI]⟩, ⟨(secondDown, j), by simp [composeVertex, foundJ]⟩⟩
  · rintro ⟨down, index⟩ name
    have lifted := view.holds_withoutSets (downstream.label down name) (Fin.cons index Fin.elim0)
    rw [liftedOne] at lifted
    rw [composeVertex, upstream.compose_labels downstream input first both, ← lifted, localFormulas.labeled]
    exact and_iff_right (view.active index)
  · rintro slot ⟨firstDown, i⟩ ⟨secondDown, j⟩
    have lifted := view.holds_withoutSets (downstream.child firstDown secondDown slot) (Fin.cons i (Fin.cons j Fin.elim0))
    rw [liftedTwo] at lifted
    rw [composeVertex, composeVertex, upstream.compose_children downstream input first both, ← lifted, localFormulas.child]
    change middle.Active (assign i) ∧ middle.Active (assign j) ∧ _ ↔ _
    exact ⟨fun allowed => allowed.2.2, fun holds => ⟨view.active i, view.active j, holds⟩⟩

end Composition


/-- Direct formula composition returns the same ordered tree as the executable pipeline. -/
theorem Interpretation.compose_evaluateTree {Symbol : Type} [Fintype Symbol] [DecidableEq Symbol]
    {middleLabels upstreamCopies middleSlots labels downstreamCopies slots : Nat}
    {inputArity : Symbol → Nat} {middleArity : Fin middleLabels → Nat} {outputArity : Fin labels → Nat}
    (upstream : Interpretation Symbol middleLabels upstreamCopies middleSlots)
    (downstream : Interpretation (Fin middleLabels) labels downstreamCopies slots)
    (firstValid : upstream.checkDomain inputArity middleArity = true)
    (lastValid : downstream.checkDomain middleArity outputArity = true)
    (bounds : ∀ label, outputArity label ≤ slots) (input : Tree inputArity) :
    (upstream.compose downstream).evaluateTree outputArity input =
      (upstream.evaluateTree middleArity input).bind (downstream.evaluateTree outputArity) := by
  cases first : upstream.evaluate input.flatten with
  | none =>
    have outside := upstream.compose_outside downstream input.flatten first
    simp [Interpretation.evaluateTree, first, outside]
  | some middle =>
    have ranked := (upstream.checkDomain_exact middleArity).mp firstValid input middle first
    obtain ⟨root, checked⟩ := (middle.check_some_iff middleArity).mpr ranked
    obtain ⟨middleTree, middleBuilt, view⟩ := middle.reconstruct_checked checked
    have noneIff := upstream.compose_none_iff downstream input.flatten middleTree.flatten first view
    cases last : downstream.evaluate middleTree.flatten with
    | none =>
      have outside := noneIff.mpr last
      simp [Interpretation.evaluateTree, first, middleBuilt, last, outside]
    | some sequential =>
      have lastRanked := (downstream.checkDomain_exact outputArity).mp lastValid middleTree sequential last
      obtain ⟨_, lastCheck⟩ := (sequential.check_some_iff outputArity).mpr lastRanked
      obtain ⟨output, finalBuilt, _⟩ := sequential.reconstruct_checked lastCheck
      cases both : (upstream.compose downstream).evaluate input.flatten with
      | none =>
        have impossible := noneIff.mp both
        rw [last] at impossible
        contradiction
      | some combined =>
        have map := upstream.compose_graphMap downstream input.flatten middleTree.flatten first last both view
        have direct := map.reconstruct bounds finalBuilt
        simp [Interpretation.evaluateTree, both, first, middleBuilt, last, finalBuilt, direct]

theorem Interpretation.evaluateTree_none_iff {Symbol : Type} [Fintype Symbol] [DecidableEq Symbol]
    {labels copies slots : Nat} {inputArity : Symbol → Nat} {outputArity : Fin labels → Nat}
    (spec : Interpretation Symbol labels copies slots) (valid : spec.checkDomain inputArity outputArity = true)
    (input : Tree inputArity) : spec.evaluateTree outputArity input = none ↔ spec.evaluate input.flatten = none := by
  cases found : spec.evaluate input.flatten with
  | none => simp [Interpretation.evaluateTree, found]
  | some graph =>
    have ranked := (spec.checkDomain_exact outputArity).mp valid input graph found
    obtain ⟨_, checked⟩ := (graph.check_some_iff outputArity).mpr ranked
    obtain ⟨tree, built, _⟩ := graph.reconstruct_checked checked
    simp [Interpretation.evaluateTree, found, built]

theorem Interpretation.preimageFormula_evaluateTree_exact {Symbol : Type} [DecidableEq Symbol]
    {labels copies slots : Nat} {inputArity : Symbol → Nat} {outputArity : Fin labels → Nat}
    (spec : Interpretation Symbol labels copies slots) (sentence : Formula (Fin labels) 0 0)
    (input : Tree inputArity) {output : Tree outputArity} (built : spec.evaluateTree outputArity input = some output) :
    ((spec.preimageFormula sentence).compileSimplified inputArity).accepts input = true ↔
      sentence.HoldsOn output.structure Fin.elim0 Fin.elim0 := by
  obtain ⟨graph, evaluated, reconstructed⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, view⟩ := graph.reconstruct_finiteView reconstructed
  rw [Formula.compileSimplified_agrees, spec.preimageFormula_exact sentence input output evaluated view]

def Interpretation.compilePipelinePreimage {Symbol : Type} [DecidableEq Symbol]
    {middleLabels upstreamCopies middleSlots labels downstreamCopies slots width : Nat}
    {inputArity : Symbol → Nat} {outputArity : Fin labels → Nat}
    (upstream : Interpretation Symbol middleLabels upstreamCopies middleSlots)
    (downstream : Interpretation (Fin middleLabels) labels downstreamCopies slots)
    (output : BottomUp outputArity (Fin width)) : FiniteMachine inputArity :=
  (upstream.preimageFormula (downstream.preimageSentence output)).compileSimplified inputArity

theorem Interpretation.compilePipelinePreimage_exact {Symbol : Type} [Fintype Symbol] [DecidableEq Symbol]
    {middleLabels upstreamCopies middleSlots labels downstreamCopies slots width : Nat}
    {inputArity : Symbol → Nat} {middleArity : Fin middleLabels → Nat} {outputArity : Fin labels → Nat}
    (upstream : Interpretation Symbol middleLabels upstreamCopies middleSlots)
    (downstream : Interpretation (Fin middleLabels) labels downstreamCopies slots)
    (upstreamValid : upstream.checkDomain inputArity middleArity = true)
    (downstreamValid : downstream.checkDomain middleArity outputArity = true)
    (output : BottomUp outputArity (Fin width)) (bounds : ∀ label, outputArity label ≤ slots) (input : Tree inputArity) :
    (upstream.compilePipelinePreimage downstream output).accepts input =
      ((upstream.evaluateTree middleArity input).bind (downstream.evaluateTree outputArity)).any output.accepts := by
  cases first : upstream.evaluateTree middleArity input with
  | none =>
    have unavailable := (upstream.evaluateTree_none_iff upstreamValid input).mp first
    rw [compilePipelinePreimage, Formula.compileSimplified_agrees]
    exact upstream.preimageFormula_declined _ input unavailable
  | some middle =>
    have preimage : (upstream.compilePipelinePreimage downstream output).accepts input =
        (downstream.compilePreimage output).accepts middle := by
      rw [Bool.eq_iff_iff, compilePipelinePreimage, upstream.preimageFormula_evaluateTree_exact _ input first,
        Interpretation.compilePreimage, Formula.compileClosed_exact]
    rw [preimage, Option.bind_some]
    cases last : downstream.evaluateTree outputArity middle with
    | none =>
      have unavailable := (downstream.evaluateTree_none_iff downstreamValid middle).mp last
      exact downstream.compilePreimage_declined output middle unavailable
    | some final =>
      exact Bool.eq_iff_iff.2 (downstream.compilePreimage_evaluateTree_exact output bounds middle last)

private def twoNodes : Interpretation Unit 2 2 1 where
  domain := .truth
  label copy name := if copy = name then .truth else .negate .truth
  child first second _ := if first = 0 ∧ second = 1 then .same 0 1 else .negate .truth

private def selectLeaf : Interpretation (Fin 2) 2 1 0 where
  domain := .chooseNode (.labeled 0 0)
  label _ name := if name = 1 then .labeled 1 0 else .negate .truth
  child _ _ slot := slot.elim0

private def oneNode : Tree (fun _ : Unit => 0) := .node () Fin.elim0
private def middleArity (label : Fin 2) : Nat := if label = 0 then 1 else 0

#guard ((twoNodes.compose selectLeaf).evaluateTree (fun _ => 0) oneNode).map Tree.rootLabel == some 1
#guard (((twoNodes.evaluateTree middleArity oneNode).bind (selectLeaf.evaluateTree (fun _ => 0))).map Tree.rootLabel) == some 1
#guard ((twoNodes.compose { selectLeaf with domain := .negate .truth }).evaluateTree (fun _ => 0) oneNode).isNone

private def acceptsLeaf : BottomUp (fun _ : Fin 2 => 0) (Fin 2) where
  transition label _ := label
  accepting state := state == 1

#guard (twoNodes.compilePipelinePreimage selectLeaf acceptsLeaf).accepts oneNode
#guard !(twoNodes.compilePipelinePreimage { selectLeaf with domain := .negate .truth } acceptsLeaf).accepts oneNode

end RwLog.Optimized.MsoTree
