import RwLog.Optimized.MsoTree.Pullback
import RwLog.Optimized.MsoTree.Reconstruction
import RwLog.Optimized.MacroTree.UnarySource.Compile

/-! A finite-copy MSO presentation of the checked unary source compiler. -/

namespace RwLog.Optimized.MsoTree.UnaryExpansion

open MacroTree.UnarySource (Shape)

def input (depth : Nat) : Input Bool (depth + 1) where
  label node := decide (node.val < depth)
  child position first second := decide (position = 0 ∧ second.val = first.val + 1)

def expansion (stride : Nat) : Interpretation Bool 2 (stride + 1) 1 where
  domain := .truth
  label copy label :=
    if label = 0 then
      if copy = 0 then .labeled false 0 else .negate .truth
    else if copy.val < stride then .labeled true 0 else .negate .truth
  child first second _ :=
    if first.val + 1 < stride ∧ second.val = first.val + 1 then
      .both (.labeled true 0) (.same 0 1)
    else if first.val + 1 = stride ∧ second = 0 then
      .both (.labeled true 0) (.child 0 0 1)
    else .negate .truth

def compile (shape : Shape) (program : Program) (name : Name) : Option (Interpretation Bool 2 (shape.stride + 1) 1) :=
  if shape.check program name then some (expansion shape.stride) else none

abbrev Level (stride depth : Nat) := Vertex (stride + 1) (depth + 1)

def rank {stride depth : Nat} (vertex : Level stride depth) : Nat := stride * vertex.2.val + vertex.1.val

def IsStep {stride depth : Nat} (vertex : Level stride depth) : Prop :=
  vertex.2.val < depth ∧ vertex.1.val < stride

def IsLeaf {stride depth : Nat} (vertex : Level stride depth) : Prop :=
  vertex.2.val = depth ∧ vertex.1.val = 0

theorem label_exact {stride depth : Nat} {output : Relations 2 (stride + 1) 1 (depth + 1)}
    (evaluated : (expansion stride).evaluate (input depth) = some output) (vertex : Level stride depth) (label : Fin 2) :
    output.label vertex label = true ↔
      (label = 0 ∧ IsLeaf vertex) ∨ (label = 1 ∧ IsStep vertex) := by
  have actual := (expansion stride).interprets_of_evaluate (input depth) evaluated
  rcases vertex with ⟨copy, node⟩
  rw [actual.labeled]
  have nodeBound := node.isLt
  by_cases atBase : label = 0
  · subst label
    by_cases zero : copy = 0
    · subst copy
      simp [expansion, input, Formula.Holds, IsLeaf]
      omega
    · have nonzero : copy.val ≠ 0 := fun value => zero (Fin.ext value)
      simp [expansion, input, Formula.Holds, IsLeaf, zero, nonzero]
  · have one : label = 1 := by apply Fin.ext; have bound := label.isLt; omega
    subst label
    by_cases inside : copy.val < stride <;> simp [expansion, input, Formula.Holds, IsStep, inside]

theorem child_exact {stride depth : Nat} {output : Relations 2 (stride + 1) 1 (depth + 1)}
    (evaluated : (expansion stride).evaluate (input depth) = some output)
    (first second : Level stride depth) (slot : Fin 1) :
    output.child slot first second = true ↔ first.2.val < depth ∧
      ((first.1.val + 1 < stride ∧ second.1.val = first.1.val + 1 ∧ second.2 = first.2) ∨
        (first.1.val + 1 = stride ∧ second.1.val = 0 ∧ second.2.val = first.2.val + 1)) := by
  have actual := (expansion stride).interprets_of_evaluate (input depth) evaluated
  rcases first with ⟨firstCopy, firstNode⟩
  rcases second with ⟨secondCopy, secondNode⟩
  rw [actual.child]
  by_cases sameNode : firstCopy.val + 1 < stride ∧ secondCopy.val = firstCopy.val + 1
  · have different : firstCopy.val + 1 ≠ stride := Nat.ne_of_lt sameNode.1
    simp [expansion, input, Formula.Holds, sameNode, different, eq_comm]
  · by_cases childNode : firstCopy.val + 1 = stride ∧ secondCopy = 0
    · simp [expansion, input, Formula.Holds, childNode]
    · have notCross : ¬ (firstCopy.val + 1 = stride ∧ secondCopy.val = 0) :=
        fun both => childNode ⟨both.1, Fin.ext both.2⟩
      simp [expansion, input, Formula.Holds, sameNode, childNode]
      tauto

theorem active_exact {stride depth : Nat} {output : Relations 2 (stride + 1) 1 (depth + 1)}
    (evaluated : (expansion stride).evaluate (input depth) = some output) (vertex : Level stride depth) :
    output.Active vertex ↔ IsStep vertex ∨ IsLeaf vertex := by
  constructor
  · rintro ⟨a, labelAt⟩
    rcases (label_exact evaluated vertex a).mp labelAt with leaf | step
    · exact Or.inr leaf.2
    · exact Or.inl step.2
  · rintro (step | leaf)
    · exact ⟨1, (label_exact evaluated vertex 1).mpr (Or.inr ⟨rfl, step⟩)⟩
    · exact ⟨0, (label_exact evaluated vertex 0).mpr (Or.inl ⟨rfl, leaf⟩)⟩

private theorem step_rank {stride depth : Nat} {vertex : Level stride depth} (isStep : IsStep vertex) :
    rank vertex < stride * depth := by
  unfold rank
  have falls := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt isStep.1)
  rw [Nat.mul_succ] at falls
  have inside := isStep.2
  omega

private theorem leaf_rank {stride depth : Nat} {vertex : Level stride depth} (isLeaf : IsLeaf vertex) :
    rank vertex = stride * depth := by simp [rank, isLeaf.1, isLeaf.2]

private theorem rank_bound {stride depth : Nat} {vertex : Level stride depth} (active : IsStep vertex ∨ IsLeaf vertex) :
    rank vertex ≤ stride * depth := active.elim (fun h => (step_rank h).le) (fun h => (leaf_rank h).le)

private theorem rank_unique {stride depth : Nat} {first second : Level stride depth}
    (firstActive : IsStep first ∨ IsLeaf first) (secondActive : IsStep second ∨ IsLeaf second)
    (same : rank first = rank second) : first = second := by
  rcases firstActive with stepFirst | leafFirst <;> rcases secondActive with stepSecond | leafSecond
  · have positive : 0 < stride := Nat.zero_lt_of_lt stepFirst.2
    have block (vertex : Level stride depth) (step : IsStep vertex) : rank vertex / stride = vertex.2.val := by
      simp [rank, Nat.mul_add_div positive, Nat.div_eq_of_lt step.2]
    have copy (vertex : Level stride depth) (step : IsStep vertex) : rank vertex % stride = vertex.1.val := by
      simp [rank, Nat.mod_eq_of_lt step.2]
    exact Prod.ext (Fin.ext ((copy first stepFirst).symm.trans ((congrArg (· % stride) same).trans (copy second stepSecond))))
      (Fin.ext ((block first stepFirst).symm.trans ((congrArg (· / stride) same).trans (block second stepSecond))))
  · exact False.elim ((step_rank stepFirst).ne (same.trans (leaf_rank leafSecond)))
  · exact False.elim ((step_rank stepSecond).ne (same.symm.trans (leaf_rank leafFirst)))
  · exact Prod.ext (Fin.ext (leafFirst.2.trans leafSecond.2.symm)) (Fin.ext (leafFirst.1.trans leafSecond.1.symm))

private theorem rank_coverage (stride depth ordinal : Nat) (inside : ordinal ≤ stride * depth) :
    ∃ vertex : Level stride depth, (IsStep vertex ∨ IsLeaf vertex) ∧ rank vertex = ordinal := by
  rcases Nat.lt_or_eq_of_le inside with earlier | last
  · have positive : 0 < stride := by
      by_contra! none
      rw [Nat.le_zero.mp none, Nat.zero_mul] at earlier
      exact Nat.not_lt_zero _ earlier
    have whole : ordinal / stride < depth := (Nat.div_lt_iff_lt_mul positive).mpr (by rwa [Nat.mul_comm])
    have rem : ordinal % stride < stride := Nat.mod_lt ordinal positive
    refine ⟨(⟨ordinal % stride, by omega⟩, ⟨ordinal / stride, by omega⟩), Or.inl ⟨whole, rem⟩, ?_⟩
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div ordinal stride)
  · exact ⟨(0, ⟨depth, Nat.lt_succ_self depth⟩), Or.inr ⟨rfl, rfl⟩, by simp [rank, last]⟩

private theorem child_ranks {stride depth : Nat} {output : Relations 2 (stride + 1) 1 (depth + 1)}
    (evaluated : (expansion stride).evaluate (input depth) = some output) {first second : Level stride depth} {slot : Fin 1}
    (edge : output.child slot first second = true) : IsStep first ∧
      (IsStep second ∨ IsLeaf second) ∧ rank second = rank first + 1 := by
  obtain ⟨within, own | descend⟩ := (child_exact evaluated first second slot).mp edge
  · obtain ⟨next, copyAt, sameNode⟩ := own
    have sameRank : second.2.val = first.2.val := congrArg Fin.val sameNode
    exact ⟨⟨within, by omega⟩, Or.inl ⟨by omega, by omega⟩, by simp [rank, sameRank, copyAt, Nat.add_assoc]⟩
  · obtain ⟨endCopy, zeroCopy, childAt⟩ := descend
    have nodeBound := second.2.isLt
    have positive : 0 < stride := by omega
    refine ⟨⟨within, by omega⟩, ?_, ?_⟩
    · by_cases earlier : second.2.val < depth
      · exact Or.inl ⟨earlier, by omega⟩
      · exact Or.inr ⟨by omega, zeroCopy⟩
    · simp only [rank, childAt, Nat.mul_succ, zeroCopy, Nat.add_zero]
      omega

private theorem next_vertex {stride depth : Nat} {output : Relations 2 (stride + 1) 1 (depth + 1)}
    (evaluated : (expansion stride).evaluate (input depth) = some output) {first : Level stride depth} (isStep : IsStep first) :
    ∃ next, output.child 0 first next = true := by
  obtain ⟨within, copyBound⟩ := isStep
  by_cases sameLevel : first.1.val + 1 < stride
  · exact ⟨(⟨first.1.val + 1, by omega⟩, first.2),
      (child_exact evaluated _ _ 0).mpr ⟨within, Or.inl ⟨sameLevel, rfl, rfl⟩⟩⟩
  · exact ⟨(0, ⟨first.2.val + 1, by omega⟩),
      (child_exact evaluated _ _ 0).mpr ⟨within, Or.inr ⟨by omega, rfl, rfl⟩⟩⟩

theorem child_rank_iff {stride depth : Nat} {output : Relations 2 (stride + 1) 1 (depth + 1)}
    (evaluated : (expansion stride).evaluate (input depth) = some output) (first second : Level stride depth) (slot : Fin 1) :
    output.child slot first second = true ↔ output.Active first ∧ output.Active second ∧ rank second = rank first + 1 := by
  constructor
  · intro edge
    obtain ⟨isStep, nextActive, nextRank⟩ := child_ranks evaluated edge
    exact ⟨(active_exact evaluated first).mpr (Or.inl isStep), (active_exact evaluated second).mpr nextActive, nextRank⟩
  · rintro ⟨left, right, nextRank⟩
    have activeRight := (active_exact evaluated second).mp right
    have rightBound := rank_bound activeRight
    have step : IsStep first := by
      rcases (active_exact evaluated first).mp left with step | leaf
      · exact step
      · have atEnd := leaf_rank leaf
        omega
    obtain ⟨next, edge⟩ := next_vertex evaluated step
    obtain ⟨_, active, nextAt⟩ := child_ranks evaluated edge
    obtain rfl : next = second := rank_unique active activeRight (nextAt.trans nextRank.symm)
    have only : slot = 0 := Subsingleton.elim _ _
    exact only ▸ edge

abbrev outputArity (label : Fin 2) : Nat := label.val

theorem expansion_ranked {stride depth : Nat} {output : Relations 2 (stride + 1) 1 (depth + 1)}
    (evaluated : (expansion stride).evaluate (input depth) = some output) :
    ∃ root, output.Ranked outputArity root := by
  obtain ⟨root, rootActive, rootRank⟩ := rank_coverage stride depth 0 (Nat.zero_le _)
  refine ⟨root, ⟨?_, ?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro vertex a b atA atB
      obtain ⟨first, firstShape⟩ | ⟨first, firstShape⟩ := (label_exact evaluated vertex a).mp atA <;>
        obtain ⟨second, secondShape⟩ | ⟨second, secondShape⟩ := (label_exact evaluated vertex b).mp atB
      · exact first.trans second.symm
      · exact False.elim (Nat.ne_of_lt secondShape.1 firstShape.1)
      · exact False.elim (Nat.ne_of_lt firstShape.1 secondShape.1)
      · exact first.trans second.symm
    · intro vertex label atLabel
      rcases (label_exact evaluated vertex label).mp atLabel with ⟨rfl, _⟩ | ⟨rfl, isStep⟩
      · exact ⟨by decide, fun slot needed => False.elim (Nat.not_lt_zero slot.val needed)⟩
      · refine ⟨by decide, ?_⟩
        intro slot _
        obtain rfl : slot = 0 := Subsingleton.elim _ _
        exact next_vertex evaluated isStep
    · intro slot parent child edge
      obtain ⟨isStep, childActive, _⟩ := child_ranks evaluated edge
      refine ⟨(active_exact evaluated parent).mpr (Or.inl isStep), (active_exact evaluated child).mpr childActive, ?_⟩
      intro label atLabel
      rcases (label_exact evaluated parent label).mp atLabel with ⟨_, leaf⟩ | ⟨rfl, _⟩
      · exact False.elim (Nat.ne_of_lt isStep.1 leaf.1)
      · exact slot.isLt
    · intro slot parent first second left right
      obtain ⟨_, firstActive, firstAt⟩ := child_ranks evaluated left
      obtain ⟨_, secondActive, secondAt⟩ := child_ranks evaluated right
      exact rank_unique firstActive secondActive (firstAt.trans secondAt.symm)
    · intro slot other first second child left right
      obtain ⟨firstActive, _, firstAt⟩ := child_ranks evaluated left
      obtain ⟨secondActive, _, secondAt⟩ := child_ranks evaluated right
      exact ⟨rank_unique (Or.inl firstActive) (Or.inl secondActive) (by omega), Subsingleton.elim _ _⟩
  · refine ⟨(active_exact evaluated root).mpr rootActive, ?_⟩
    intro parent slot
    by_contra! present
    have present : output.child slot parent root = true := Bool.eq_true_of_not_eq_false present
    have rankAt := (child_ranks evaluated present).2.2
    omega
  · have reachable (ordinal : Nat) : ∀ vertex, output.Active vertex → rank vertex = ordinal → output.Reach root vertex := by
      induction ordinal with
      | zero =>
        intro vertex present vertexRank
        have same := rank_unique rootActive ((active_exact evaluated vertex).mp present) (rootRank.trans vertexRank.symm)
        exact same ▸ Relations.Reach.start
      | succ previous ih =>
        intro vertex present vertexRank
        have within := rank_bound ((active_exact evaluated vertex).mp present)
        obtain ⟨parent, parentActive, parentRank⟩ := rank_coverage stride depth previous (by omega)
        have parentPresent := (active_exact evaluated parent).mpr parentActive
        have edge := (child_rank_iff evaluated parent vertex 0).mpr ⟨parentPresent, present, by omega⟩
        exact .extend (ih parent parentPresent parentRank) ⟨0, edge⟩
    exact fun vertex present => reachable (rank vertex) vertex present rfl

theorem compile_source (shape : Shape) (program : Program) (name : Name) (depth : Nat)
    {compiled : Interpretation Bool 2 (shape.stride + 1) 1} (accepted : compile shape program name = some compiled) :
    ∃ output root, compiled.evaluateChecked outputArity (input depth) = .ranked output root ∧
      output.Ranked outputArity root ∧
      ∀ term, (Recurrence.encode shape.input depth, term) ∈ program.pairs (.call name) ↔
        term = Recurrence.encode shape.output (shape.stride * depth) := by
  unfold compile at accepted
  split at accepted
  · rename_i admitted
    have checked : shape.check program name = true := admitted
    have exactBody : program.body name = shape.body name := (of_decide_eq_true checked).2.2
    have same : compiled = expansion shape.stride := Option.some.inj accepted.symm
    subst compiled
    cases evaluated : (expansion shape.stride).evaluate (input depth) with
    | none =>
      have semantics := (expansion shape.stride).evaluate_spec (input depth)
      rw [evaluated] at semantics
      exact (semantics trivial).elim
    | some output =>
      obtain ⟨root, result⟩ := (output.check_some_iff outputArity).mpr (expansion_ranked evaluated)
      refine ⟨output, root, by simp [Interpretation.evaluateChecked, evaluated, result],
        output.check_sound outputArity result, fun term => ?_⟩
      change (Recurrence.encode shape.input depth, term) ∈ program.semAt program.sorts.interp (.call name) ↔ _
      rw [shape.source_pairs program _ name exactBody]
      constructor
      · rintro ⟨other, incoming, outgoing⟩
        obtain rfl : depth = other := Recurrence.encode_injective shape.input incoming
        exact outgoing
      · intro outgoing
        exact ⟨depth, rfl, outgoing⟩
  · simp at accepted

#guard match (expansion 3).evaluateChecked outputArity (input 2) with
  | .ranked _ root => root == (0, 0)
  | _ => false

#guard match (expansion 0).evaluateChecked outputArity (input 3) with
  | .ranked _ root => root == (0, 3)
  | _ => false

open MacroTree

private theorem viewed_size {stride depth : Nat} {output : Relations 2 (stride + 1) 1 (depth + 1)}
    (evaluated : (expansion stride).evaluate (input depth) = some output)
    (tree : Tree outputArity) (assign : Fin tree.addresses.length → Level stride depth)
    (view : FiniteView output.structure tree.flatten assign) : tree.addresses.length = stride * depth + 1 := by
  let ordinal : Fin tree.addresses.length → Fin (stride * depth + 1) := fun index =>
    ⟨rank (assign index), Nat.lt_succ_of_le (rank_bound ((active_exact evaluated _).mp (view.active index)))⟩
  have injective : Function.Injective ordinal := fun _ _ same => view.unique
    (rank_unique ((active_exact evaluated _).mp (view.active _)) ((active_exact evaluated _).mp (view.active _))
      (congrArg Fin.val same))
  have surjective : Function.Surjective ordinal := by
    intro i
    obtain ⟨vertex, live, equal⟩ := rank_coverage stride depth i.val (Nat.le_of_lt_succ i.isLt)
    obtain ⟨index, found⟩ := view.covers vertex ((active_exact evaluated _).mpr live)
    refine ⟨index, Fin.ext ?_⟩
    change rank (assign index) = i.val
    rw [found, equal]
  simpa only [Fintype.card_fin] using Fintype.card_congr (Equiv.ofBijective ordinal ⟨injective, surjective⟩)

def outputChain : Nat → Tree outputArity
  | 0 => .node 0 Fin.elim0
  | n + 1 => .node 1 (fun _ => outputChain n)

private theorem outputChain_complete (tree : Tree outputArity) : ∃ n, outputChain n = tree := by
  induction tree with
  | node label children ih =>
    by_cases zero : label = 0
    · subst label
      exact ⟨0, congrArg (Tree.node 0) (funext fun i => i.elim0)⟩
    · have one : label = 1 := by
        have bound := label.isLt
        have nonzero : label.val ≠ 0 := fun val => zero (Fin.ext val)
        exact Fin.ext (by omega)
      subst label
      obtain ⟨n, branch⟩ := ih (0 : Fin 1)
      refine ⟨n + 1, congrArg (Tree.node 1) (funext fun i => ?_)⟩
      have bound : i.val < 1 := i.isLt
      obtain rfl : i = (0 : Fin 1) := Fin.ext (by change i.val = 0; omega)
      exact branch

private theorem outputChain_size (n : Nat) : (outputChain n).addresses.length = n + 1 := by
  rw [Tree.addresses, Tree.markedPaths_length]
  induction n with
  | zero =>
    change markCount (fun _ => true) (.node (arity := outputArity) 0 Fin.elim0) = 1
    rw [markCount, Tree.fold_node]
    rfl
  | succ n ih =>
    change markCount (fun _ => true) (.node (arity := outputArity) 1 (fun _ => outputChain n)) = n + 1 + 1
    rw [markCount, Tree.fold_node]
    change 1 + (List.ofFn (fun _ : Fin 1 => markCount (fun _ => true) (outputChain n))).sum = _
    rw [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil, Nat.add_zero, ih]
    omega

theorem reconstruct_exact {stride depth : Nat} {output : Relations 2 (stride + 1) 1 (depth + 1)}
    (evaluated : (expansion stride).evaluate (input depth) = some output) :
    output.reconstruct outputArity = some (outputChain (stride * depth)) := by
  obtain ⟨root, checked⟩ := (output.check_some_iff outputArity).mpr (expansion_ranked evaluated)
  obtain ⟨tree, built, view⟩ := output.reconstruct_checked checked
  obtain ⟨n, rfl⟩ := outputChain_complete tree
  have size := viewed_size evaluated _ _ view
  rw [outputChain_size] at size
  rwa [Nat.succ.inj size] at built

def outputSymbol (shape : Shape) (label : Fin 2) : Sym :=
  if label = 0 then shape.output.zero else shape.output.successor

theorem outputChain_encode (shape : Shape) (n : Nat) :
    (outputChain n).encode (outputSymbol shape) = Recurrence.encode shape.output n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [outputChain, Tree.encode, Tree.fold_node]
    change Term.mk shape.output.successor (List.ofFn (fun _ : Fin 1 => (outputChain n).encode (outputSymbol shape))) = _
    rw [List.ofFn_succ, List.ofFn_zero, ih]
    rfl

def evaluateAtDepth {stride : Nat} (spec : Interpretation Bool 2 (stride + 1) 1) (depth : Nat) : Option (Tree outputArity) :=
  (spec.evaluate (input depth)).bind (fun output => output.reconstruct outputArity)

theorem compile_tree_source (shape : Shape) (program : Program) (name : Name) (depth : Nat)
    {compiled : Interpretation Bool 2 (shape.stride + 1) 1} (accepted : compile shape program name = some compiled) :
    ∃ tree, evaluateAtDepth (stride := shape.stride) compiled depth = some tree ∧
      ∀ term, (Recurrence.encode shape.input depth, term) ∈ program.pairs (.call name) ↔
        term = tree.encode (outputSymbol shape) := by
  obtain ⟨output, root, returned, _, source⟩ := compile_source shape program name depth accepted
  have facts := compiled.evaluateChecked_spec outputArity (input depth)
  rw [returned] at facts
  have evaluated := facts.2.1
  unfold compile at accepted
  split at accepted
  · obtain rfl := Option.some.inj accepted.symm
    refine ⟨outputChain (shape.stride * depth), ?_, fun term => ?_⟩
    · rw [evaluateAtDepth, evaluated, Option.bind_some, reconstruct_exact evaluated]
    · rw [source, outputChain_encode]
  · contradiction

#guard ((evaluateAtDepth (expansion 3) 2).map (fun tree => tree.addresses.length)) == some 7
#guard ((evaluateAtDepth (expansion 0) 5).map (fun tree => tree.addresses.length)) == some 1

end RwLog.Optimized.MsoTree.UnaryExpansion
