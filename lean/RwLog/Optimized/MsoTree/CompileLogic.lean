import RwLog.Optimized.MsoTree.Formula
import RwLog.Optimized.MacroTree.Projection
import RwLog.Optimized.MacroTree.Marked
import RwLog.Optimized.MacroTree.NodeTests
import RwLog.Optimized.MacroTree.Relabel

/-! Bottom-up compilation of MSO formulas on ranked trees with variable markings. -/

namespace RwLog.Optimized.MsoTree

open MacroTree

structure FiniteMachine {Label : Type} (arity : Label → Nat) where
  State : Type
  finite : Unit → Fintype State
  equality : DecidableEq State
  machine : BottomUp arity State

namespace FiniteMachine

variable {Label Other State Mark : Type} {arity : Label → Nat} {otherArity : Other → Nat}

def of [Fintype State] [DecidableEq State] (machine : BottomUp arity State) : FiniteMachine arity :=
  ⟨State, fun _ => inferInstance, inferInstance, machine⟩

def relabel (machine : FiniteMachine otherArity) (label : Label → Other) (same : ∀ x, otherArity (label x) = arity x) :
    FiniteMachine arity :=
  ⟨machine.State, machine.finite, machine.equality, machine.machine.relabel label same⟩

def complement (machine : FiniteMachine arity) : FiniteMachine arity :=
  ⟨machine.State, machine.finite, machine.equality, { machine.machine with accepting := fun state => ! machine.machine.accepting state }⟩

def meet (left right : FiniteMachine arity) : FiniteMachine arity :=
  letI := left.equality
  letI := right.equality
  let finite : Unit → Fintype (left.State × right.State) := fun _ => by
    letI := left.finite ()
    letI := right.finite ()
    infer_instance
  ⟨left.State × right.State, finite, inferInstance, left.machine.intersection right.machine⟩

def project [Fintype Mark] (machine : FiniteMachine (decoratedArity arity Mark)) : FiniteMachine arity :=
  letI := machine.equality
  let finite : Unit → Fintype (Finset machine.State) := fun _ => by
    letI := machine.finite ()
    infer_instance
  ⟨Finset machine.State, finite, inferInstance, machine.machine.project⟩

def accepts (machine : FiniteMachine arity) (tree : Tree arity) : Bool := machine.machine.accepts tree

@[simp] theorem accepts_of [Fintype State] [DecidableEq State] (machine : BottomUp arity State) (tree : Tree arity) :
    (of machine).accepts tree = machine.accepts tree := rfl

@[simp] theorem accepts_relabel (machine : FiniteMachine otherArity) (label : Label → Other)
    (same : ∀ x, otherArity (label x) = arity x) (tree : Tree arity) :
    (machine.relabel label same).accepts tree = machine.accepts (tree.relabel label same) :=
  machine.machine.relabel_accepts label same tree

@[simp] theorem accepts_complement (machine : FiniteMachine arity) (tree : Tree arity) :
    machine.complement.accepts tree = !machine.accepts tree := rfl

@[simp] theorem accepts_meet (left right : FiniteMachine arity) (tree : Tree arity) :
    (left.meet right).accepts tree = (left.accepts tree && right.accepts tree) := by
  change ((left.machine.intersection right.machine).accepts tree) = _
  unfold BottomUp.accepts
  rw [BottomUp.intersection_run]
  rfl

theorem accepts_project [Fintype Mark] (machine : FiniteMachine (decoratedArity arity Mark)) (tree : Tree arity) :
    machine.project.accepts tree = true ↔ ∃ marked, marked.unmark = tree ∧ machine.accepts marked = true := by
  let _ : DecidableEq machine.State := machine.equality
  exact machine.machine.project_accepts tree

end FiniteMachine

structure Marks (nodes sets : Nat) where
  node : Fin nodes → Bool
  set : Fin sets → Bool

abbrev markedArity {Symbol : Type} (arity : Symbol → Nat) (nodes sets : Nat) := decoratedArity arity (Marks nodes sets)

def extendNode {Symbol : Type} {nodes sets : Nat} : (Symbol × Marks nodes sets) × Bool → Symbol × Marks (nodes + 1) sets
  | ((symbol, marks), atNode) => (symbol, ⟨Fin.cons atNode marks.node, marks.set⟩)

def extendSet {Symbol : Type} {nodes sets : Nat} : (Symbol × Marks nodes sets) × Bool → Symbol × Marks nodes (sets + 1)
  | ((symbol, marks), inSet) => (symbol, ⟨marks.node, Fin.cons inSet marks.set⟩)

theorem extendNode_arity {Symbol : Type} {arity : Symbol → Nat} {nodes sets : Nat} (entry : (Symbol × Marks nodes sets) × Bool) :
    markedArity arity (nodes + 1) sets (extendNode entry) = decoratedArity (markedArity arity nodes sets) Bool entry := by
  rcases entry with ⟨⟨_, _⟩, _⟩
  rfl

theorem extendSet_arity {Symbol : Type} {arity : Symbol → Nat} {nodes sets : Nat} (entry : (Symbol × Marks nodes sets) × Bool) :
    markedArity arity nodes (sets + 1) (extendSet entry) = decoratedArity (markedArity arity nodes sets) Bool entry := by
  rcases entry with ⟨⟨_, _⟩, _⟩
  rfl

section

variable {Symbol : Type} (arity : Symbol → Nat)

def Formula.markedDenote : {nodes sets : Nat} → Formula Symbol nodes sets → Tree (markedArity arity nodes sets) → Prop
  | _, _, .truth, _ => True
  | _, _, .labeled label node, tree => tree.All (fun here => here.2.node node = true → here.1 = label)
  | _, _, .child position parent node, tree =>
    tree.MarkedEdge (fun here => here.2.node parent) (fun here => here.2.node node) position
  | _, _, .same left right, tree => tree.All (fun here => here.2.node left = here.2.node right)
  | _, _, .member node set, tree => tree.All (fun here => here.2.node node = true → here.2.set set = true)
  | _, _, .negate formula, tree => ¬ formula.markedDenote tree
  | _, _, .both left right, tree => left.markedDenote tree ∧ right.markedDenote tree
  | _, _, .chooseNode body, tree => ∃ extended : Tree (decoratedArity (markedArity arity _ _) Bool),
    extended.unmark = tree ∧ markCount Prod.snd extended = 1 ∧
      body.markedDenote (extended.relabel extendNode extendNode_arity)
  | _, _, .chooseSet body, tree => ∃ extended : Tree (decoratedArity (markedArity arity _ _) Bool),
    extended.unmark = tree ∧ body.markedDenote (extended.relabel extendSet extendSet_arity)

def Formula.compileMarked [DecidableEq Symbol] : {nodes sets : Nat} → Formula Symbol nodes sets →
    FiniteMachine (markedArity arity nodes sets)
  | _, _, .truth => FiniteMachine.of (allNodes (fun _ => true))
  | _, _, .labeled label node => FiniteMachine.of (allNodes (fun here => !here.2.node node || decide (here.1 = label)))
  | _, _, .child position parent node => FiniteMachine.of (markedEdge (fun here => here.2.node parent)
      (fun here => here.2.node node) position)
  | _, _, .same left right => FiniteMachine.of (allNodes (fun here => here.2.node left == here.2.node right))
  | _, _, .member node set => FiniteMachine.of (allNodes (fun here => !here.2.node node || here.2.set set))
  | _, _, .negate formula => formula.compileMarked.complement
  | _, _, .both left right => left.compileMarked.meet right.compileMarked
  | _, _, .chooseNode body => (FiniteMachine.meet (FiniteMachine.of (singletonMark Prod.snd))
      (body.compileMarked.relabel extendNode extendNode_arity)).project
  | _, _, .chooseSet body => (body.compileMarked.relabel extendSet extendSet_arity).project

private theorem treeAll_congr {Label : Type} {arity : Label → Nat} (tree : Tree arity)
    {first second : Label → Prop} (same : ∀ label, first label ↔ second label) : tree.All first ↔ tree.All second := by
  induction tree with
  | node label children ih => simp only [Tree.all_node_iff, same, ih]

theorem Formula.compileMarked_exact [DecidableEq Symbol] {nodes sets : Nat} (formula : Formula Symbol nodes sets)
    (tree : Tree (markedArity arity nodes sets)) :
    (formula.compileMarked arity).accepts tree = true ↔ formula.markedDenote arity tree := by
  induction formula with
  | truth =>
    simp only [compileMarked, FiniteMachine.accepts_of, allNodes_accepts, markedDenote]
    constructor
    · intro
      exact trivial
    · intro
      induction tree with
      | node _ _ ih => exact .node trivial ih
  | labeled label node =>
    simp only [compileMarked, FiniteMachine.accepts_of, allNodes_accepts, markedDenote]
    apply treeAll_congr
    intro entry
    cases entry.2.node node <;> simp
  | child => simp only [compileMarked, FiniteMachine.accepts_of, markedEdge_accepts, markedDenote]
  | same => simp only [compileMarked, FiniteMachine.accepts_of, allNodes_accepts, markedDenote, beq_iff_eq]
  | member node set =>
    simp only [compileMarked, FiniteMachine.accepts_of, allNodes_accepts, markedDenote]
    apply treeAll_congr
    intro entry
    cases entry.2.node node <;> simp
  | negate _ ih => simp [compileMarked, markedDenote, ← ih]
  | both _ _ ihLeft ihRight => simp [compileMarked, markedDenote, ihLeft, ihRight]
  | chooseNode _ ih =>
    simp only [compileMarked, FiniteMachine.accepts_project, FiniteMachine.accepts_meet, Bool.and_eq_true,
      FiniteMachine.accepts_of, FiniteMachine.accepts_relabel, singletonMark_accepts, ih, markedDenote]
  | chooseSet _ ih =>
    simp only [compileMarked, FiniteMachine.accepts_project, FiniteMachine.accepts_relabel, ih, markedDenote]

def noMarks (symbol : Symbol) : Symbol × Marks 0 0 := (symbol, ⟨Fin.elim0, Fin.elim0⟩)

theorem noMarks_arity (symbol : Symbol) : markedArity arity 0 0 (noMarks symbol) = arity symbol := rfl

def Formula.compileClosed [DecidableEq Symbol] (formula : Formula Symbol 0 0) : FiniteMachine arity :=
  (formula.compileMarked arity).relabel noMarks (noMarks_arity arity)

theorem Formula.compileClosed_markedExact [DecidableEq Symbol] (formula : Formula Symbol 0 0) (tree : Tree arity) :
    (formula.compileClosed arity).accepts tree = true ↔ formula.markedDenote arity (tree.relabel noMarks (noMarks_arity arity)) := by
  rw [compileClosed, FiniteMachine.accepts_relabel]
  exact formula.compileMarked_exact arity _

end

private def testArity : Bool → Nat
  | true => 1
  | false => 0

private def testTree : Tree testArity := .node true (fun _ => .node false Fin.elim0)

private def testClause (position : Nat) : Formula Bool 0 0 :=
  .chooseSet (.chooseNode (.chooseNode (.both (.child position 1 0) (.both (.member 1 0) (.negate (.member 0 0))))))

#guard ((testClause 0).compileClosed testArity).accepts testTree
#guard !(((testClause 1).compileClosed testArity).accepts testTree)

end RwLog.Optimized.MsoTree
