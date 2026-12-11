import RwLog.Optimized.MacroTreeEmpty
import Mathlib.Data.Fintype.Powerset

/-! Exact existential projection of a finite decoration on ranked input trees. -/

namespace RwLog.Optimized.MacroTree

variable {Label Mark State : Type} {arity : Label → Nat}

abbrev decoratedArity (arity : Label → Nat) (Mark : Type) : Label × Mark → Nat := fun p => arity p.1

inductive DecorationAt : Tree arity → Tree (decoratedArity arity Mark) → Prop where
  | node (label : Label) (mark : Mark) {plain : Fin (arity label) → Tree arity}
      {decorated : Fin (arity label) → Tree (decoratedArity arity Mark)}
      (children : ∀ i, DecorationAt (plain i) (decorated i)) :
      DecorationAt (.node label plain) (.node (label, mark) decorated)

def Tree.unmark (tree : Tree (decoratedArity arity Mark)) : Tree arity :=
  tree.fold (fun label children => .node label.1 children)

theorem DecorationAt.unmark {plain : Tree arity} {marked : Tree (decoratedArity arity Mark)}
    (matchAt : DecorationAt plain marked) : marked.unmark = plain := by
  induction matchAt with
  | node label mark children ih =>
    simp only [Tree.unmark, Tree.fold_node] at ih ⊢
    exact congrArg (Tree.node label) (funext ih)

theorem Tree.decoration_unmark (marked : Tree (decoratedArity arity Mark)) : DecorationAt marked.unmark marked := by
  induction marked with
  | node label children ih =>
    obtain ⟨label, mark⟩ := label
    simp only [Tree.unmark, Tree.fold_node]
    exact .node label mark ih

theorem decoration_iff_unmark (plain : Tree arity) (marked : Tree (decoratedArity arity Mark)) :
    DecorationAt plain marked ↔ marked.unmark = plain :=
  ⟨DecorationAt.unmark, fun same => same ▸ marked.decoration_unmark⟩

namespace BottomUp

variable [Fintype Mark] [DecidableEq State]

def project (machine : BottomUp (decoratedArity arity Mark) State) : BottomUp arity (Finset State) where
  transition label children := Finset.univ.biUnion fun mark : Mark =>
    (Fintype.piFinset children).image (machine.transition (label, mark))
  accepting states := decide (∃ state ∈ states, machine.accepting state = true)

theorem mem_project_transition (machine : BottomUp (decoratedArity arity Mark) State)
    (label : Label) (children : Fin (arity label) → Finset State) (state : State) :
    state ∈ machine.project.transition label children ↔ ∃ mark : Mark,
      ∃ childStates : Fin (arity label) → State, (∀ i, childStates i ∈ children i) ∧
        machine.transition (label, mark) childStates = state := by
  simp [project, Fintype.mem_piFinset]

theorem project_run (machine : BottomUp (decoratedArity arity Mark) State) (plain : Tree arity) (state : State) :
    state ∈ machine.project.run plain ↔ ∃ marked, DecorationAt plain marked ∧ machine.run marked = state := by
  induction plain generalizing state with
  | node label children ih =>
    change state ∈ Tree.fold machine.project.transition (.node label children) ↔ _
    rw [Tree.fold_node, mem_project_transition]
    constructor
    · rintro ⟨mark, states, members, result⟩
      have each (i : Fin (arity label)) := (ih i (states i)).mp (members i)
      choose decorated decorationAt stateEq using each
      refine ⟨.node (label, mark) decorated, .node label mark decorationAt, ?_⟩
      simp only [run, Tree.fold_node]
      have childrenRun : (fun i => machine.run (decorated i)) = states := funext stateEq
      rw [← result, ← childrenRun]
      rfl
    · rintro ⟨marked, decoration, result⟩
      cases decoration with
      | @node _ mark _ decorated decorationAt =>
        refine ⟨mark, fun i => machine.run (decorated i), ?_, ?_⟩
        · intro i
          exact (ih i _).mpr ⟨_, decorationAt i, rfl⟩
        · simpa only [run, Tree.fold_node] using result

theorem project_accepts (machine : BottomUp (decoratedArity arity Mark) State) (plain : Tree arity) :
    machine.project.accepts plain = true ↔ ∃ marked, marked.unmark = plain ∧ machine.accepts marked = true := by
  change decide (∃ state ∈ machine.project.run plain, machine.accepting state = true) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨state, present, accepted⟩
    obtain ⟨marked, same, result⟩ := (machine.project_run plain state).mp present
    exact ⟨marked, same.unmark, by simpa only [accepts, result] using accepted⟩
  · rintro ⟨marked, same, accepted⟩
    exact ⟨machine.run marked, (machine.project_run plain _).mpr ⟨marked, (decoration_iff_unmark _ _).mpr same, rfl⟩,
      accepted⟩

end BottomUp

end RwLog.Optimized.MacroTree
