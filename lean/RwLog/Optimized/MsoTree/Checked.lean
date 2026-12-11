import RwLog.Optimized.MsoTree.Graph

/-! Direct evaluation returns the actual interpreted graph with a checked root. -/

namespace RwLog.Optimized.MsoTree

inductive Evaluation (labels copies slots size : Nat) where
  | outsideDomain
  | invalidOutput
  | ranked (output : Relations labels copies slots size) (root : Vertex copies size)

def Interpretation.evaluateChecked {Symbol : Type} [DecidableEq Symbol] {labels copies slots size : Nat}
    (spec : Interpretation Symbol labels copies slots) (arity : Fin labels → Nat) (input : Input Symbol size) :
    Evaluation labels copies slots size :=
  match spec.evaluate input with
  | none => .outsideDomain
  | some output =>
    match output.check arity with
    | none => .invalidOutput
    | some root => .ranked output root

theorem Interpretation.evaluateChecked_spec {Symbol : Type} [DecidableEq Symbol] {labels copies slots size : Nat}
    (spec : Interpretation Symbol labels copies slots) (arity : Fin labels → Nat) (input : Input Symbol size) :
    match spec.evaluateChecked arity input with
    | .outsideDomain => ¬ spec.domain.Holds input Fin.elim0 Fin.elim0
    | .invalidOutput => spec.domain.Holds input Fin.elim0 Fin.elim0 ∧
      ∃ output, spec.evaluate input = some output ∧ ∀ root, ¬ output.Ranked arity root
    | .ranked output root => spec.domain.Holds input Fin.elim0 Fin.elim0 ∧
      spec.evaluate input = some output ∧ output.Ranked arity root := by
  unfold evaluateChecked
  have exactEvaluation := spec.evaluate_spec input
  cases evalAt : spec.evaluate input with
  | none => simpa only [evalAt] using exactEvaluation
  | some graph =>
    have allowed : spec.domain.Holds input Fin.elim0 Fin.elim0 := (evalAt ▸ exactEvaluation).1
    cases checked : graph.check arity with
    | none =>
      simp only [checked]
      refine ⟨allowed, graph, rfl, fun root ranked => ?_⟩
      obtain ⟨answer, found⟩ := (graph.check_some_iff arity).mpr ⟨root, ranked⟩
      rw [checked] at found
      contradiction
    | some root =>
      simp only [checked]
      exact ⟨allowed, trivial, graph.check_sound arity checked⟩

private def pathInput : Input Bool 2 where
  label node := node == 0
  child position parent child := position == 0 && parent == 0 && child == 1

private def pathInterpretation : Interpretation Bool 2 1 1 where
  domain := .chooseSet (.chooseNode (.both (.labeled true 0) (.member 0 0)))
  label _ code := .labeled (code == 1) 0
  child _ _ _ := .child 0 0 1

private def pathArity (label : Fin 2) : Nat := label.val

#guard match pathInterpretation.evaluateChecked pathArity pathInput with
  | .ranked _ root => root == (0, 0)
  | _ => false

#guard match pathInterpretation.evaluateChecked pathArity { pathInput with label := fun _ => false } with
  | .outsideDomain => true
  | _ => false

#guard match pathInterpretation.evaluateChecked pathArity { pathInput with child := fun _ _ _ => false } with
  | .invalidOutput => true
  | _ => false

end RwLog.Optimized.MsoTree
