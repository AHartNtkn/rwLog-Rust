import RwLog.Optimized.MacroTree.Discover

/-!
# Exact equivalence of ranked top-down relabelings

Rules replace a constructor with another of the same rank and assign
one state to each corresponding child in order. A finite bottom-up
summary records, for each pair of states, whether their output trees
agree. Regular domain equality and agreement on the common domain are
separate emptiness checks.
-/

namespace RwLog.Optimized.MacroTree

structure TopDownRelabel {Input Output : Type}
    (inputArity : Input → Nat) (outputArity : Output → Nat) (State : Type) where
  start : State
  label : State → Input → Output
  rank : ∀ state symbol, outputArity (label state symbol) = inputArity symbol
  next : State → (symbol : Input) → Fin (inputArity symbol) → State

namespace TopDownRelabel

variable {Input Output Left Right DomainLeft DomainRight : Type}
variable {inputArity : Input → Nat} {outputArity : Output → Nat}

private def rankedNode (symbol : Output) {n : Nat} (rank : outputArity symbol = n)
    (children : Fin n → Tree outputArity) : Tree outputArity :=
  .node symbol (fun i => children (i.cast rank))

private theorem rankedNode_exact {n : Nat} {left right : Output}
    {leftRank : outputArity left = n} {rightRank : outputArity right = n}
    {leftChildren rightChildren : Fin n → Tree outputArity} :
    rankedNode left leftRank leftChildren = rankedNode right rightRank rightChildren ↔
      left = right ∧ ∀ slot, leftChildren slot = rightChildren slot := by
  constructor
  · intro same
    have label : left = right := congrArg (fun | Tree.node label _ => label) same
    subst right
    refine ⟨rfl, fun slot => ?_⟩
    unfold rankedNode at same
    have children : (fun i : Fin (outputArity left) => leftChildren (i.cast leftRank)) =
        (fun i : Fin (outputArity left) => rightChildren (i.cast rightRank)) := eq_of_heq (Tree.node.inj same).2
    have atSlot := congrFun children (slot.cast leftRank.symm)
    simpa using atSlot
  · rintro ⟨rfl, children⟩
    exact congrArg (rankedNode left leftRank) (funext children)

variable (left : TopDownRelabel inputArity outputArity Left)
variable (right : TopDownRelabel inputArity outputArity Right)

def run (tree : Tree inputArity) (state : Left) : Tree outputArity :=
  tree.fold (Result := Left → Tree outputArity) (fun symbol children q =>
    rankedNode (left.label q symbol) (left.rank q symbol)
      (fun slot => children slot (left.next q symbol slot))) state

@[simp] theorem run_node (symbol : Input) (children : Fin (inputArity symbol) → Tree inputArity)
    (state : Left) :
    left.run (.node symbol children) state =
      .node (left.label state symbol) (fun slot =>
        left.run (children (slot.cast (left.rank state symbol)))
          (left.next state symbol (slot.cast (left.rank state symbol)))) := by
  simp only [run, Tree.fold_node, rankedNode]

private theorem output_node_exact (symbol : Input) (children : Fin (inputArity symbol) → Tree inputArity)
    (a : Left) (b : Right) :
    left.run (.node symbol children) a = right.run (.node symbol children) b ↔
      left.label a symbol = right.label b symbol ∧
      ∀ slot, left.run (children slot) (left.next a symbol slot) =
        right.run (children slot) (right.next b symbol slot) := by
  simp only [run, Tree.fold_node]
  exact rankedNode_exact

/-- A mismatch has equal labels along its selected path until the first
node at which the two relabelings choose different output labels. -/
def Mismatch (tree : Tree inputArity) (a : Left) (b : Right) : Prop :=
  tree.fold (Result := Left → Right → Prop) (fun symbol children q r =>
    left.label q symbol ≠ right.label r symbol ∨
      (left.label q symbol = right.label r symbol ∧
        ∃ slot, children slot (left.next q symbol slot) (right.next r symbol slot))) a b

theorem mismatch_exact (tree : Tree inputArity) (a : Left) (b : Right) :
    Mismatch left right tree a b ↔ left.run tree a ≠ right.run tree b := by
  classical
  induction tree generalizing a b with
  | node symbol children ih =>
    unfold Mismatch
    rw [Tree.fold_node]
    change
      (left.label a symbol ≠ right.label b symbol ∨
        (left.label a symbol = right.label b symbol ∧
          ∃ slot, Mismatch left right (children slot) (left.next a symbol slot) (right.next b symbol slot))) ↔
      ¬ (left.run (.node symbol children) a = right.run (.node symbol children) b)
    rw [output_node_exact]
    simp only [ih]
    by_cases labels : left.label a symbol = right.label b symbol
    · simp only [labels, ne_eq, not_true_eq_false, true_and, false_or]
      exact not_forall.symm
    · simp [labels]

abbrev Agreement (Left Right : Type) := Left × Right → Bool

variable [DecidableEq Output]

/-- Each subtree records one equality bit per synchronized state pair. -/
def compare : BottomUp inputArity (Agreement Left Right) where
  transition symbol children pair :=
    decide (left.label pair.1 symbol = right.label pair.2 symbol ∧
      ∀ slot, children slot (left.next pair.1 symbol slot, right.next pair.2 symbol slot) = true)
  accepting agreement := !(agreement (left.start, right.start))

theorem compare_exact (tree : Tree inputArity) (a : Left) (b : Right) :
    (left.compare right).run tree (a, b) = true ↔ left.run tree a = right.run tree b := by
  induction tree generalizing a b with
  | node symbol children ih =>
    rw [output_node_exact]
    simp only [BottomUp.run, Tree.fold_node, compare, decide_eq_true_eq]
    exact and_congr Iff.rfl (forall_congr' fun slot => ih slot _ _)

theorem compare_accepts (tree : Tree inputArity) :
    (left.compare right).accepts tree = true ↔ Mismatch left right tree left.start right.start := by
  change (!(left.compare right).run tree (left.start, right.start)) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true, compare_exact, mismatch_exact]

variable (leftDomain : BottomUp inputArity DomainLeft) (rightDomain : BottomUp inputArity DomainRight)

def domainDifference : BottomUp inputArity (DomainLeft × DomainRight) :=
  { leftDomain.intersection rightDomain with
    accepting := fun state => decide (leftDomain.accepting state.1 ≠ rightDomain.accepting state.2) }

theorem domainDifference_accepts (tree : Tree inputArity) :
    (domainDifference leftDomain rightDomain).accepts tree = true ↔
      leftDomain.accepts tree ≠ rightDomain.accepts tree := by
  unfold BottomUp.accepts
  change decide (leftDomain.accepting ((leftDomain.intersection rightDomain).run tree).1 ≠
    rightDomain.accepting ((leftDomain.intersection rightDomain).run tree).2) = true ↔ _
  rw [BottomUp.intersection_run, decide_eq_true_eq]

def overlapDifference : BottomUp inputArity ((DomainLeft × DomainRight) × Agreement Left Right) :=
  (leftDomain.intersection rightDomain).intersection (left.compare right)

theorem overlapDifference_accepts (tree : Tree inputArity) :
    (left.overlapDifference right leftDomain rightDomain).accepts tree = true ↔
      (leftDomain.accepts tree = true ∧ rightDomain.accepts tree = true) ∧
      Mismatch left right tree left.start right.start := by
  unfold overlapDifference BottomUp.accepts
  rw [BottomUp.intersection_run, BottomUp.intersection_run]
  simp only [BottomUp.intersection, Bool.and_eq_true]
  exact and_congr Iff.rfl (compare_accepts left right tree)

variable [Fintype Input] [DecidableEq DomainLeft] [DecidableEq DomainRight]
variable [Finite DomainLeft] [Finite DomainRight]

def sameDomain : Bool := (domainDifference leftDomain rightDomain).isEmptyDiscovered

theorem sameDomain_exact :
    sameDomain leftDomain rightDomain = true ↔ ∀ tree, leftDomain.accepts tree = rightDomain.accepts tree := by
  rw [sameDomain, BottomUp.isEmptyDiscovered_exact]
  apply forall_congr'
  intro tree
  rw [← Bool.not_eq_true, domainDifference_accepts]
  exact not_not

variable [Fintype Left] [Fintype Right]

def agreesOnOverlap : Bool := (left.overlapDifference right leftDomain rightDomain).isEmptyDiscovered

theorem agreesOnOverlap_exact :
    left.agreesOnOverlap right leftDomain rightDomain = true ↔
      ∀ tree, leftDomain.accepts tree = true → rightDomain.accepts tree = true →
        left.run tree left.start = right.run tree right.start := by
  rw [agreesOnOverlap, BottomUp.isEmptyDiscovered_exact]
  apply forall_congr'
  intro tree
  rw [← Bool.not_eq_true, overlapDifference_accepts, mismatch_exact]
  exact ⟨fun clean a b => Classical.byContradiction (fun diff => clean ⟨⟨a, b⟩, diff⟩),
    fun equal mismatch => mismatch.2 (equal mismatch.1.1 mismatch.1.2)⟩

/-- Decide equality of domains and equality of the output trees on them. -/
def equivalent : Bool :=
  sameDomain leftDomain rightDomain && left.agreesOnOverlap right leftDomain rightDomain

theorem equivalent_exact :
    left.equivalent right leftDomain rightDomain = true ↔
      (∀ tree, leftDomain.accepts tree = rightDomain.accepts tree) ∧
      ∀ tree, leftDomain.accepts tree = true →
        left.run tree left.start = right.run tree right.start := by
  rw [equivalent, Bool.and_eq_true, sameDomain_exact, agreesOnOverlap_exact]
  constructor
  · rintro ⟨same, agree⟩
    exact ⟨same, fun tree domain => agree tree domain ((same tree).symm ▸ domain)⟩
  · rintro ⟨same, agree⟩
    exact ⟨same, fun tree domain _ => agree tree domain⟩

def evaluateOn (tree : Tree inputArity) : Option (Tree outputArity) :=
  if leftDomain.accepts tree then some (left.run tree left.start) else none

theorem equivalent_evaluateOn_exact :
    left.equivalent right leftDomain rightDomain = true ↔
      ∀ tree, left.evaluateOn leftDomain tree = right.evaluateOn rightDomain tree := by
  rw [equivalent_exact]
  constructor
  · rintro ⟨domain, output⟩ tree
    unfold evaluateOn
    cases accepted : leftDomain.accepts tree
    · have rejected : rightDomain.accepts tree = false := (domain tree).symm.trans accepted
      simp [rejected]
    · have present : rightDomain.accepts tree = true := (domain tree).symm.trans accepted
      simp [present, output tree accepted]
  · intro agrees
    constructor
    · intro tree
      have eq := agrees tree
      unfold evaluateOn at eq
      cases h₁ : leftDomain.accepts tree <;> cases h₂ : rightDomain.accepts tree <;> simp_all
    · intro tree h₁
      have eq := agrees tree
      unfold evaluateOn at eq
      cases h₂ : rightDomain.accepts tree <;> simp_all

omit [DecidableEq DomainLeft] [DecidableEq DomainRight] [Finite DomainLeft] [Finite DomainRight] in
/-- The largest comparison state space has a bit per synchronized pair
and one state from each declared domain. The discovery engine stores
only states realized by some subtree. -/
theorem comparison_state_count [Fintype DomainLeft] [Fintype DomainRight]
    [DecidableEq Left] [DecidableEq Right] :
    Fintype.card ((DomainLeft × DomainRight) × Agreement Left Right) =
      Fintype.card DomainLeft * Fintype.card DomainRight *
        2 ^ (Fintype.card Left * Fintype.card Right) := by
  simp only [Agreement, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool]

/-- A total relabeling admits every ranked input. -/
def totalDomain (arity : Input → Nat) : BottomUp arity Unit where
  transition _ _ := ()
  accepting _ := true

def equivalentTotal : Bool :=
  left.equivalent right (totalDomain inputArity) (totalDomain inputArity)

theorem equivalentTotal_exact :
    left.equivalentTotal right = true ↔
      ∀ tree, left.run tree left.start = right.run tree right.start := by
  rw [equivalentTotal, equivalent_exact]
  simp [BottomUp.accepts, totalDomain]

private def exampleRank (symbol : Fin 3) : Nat := if symbol = 2 then 2 else 0

private def namedLeaves : TopDownRelabel exampleRank exampleRank Unit where
  start := ()
  label _ symbol := symbol
  rank _ _ := rfl
  next _ _ _ := ()

private def markRightmost : TopDownRelabel exampleRank exampleRank Bool where
  start := true
  label marked symbol := if marked && decide (symbol = 0) then 1 else symbol
  rank := by
    intro marked symbol
    cases marked with
    | false => rfl
    | true =>
      by_cases red : symbol = 0
      · subst symbol
        decide
      · simp [red]
  next marked _ slot := marked && decide (slot.val = 1)

private def rightmostBlue : BottomUp exampleRank Bool where
  transition symbol children :=
    if fork : symbol = 2 then children ⟨1, by rw [fork]; decide⟩ else decide (symbol = 1)
  accepting := id

private def leafRed : Tree exampleRank := .node 0 Fin.elim0
private def leafBlue : Tree exampleRank := .node 1 Fin.elim0
private def forkTree (left right : Tree exampleRank) : Tree exampleRank :=
  .node 2 (fun i => if i.val = 0 then left else right)

private def branchingBlue : Tree exampleRank := forkTree (forkTree leafBlue leafRed) (forkTree leafRed leafBlue)
private def branchingRed : Tree exampleRank := forkTree (forkTree leafBlue leafBlue) (forkTree leafBlue leafRed)

#guard rightmostBlue.accepts branchingBlue
#guard !rightmostBlue.accepts branchingRed
#guard !(namedLeaves.compare markRightmost).accepts branchingBlue
#guard (namedLeaves.compare markRightmost).accepts branchingRed
#guard namedLeaves.equivalent markRightmost rightmostBlue rightmostBlue
#guard !(namedLeaves.equivalentTotal markRightmost)
#guard !(namedLeaves.equivalent namedLeaves rightmostBlue (totalDomain exampleRank))
#guard namedLeaves.equivalentTotal namedLeaves

end TopDownRelabel

end RwLog.Optimized.MacroTree
