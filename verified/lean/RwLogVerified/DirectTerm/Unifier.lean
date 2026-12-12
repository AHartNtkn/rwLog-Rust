import RwLogVerified.DirectTerm.Step

/-! Correctness of the actual stock-extracted reference unifier. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result RwLog rwlog_certificate.rwlog_term
open direct (Unifier)

def Room (state : KernelState) : Prop :=
  state.pending.val.length + 2 ≤ Usize.max ∧ state.occurs.val.length + 2 ≤ Usize.max

def BootAt (equations : List Equation) (width : Usize) (state : Unifier) : Prop :=
  state.width = width ∧ state.state.bindings.val.length ≤ width.val ∧
  (∀ i, slot state.state.bindings.val i = none) ∧ state.state.pending.val = equations ∧
  state.state.occurs.val = [] ∧ memoMembers state.state.memo = ∅ ∧ state.state.phase = .Pending

theorem new_spec (width : Usize) (equations : alloc.vec.Vec Equation) :
    Unifier.new width equations ⦃ start => BootAt equations.val width start ⦄ := by
  simp [Unifier.new, direct.Kernel.empty, BootAt, slot, memoMembers]

theorem allocate_spec (nodes : Slice Node) (state : Unifier) (equations : List Equation) (width : Usize)
    (boot : BootAt equations width state) (pending : state.state.bindings.val.length < width.val) :
    Unifier.step state nodes ⦃ status after =>
      status = .Pending ∧ BootAt equations width after ∧
        after.state.bindings.val = state.state.bindings.val ++ [none] ⦄ := by
  obtain ⟨same, below, unused, original, occurs, memo, phase⟩ := boot
  unfold Unifier.step
  have chosen : state.state.bindings.len < state.width := by
    rw [same]
    exact pending
  simp only [chosen, ite_true]
  step with alloc.vec.Vec.push_spec state.state.bindings none (by scalar_tac) as ⟨bindings, appended⟩
  refine ⟨⟨same, ?_, ?_, original, occurs, memo, phase⟩, appended⟩
  · change bindings.val.length ≤ width.val
    rw [appended, List.length_append]
    simp only [List.length_singleton]
    omega
  · intro index
    change slot bindings.val index = none
    rw [appended, slot, List.getElem?_append]
    split
    · exact unused index
    · cases index - state.state.bindings.val.length <;> rfl

def InitialEquations (nodes : Slice Node) (names : Nat → Sym) (width : Usize) (equations : List Equation) : Prop :=
  ∀ eq ∈ equations, WellEquation nodes names width.val eq

def SolutionsAt (nodes : Slice Node) (names : Nat → Sym) (width : Usize)
    (equations : List Equation) (state : Unifier) : Prop :=
  state.width = width ∧ state.state.bindings.val.length = width.val ∧
  (∃ θ, KernelWell nodes names state.state θ) ∧
  ∀ {W : Type} (σ : Nat → Term W), EqsSat nodes names width.val σ equations ↔ Meaning nodes names state.state σ

theorem allocated_at (nodes : Slice Node) (names : Nat → Sym) (width : Usize) (equations : List Equation)
    (checked : InitialEquations nodes names width equations) (state : Unifier)
    (boot : BootAt equations width state) (complete : state.state.bindings.val.length = width.val) :
    SolutionsAt nodes names width equations state := by
  obtain ⟨same, _, unused, original, occurs, memo, phase⟩ := boot
  refine ⟨same, complete, ?_, ?_⟩
  · refine ⟨.var, Model.empty nodes names _ _ unused, ?_, ?_⟩
    · rw [complete, original]
      exact checked
    · simp [phase, PhaseWell, occurs, memo]
  · intro W σ
    simp only [Meaning, original, phase, complete, ActiveSat, and_true]
    constructor
    · intro h
      exact ⟨fun x rhs present => by simp [unused x] at present, h⟩
    · exact And.right

def StatusOf : Phase → Status
  | .Done status => status
  | _ => .Pending

theorem step_preserves (nodes : Slice Node) (names : Nat → Sym) (distinct : Function.Injective names)
    (width : Usize) (equations : List Equation) (before : Unifier)
    (state : SolutionsAt nodes names width equations before) (room : Room before.state) :
    Unifier.step before nodes ⦃ status after =>
      status = StatusOf after.state.phase ∧ SolutionsAt nodes names width equations after ⦄ := by
  obtain ⟨widthAt, loaded, ⟨θ, well⟩, related⟩ := state
  unfold Unifier.step
  have loadedEq : before.state.bindings.len = before.width :=
    UScalar.eq_of_val_eq (loaded.trans (congrArg UScalar.val widthAt).symm)
  simp only [loadedEq, lt_irrefl, ite_false]
  step with step_spec nodes names distinct before.state θ well room.1 room.2 as ⟨after, checked⟩
  have next : SolutionsAt nodes names width equations { before with state := after } :=
    ⟨widthAt, checked.width.trans loaded, checked.well, fun σ => (related σ).trans (checked.exactSolutions σ)⟩
  cases observed : after.phase <;> simp [observed, StatusOf, next]

/-- A returned solved bank denotes a most-general substitution for the
actual original scoped equations. Rejection excludes every finite solution. -/
def DecisionAt (nodes : Slice Node) (names : Nat → Sym) (width : Usize)
    (equations : List Equation) (state : Unifier) : Status → Prop
  | .Solved => ∃ θ, Model nodes names width.val state.state.bindings.val θ ∧ EqsSat nodes names width.val θ equations ∧
      ∀ {W : Type} (σ : Nat → Term W), EqsSat nodes names width.val σ equations → ∀ x, (θ x).bind σ = σ x
  | .NoSolution => ∀ {W : Type} (σ : Nat → Term W), ¬ EqsSat nodes names width.val σ equations
  | .Malformed => False
  | .Pending => True

theorem decision_of_state (nodes : Slice Node) (names : Nat → Sym) (width : Usize)
    (equations : List Equation) (state : Unifier)
    (represented : SolutionsAt nodes names width equations state) :
    DecisionAt nodes names width equations state (StatusOf state.state.phase) := by
  obtain ⟨_, loaded, ⟨θ, well⟩, related⟩ := represented
  cases ended : state.state.phase with
  | Done actual =>
    have shape := well.phase
    rw [ended] at shape
    cases actual with
    | Solved =>
      have empty : state.state.pending.val = [] := shape
      have solution : Meaning nodes names state.state θ := by
        simp only [Meaning, empty, ended, ActiveSat, eqs_sat_nil, and_true]
        exact well.model.solves
      refine ⟨θ, loaded ▸ well.model, (related θ).mpr solution, ?_⟩
      intro W σ start x
      exact well.model.factors σ ((related σ).mp start).1 x
    | NoSolution =>
      intro W σ solution
      have impossible := (related σ).mp solution
      simp [Meaning, ended, ActiveSat] at impossible
    | Malformed => exact shape.elim
    | Pending => trivial
  | Pending | Left | Right | Occurs => trivial

theorem step_decision (nodes : Slice Node) (names : Nat → Sym) (distinct : Function.Injective names)
    (width : Usize) (equations : List Equation) (before : Unifier)
    (state : SolutionsAt nodes names width equations before) (room : Room before.state) :
    Unifier.step before nodes ⦃ status after =>
      SolutionsAt nodes names width equations after ∧ DecisionAt nodes names width equations after status ⦄ := by
  apply WP.spec_mono (step_preserves nodes names distinct width equations before state room)
  rintro ⟨status, after⟩ ⟨reported, exact⟩
  exact ⟨exact, reported.symm ▸ decision_of_state nodes names width equations after exact⟩

theorem bindings_exact (state : Unifier) :
    Unifier.into_bindings state = .ok state.state.bindings := rfl

end RwLogVerified.Runtime.Term
