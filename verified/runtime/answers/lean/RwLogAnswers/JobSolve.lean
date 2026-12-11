import RwLogAnswers.JobJoin
import RwLogVerified.Runtime.Term.Unification

/-! Exact equations and held state of the native answer job's incremental solver. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

def EquationListAt (nodes : Slice Node) (symbol : Nat → Sym) (width : Nat) :
    List Equation → Eqns Nat → Prop :=
  List.Forall₂ fun native source => TermAt nodes symbol width native.1 source.1 ∧
    TermAt nodes symbol width native.2 source.2

theorem EquationListAt.well {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {native : List Equation} {source : Eqns Nat}
    (represented : EquationListAt nodes symbol width native source) :
    ∀ entry ∈ native, WellEquation nodes symbol width entry := by
  induction represented with
  | nil => simp
  | @cons a b ns ss heads _ ih =>
    intro eq present
    rcases List.mem_cons.mp present with rfl | rest
    · exact ⟨⟨b.1, heads.1⟩, ⟨b.2, heads.2⟩⟩
    · exact ih eq rest

theorem EquationListAt.exact {W : Type} {nodes : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {native : List Equation} {source : Eqns Nat}
    (represented : EquationListAt nodes symbol width native source) (σ : Nat → RwLog.Term W) :
    EqsSat nodes symbol width σ native ↔ source.Unifies σ := by
  induction represented with
  | nil => simp [Eqns.Unifies]
  | @cons a b ns ss heads _ ih =>
    rcases a with ⟨_, _⟩
    rcases b with ⟨_, _⟩
    simp only [EqsSat, List.mem_cons, forall_eq_or_imp]
    simp only [EqsSat] at ih
    rw [Eqns.unifies_cons, eq_sat_exact σ heads.1 heads.2, ih]

/-- Pending native work still denotes the exact original draft, including
all equations split from applications or removed by delayed bindings. -/
structure SolverAt (nodes : Slice Node) (symbol : Nat → Sym) (source : Eqns Nat)
    (state : KernelState) : Prop where
  well : ∃ θ, KernelWell nodes symbol state θ
  meaning : ∀ {W : Type} (σ : Nat → RwLog.Term W),
    source.Unifies σ ↔ Meaning nodes symbol state σ

theorem solver_start {nodes : Slice Node} {symbol : Nat → Sym} {source : Eqns Nat}
    (bindings : alloc.vec.Vec (Option View)) (equations : alloc.vec.Vec Equation)
    (empty : ∀ i, slot bindings.val i = none)
    (decoded : EquationListAt nodes symbol bindings.val.length equations.val source) :
    unify.Unification.new bindings equations ⦃ state => SolverAt nodes symbol source state ⦄ := by
  apply (WP.spec_ok _).mpr
  change SolverAt nodes symbol source (initialState bindings equations)
  exact ⟨⟨Term.var, Model.empty nodes symbol _ _ empty, decoded.well, rfl⟩,
    fun σ => (decoded.exact σ).symm.trans
      (empty_initial_meaning nodes symbol bindings equations σ empty).symm⟩

def SolvedAt (nodes : Slice Node) (symbol : Nat → Sym) (source : Eqns Nat)
    (after : KernelState) : Prop :=
  ∃ θ, Model nodes symbol after.bindings.val.length after.bindings.val θ ∧ source.Unifies θ ∧
    ∀ {W : Type} (σ : Nat → RwLog.Term W), source.Unifies σ → ∀ v, (θ v).bind σ = σ v

def SolverDecision (nodes : Slice Node) (symbol : Nat → Sym) (source : Eqns Nat)
    (after : KernelState) : Status → Prop
  | .Solved => SolvedAt nodes symbol source after
  | .NoSolution => ∀ {W : Type} (σ : Nat → RwLog.Term W), ¬ source.Unifies σ
  | .Paused => True
  | .Malformed => False

structure OneCreditAt (nodes : Slice Node) (symbol : Nat → Sym) (source : Eqns Nat)
    (before : KernelState) (status : Status) (after : KernelState) (remaining : Usize) : Prop where
  held : SolverAt nodes symbol source after
  statusAt : StatusAt status after.phase remaining
  decision : SolverDecision nodes symbol source after status
  charged : ∃ used, Trace (SemanticEdge nodes symbol) before used after ∧ used + remaining.val = 1

/-- This is the actual one-credit service used by the native answer job. -/
theorem solver_credit {nodes : Slice Node} {symbol : Nat → Sym} {source : Eqns Nat}
    (injective : Function.Injective symbol) (before : KernelState)
    (held : SolverAt nodes symbol source before) (room : Room before (1#usize)) :
    before.resume nodes (1#usize) ⦃ status after remaining =>
      OneCreditAt nodes symbol source before status after remaining ⦄ := by
  step with resume_correct nodes symbol injective before (1#usize) ⟨held.well, room⟩ as
    ⟨status, after, remaining, exactRun⟩
  obtain ⟨well, reported, moved, answered, used⟩ := exactRun
  refine ⟨⟨well.1, fun σ => (held.meaning σ).trans (moved.2 σ)⟩, reported, ?_, used⟩
  cases status with
  | Solved =>
    obtain ⟨θ, modeled, sound, factors⟩ := answered
    exact ⟨θ, modeled, (held.meaning θ).mpr sound,
      fun σ solution => factors σ ((held.meaning σ).mp solution)⟩
  | NoSolution =>
    intro W σ solution
    exact answered σ ((held.meaning σ).mp solution)
  | Paused => trivial
  | Malformed => exact answered

/-- A pending job records only genuine paused one-credit transitions. The
room premise describes machine-word capacity for that transition. -/
inductive SolverPauses (nodes : Slice Node) : KernelState → KernelState → Prop where
  | refl (state : KernelState) : SolverPauses nodes state state
  | advance {start current after : KernelState} {remaining : Usize} :
      SolverPauses nodes start current → Room current (1#usize) →
      current.resume nodes (1#usize) = .ok (.Paused, after, remaining) →
      SolverPauses nodes start after

theorem SolverPauses.held {nodes : Slice Node} {symbol : Nat → Sym} {source : Eqns Nat}
    (injective : Function.Injective symbol) {start after : KernelState}
    (steps : SolverPauses nodes start after) (initial : SolverAt nodes symbol source start) :
    SolverAt nodes symbol source after := by
  induction steps with
  | refl => exact initial
  | @advance current last remaining _ room observed ih =>
    have exactStep := solver_credit injective current ih room
    rw [observed] at exactStep
    have posted := (WP.spec_ok _).mp exactStep
    exact posted.held

theorem SolverPauses.decide {nodes : Slice Node} {symbol : Nat → Sym} {source : Eqns Nat}
    (injective : Function.Injective symbol) {start current after : KernelState}
    (steps : SolverPauses nodes start current) (initial : SolverAt nodes symbol source start)
    (room : Room current (1#usize)) {status : Status} {remaining : Usize}
    (observed : current.resume nodes (1#usize) = .ok (status, after, remaining)) :
    OneCreditAt nodes symbol source current status after remaining := by
  have exactStep := solver_credit injective current (steps.held injective initial) room
  rw [observed] at exactStep
  have posted := (WP.spec_ok _).mp exactStep
  exact posted

/-- Refutation by the native one-credit job is exact even after any paused
prefix of that job. -/
theorem solver_refutes_draft {nodes : Slice Node} {symbol : Nat → Sym} {draft : Draft}
    (injective : Function.Injective symbol) {start current after : KernelState}
    (steps : SolverPauses nodes start current) (initial : SolverAt nodes symbol draft.equations start)
    (room : Room current (1#usize)) {remaining : Usize}
    (observed : current.resume nodes (1#usize) = .ok (.NoSolution, after, remaining))
    (sorts : Sorts) (external : Assignment) :
    ¬ draft.Valid sorts external :=
  no_solution_exact sorts draft external (steps.decide injective initial room observed).decision

end RwLogAnswers
