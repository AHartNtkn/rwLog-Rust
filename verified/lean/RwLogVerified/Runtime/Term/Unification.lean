import RwLogVerified.Runtime.Term.Step

/-! Finite most-generality and exact refusal for the extracted Rust entry points. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result rwlog_term RwLog

def Room (state : KernelState) (work : Usize) : Prop :=
  state.pending.val.length + 2 * work.val ≤ Usize.max ∧
  state.occurs.val.length + 2 * work.val ≤ Usize.max

def CanRun (nodes : Slice Node) (symbol : Nat → Sym) (state : KernelState) (work : Usize) : Prop :=
  (∃ θ, KernelWell nodes symbol state θ) ∧ Room state work

def SemanticEdge (nodes : Slice Node) (symbol : Nat → Sym) (before after : KernelState) : Prop :=
  after.bindings.val.length = before.bindings.val.length ∧
    ∀ {W : Type} (σ : Nat → RwLog.Term W), Meaning nodes symbol before σ ↔ Meaning nodes symbol after σ

theorem trace_meaning {nodes : Slice Node} {symbol : Nat → Sym} {start after : KernelState} {cost : Nat}
    (steps : Trace (SemanticEdge nodes symbol) start cost after) : SemanticEdge nodes symbol start after := by
  induction steps with
  | root => exact ⟨rfl, fun _ => Iff.rfl⟩
  | extend _ edge earlier =>
    exact ⟨edge.1.trans earlier.1, fun σ => (earlier.2 σ).trans (edge.2 σ)⟩

def DecisionAt (nodes : Slice Node) (symbol : Nat → Sym) (start after : KernelState) : Status → Prop
  | .Solved => ∃ θ, Model nodes symbol after.bindings.val.length after.bindings.val θ ∧ Meaning nodes symbol start θ ∧
      ∀ {W : Type} (σ : Nat → RwLog.Term W), Meaning nodes symbol start σ → ∀ x, (θ x).bind σ = σ x
  | .NoSolution => ∀ {W : Type} (σ : Nat → RwLog.Term W), ¬ Meaning nodes symbol start σ
  | .Malformed => False
  | .Paused => True

private theorem status_decision {nodes : Slice Node} {symbol : Nat → Sym} {start after : KernelState}
    {status : Status} {remaining : Usize}
    (well : ∃ θ, KernelWell nodes symbol after θ) (meaning : SemanticEdge nodes symbol start after)
    (reported : StatusAt status after.phase remaining) : DecisionAt nodes symbol start after status := by
  cases finished : after.phase with
  | Done actual =>
    have same : status = actual := by simpa only [StatusAt, finished] using reported
    subst status
    obtain ⟨θ, state⟩ := well
    have phase := state.phase
    rw [finished] at phase
    cases actual with
    | Solved =>
      have empty : after.pending.val = [] := phase
      have satisfies : Meaning nodes symbol after θ := by
        simp only [Meaning, empty, finished, ActiveSat, eqs_sat_nil, and_self, and_true]
        exact state.model.solves
      refine ⟨θ, state.model, (meaning.2 θ).mpr satisfies, ?_⟩
      intro W σ solution x
      exact state.model.factors σ ((meaning.2 σ).mp solution).1 x
    | NoSolution =>
      intro W σ solution
      have afterSol := (meaning.2 σ).mp solution
      simp [Meaning, finished, ActiveSat] at afterSol
    | Malformed => exact phase.elim
    | Paused => trivial
  | Pending | Left | Right | Occurs =>
    have paused : status = .Paused := (by simpa only [finished, StatusAt] using reported :
      status = .Paused ∧ remaining.val = 0).1
    rw [paused]
    trivial

def RunAt (nodes : Slice Node) (symbol : Nat → Sym) (start : KernelState) (work : Usize)
    (status : Status) (after : KernelState) (remaining : Usize) : Prop :=
  CanRun nodes symbol after remaining ∧ StatusAt status after.phase remaining ∧
  SemanticEdge nodes symbol start after ∧ DecisionAt nodes symbol start after status ∧
  ∃ used, Trace (SemanticEdge nodes symbol) start used after ∧ used + remaining.val = work.val

theorem resume_correct (nodes : Slice Node) (symbol : Nat → Sym) (injective : Function.Injective symbol)
    (start : KernelState) (work : Usize) (valid : CanRun nodes symbol start work) :
    start.resume nodes work ⦃ status after remaining => RunAt nodes symbol start work status after remaining ⦄ := by
  have advance (current : KernelState) (available remaining : Usize) (consumed : remaining.val + 1 = available.val)
      (known : CanRun nodes symbol current available) :
      current.step nodes ⦃ next => CanRun nodes symbol next remaining ∧ SemanticEdge nodes symbol current next ⦄ := by
    obtain ⟨⟨θ, represented⟩, pendingRoom, occursRoom⟩ := known
    step with step_spec nodes symbol injective current θ represented (by omega) (by omega) as ⟨next, effect⟩
    have pendingGrowth := effect.pendingGrowth
    have occursGrowth := effect.occursGrowth
    exact ⟨⟨effect.well, by omega, by omega⟩, effect.width, effect.exactSolutions⟩
  step with resume_budget_spec (CanRun nodes symbol) (SemanticEdge nodes symbol) nodes start work valid advance
    as ⟨status, after, remaining, used, ready, trace, cost, reported⟩
  have meaning := trace_meaning trace
  exact ⟨ready, reported, meaning, status_decision ready.1 meaning reported, used, trace, cost⟩

def initialState (bindings : alloc.vec.Vec (Option View)) (equations : alloc.vec.Vec Equation) : KernelState :=
  ⟨bindings, equations, alloc.vec.Vec.new View, .Pending⟩

theorem initial_ready (nodes : Slice Node) (symbol : Nat → Sym)
    (bindings : alloc.vec.Vec (Option View)) (equations : alloc.vec.Vec Equation) (work : Usize) (θ : Nat → Pat)
    (modeled : Model nodes symbol bindings.val.length bindings.val θ)
    (well : ∀ pair ∈ equations.val, WellEquation nodes symbol bindings.val.length pair)
    (room : Room (initialState bindings equations) work) :
    CanRun nodes symbol (initialState bindings equations) work :=
  ⟨⟨θ, modeled, well, rfl⟩, room⟩

theorem empty_initial_meaning {W : Type} (nodes : Slice Node) (symbol : Nat → Sym)
    (bindings : alloc.vec.Vec (Option View)) (equations : alloc.vec.Vec Equation) (σ : Nat → RwLog.Term W)
    (empty : ∀ i, slot bindings.val i = none) :
    Meaning nodes symbol (initialState bindings equations) σ ↔ EqsSat nodes symbol bindings.val.length σ equations.val := by
  have sat : Satisfies nodes symbol bindings.val.length bindings.val σ := by
    intro i rhs found
    simp [empty i] at found
  simp [Meaning, initialState, ActiveSat, sat]

theorem unify_correct (nodes : Slice Node) (symbol : Nat → Sym) (injective : Function.Injective symbol)
    (bindings : alloc.vec.Vec (Option View)) (equations : alloc.vec.Vec Equation) (work : Usize)
    (valid : CanRun nodes symbol (initialState bindings equations) work) :
    unify.unify nodes bindings equations work ⦃ stateStatus remaining =>
      RunAt nodes symbol (initialState bindings equations) work stateStatus.2 stateStatus.1 remaining ⦄ := by
  rw [unify.unify]
  have initial : unify.Unification.new bindings equations ⦃ made => made = initialState bindings equations ⦄ :=
    (WP.spec_ok _).mpr rfl
  step with initial as ⟨start, same⟩
  subst start
  step with resume_correct nodes symbol injective (initialState bindings equations) work valid
    as ⟨status, after, remaining, exactRun⟩
  exact exactRun

end RwLogVerified.Runtime.Term
