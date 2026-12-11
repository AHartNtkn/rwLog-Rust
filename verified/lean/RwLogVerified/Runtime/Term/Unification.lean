import RwLogVerified.Runtime.Term.Step

/-! Finite most-generality and exact refusal for the extracted Rust entry points. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result rwlog_term RwLog

variable {M : Type} (members : M → Set View)

def Room (state : KernelState M) (work : Usize) : Prop :=
  state.pending.val.length + 2 * work.val ≤ Usize.max ∧
  state.occurs.val.length + 2 * work.val ≤ Usize.max

def CanRun (nodes : Slice Node) (symbol : Nat → Sym) (state : KernelState M) (work : Usize) : Prop :=
  (∃ θ, KernelWell members nodes symbol state θ) ∧ Room state work

def SemanticEdge (nodes : Slice Node) (symbol : Nat → Sym) (before after : KernelState M) : Prop :=
  after.bindings.val.length = before.bindings.val.length ∧
    ∀ {W : Type} (σ : Nat → RwLog.Term W), Meaning nodes symbol before σ ↔ Meaning nodes symbol after σ

theorem trace_meaning {nodes : Slice Node} {symbol : Nat → Sym} {start after : KernelState M} {cost : Nat}
    (steps : Trace (SemanticEdge nodes symbol) start cost after) : SemanticEdge nodes symbol start after := by
  induction steps with
  | root => exact ⟨rfl, fun _ => Iff.rfl⟩
  | extend _ edge earlier =>
    exact ⟨edge.1.trans earlier.1, fun σ => (earlier.2 σ).trans (edge.2 σ)⟩

def DecisionAt (nodes : Slice Node) (symbol : Nat → Sym) (start after : KernelState M) : Status → Prop
  | .Solved => ∃ θ, Model nodes symbol after.bindings.val.length after.bindings.val θ ∧ Meaning nodes symbol start θ ∧
      ∀ {W : Type} (σ : Nat → RwLog.Term W), Meaning nodes symbol start σ → ∀ x, (θ x).bind σ = σ x
  | .NoSolution => ∀ {W : Type} (σ : Nat → RwLog.Term W), ¬ Meaning nodes symbol start σ
  | .Malformed => False
  | .Paused => True

private theorem status_decision {nodes : Slice Node} {symbol : Nat → Sym} {start after : KernelState M}
    {status : Status} {remaining : Usize}
    (well : ∃ θ, KernelWell members nodes symbol after θ) (meaning : SemanticEdge nodes symbol start after)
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

def RunAt (nodes : Slice Node) (symbol : Nat → Sym) (start : KernelState M) (work : Usize)
    (status : Status) (after : KernelState M) (remaining : Usize) : Prop :=
  CanRun members nodes symbol after remaining ∧ StatusAt status after.phase remaining ∧
  SemanticEdge nodes symbol start after ∧ DecisionAt nodes symbol start after status ∧
  ∃ used, Trace (SemanticEdge nodes symbol) start used after ∧ used + remaining.val = work.val

theorem resume_correct (impl : unify.OccursMemo M) (laws : MemoLaws impl members) (nodes : Slice Node) (symbol : Nat → Sym) (injective : Function.Injective symbol)
    (start : KernelState M) (work : Usize) (valid : CanRun members nodes symbol start work) :
    unify.Unification.resume impl start nodes work ⦃ status after remaining => RunAt members nodes symbol start work status after remaining ⦄ := by
  have advance (current : KernelState M) (available remaining : Usize) (consumed : remaining.val + 1 = available.val)
      (known : CanRun members nodes symbol current available) :
      unify.Unification.step impl current nodes ⦃ next => CanRun members nodes symbol next remaining ∧ SemanticEdge nodes symbol current next ⦄ := by
    obtain ⟨⟨θ, represented⟩, pendingRoom, occursRoom⟩ := known
    step with step_spec members impl laws nodes symbol injective current θ represented (by omega) (by omega) as ⟨next, effect⟩
    have pendingGrowth := effect.pendingGrowth
    have occursGrowth := effect.occursGrowth
    exact ⟨⟨effect.well, by omega, by omega⟩, effect.width, effect.exactSolutions⟩
  step with resume_budget_spec impl (CanRun members nodes symbol) (SemanticEdge nodes symbol) nodes start work valid advance
    as ⟨status, after, remaining, used, ready, trace, cost, reported⟩
  have meaning := trace_meaning trace
  exact ⟨ready, reported, meaning, status_decision members ready.1 meaning reported, used, trace, cost⟩

def initialState (bindings : alloc.vec.Vec (Option View)) (equations : alloc.vec.Vec Equation) (memo : M) : KernelState M :=
  ⟨bindings, equations, alloc.vec.Vec.new ScanFrame, .Pending, memo⟩

theorem initial_ready (nodes : Slice Node) (symbol : Nat → Sym)
    (bindings : alloc.vec.Vec (Option View)) (equations : alloc.vec.Vec Equation) (work : Usize) (θ : Nat → Pat)
    (modeled : Model nodes symbol bindings.val.length bindings.val θ)
    (well : ∀ pair ∈ equations.val, WellEquation nodes symbol bindings.val.length pair)
    (memo : M) (emptyMemo : members memo = ∅)
    (room : Room (initialState bindings equations memo) work) :
    CanRun members nodes symbol (initialState bindings equations memo) work :=
  ⟨⟨θ, modeled, well, rfl, emptyMemo⟩, room⟩

theorem empty_initial_meaning {W : Type} (nodes : Slice Node) (symbol : Nat → Sym)
    (bindings : alloc.vec.Vec (Option View)) (equations : alloc.vec.Vec Equation) (σ : Nat → RwLog.Term W)
    (memo : M) (empty : ∀ i, slot bindings.val i = none) :
    Meaning nodes symbol (initialState bindings equations memo) σ ↔ EqsSat nodes symbol bindings.val.length σ equations.val := by
  have sat : Satisfies nodes symbol bindings.val.length bindings.val σ := by
    intro i rhs found
    simp [empty i] at found
  simp [Meaning, initialState, ActiveSat, sat]

theorem unify_correct (impl : unify.OccursMemo M) (laws : MemoLaws impl members)
    (nodes : Slice Node) (symbol : Nat → Sym) (injective : Function.Injective symbol)
    (bindings : alloc.vec.Vec (Option View)) (equations : alloc.vec.Vec Equation) (work : Usize)
    (valid : ∀ memo, members memo = ∅ → CanRun members nodes symbol (initialState bindings equations memo) work) :
    unify.unify_with_memo impl nodes bindings equations work ⦃ stateStatus remaining =>
      ∃ fresh, members fresh = ∅ ∧
        RunAt members nodes symbol (initialState bindings equations fresh) work stateStatus.2 stateStatus.1 remaining ⦄ := by
  rw [unify.unify_with_memo, unify.Unification.with_memo]
  have initialized := laws.empty
  step with initialized as ⟨fresh, empty⟩
  change (do
    let (status, after, remaining) ← unify.Unification.resume impl (initialState bindings equations fresh) nodes work
    ok ((after, status), remaining)) ⦃ stateStatus remaining =>
        ∃ memo, members memo = ∅ ∧
          RunAt members nodes symbol (initialState bindings equations memo) work stateStatus.2 stateStatus.1 remaining ⦄
  step with resume_correct members impl laws nodes symbol injective (initialState bindings equations fresh) work
      (valid fresh empty) as ⟨status, after, remaining, exactRun⟩
  exact ⟨fresh, empty, exactRun⟩

end RwLogVerified.Runtime.Term
