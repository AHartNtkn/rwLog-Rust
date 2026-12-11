import RwLogVerified.Runtime.Term.Semantics

/-! Native head and occurs decisions preserve the exact constraint set. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result rwlog_term RwLog

variable {M : Type} (members : M → Set View)

structure StepAt (nodes : Slice Node) (symbol : Nat → Sym) (before after : KernelState M) : Prop where
  width : after.bindings.val.length = before.bindings.val.length
  well : ∃ θ, KernelWell members nodes symbol after θ
  exactSolutions : ∀ {W : Type} (σ : Nat → RwLog.Term W), Meaning nodes symbol before σ ↔ Meaning nodes symbol after σ
  pendingGrowth : after.pending.val.length ≤ before.pending.val.length + 2
  occursGrowth : after.occurs.val.length ≤ before.occurs.val.length + 2

theorem compared_transition {nodes : Slice Node} {symbol : Nat → Sym} {before after : KernelState M}
    {θ : Nat → Pat} {a b : Pat} {left right : View} {head : Head} {phase : Phase}
    (state : KernelWell members nodes symbol before θ) (active : before.phase = .Right left head right)
    (termL : TermAt nodes symbol before.bindings.val.length left a)
    (termR : TermAt nodes symbol before.bindings.val.length right b)
    (result : Compared nodes symbol before θ a b phase after) :
    StepAt members nodes symbol before { after with phase } := by
  have scratch := state.phase
  rw [active] at scratch
  have empty := scratch.1
  have memoEmpty := scratch.2.1
  cases result with
  | equal same =>
    refine ⟨rfl, ⟨θ, state.model, state.pending, empty, memoEmpty⟩, ?_, by simp, by simp⟩
    intro W σ
    simp [Meaning, active, ActiveSat, eq_sat_exact σ termL termR, same]
  | @assign target rhs t stack represented orientation inside unused proper single =>
    refine ⟨rfl, ⟨θ, state.model, state.pending, ?_⟩, ?_, by simp, by simp [single]⟩
    · exact ⟨t, represented, inside, unused, proper,
        single.symm ▸ memoEmpty.symm ▸ OccursInvariant.singleton represented⟩
    · intro W σ
      have exactEquation : EqSat nodes symbol before.bindings.val.length σ (left, right) ↔
          BoundSat nodes symbol before.bindings.val.length σ target rhs := by
        rw [eq_sat_exact σ termL termR, bound_sat_exact σ target represented]
        rcases orientation with ⟨shapeL, shapeR⟩ | ⟨shapeR, shapeL⟩
        · rw [shapeL, shapeR, RwLog.Term.bind_var]
        · rw [shapeL, shapeR, RwLog.Term.bind_var, eq_comm]
      simp only [Meaning, active, ActiveSat, exactEquation]
  | @decompose l r u v la lb ra rb pending shapeA shapeB leftA rightA leftB rightB placed =>
    refine ⟨rfl, ⟨θ, state.model, ?_, empty, memoEmpty⟩, ?_, by simp [placed], by simp⟩
    · intro pair member
      simp only [placed, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with prior | rfl | rfl
      · exact state.pending pair prior
      · exact ⟨⟨lb, rightA⟩, ⟨rb, rightB⟩⟩
      · exact ⟨⟨la, leftA⟩, ⟨ra, leftB⟩⟩
    · intro W σ
      have pieces : EqsSat nodes symbol before.bindings.val.length σ [(r, v), (l, u)] ↔
          EqSat nodes symbol before.bindings.val.length σ (left, right) := by
        rw [show [(r, v), (l, u)] = [(r, v)] ++ [(l, u)] from rfl, eqs_sat_append, eqs_sat_one, eqs_sat_one,
          eq_sat_exact σ rightA rightB, eq_sat_exact σ leftA leftB, eq_sat_exact σ termL termR,
          shapeA, shapeB, RwLog.Term.bind_app, RwLog.Term.bind_app, RwLog.Term.app.injEq]
        exact and_comm
      simp only [Meaning, active, ActiveSat, placed, eqs_sat_append, pieces, and_true]
  | conflict impossible =>
    refine ⟨rfl, ⟨θ, state.model, state.pending, trivial⟩, ?_, by simp, by simp⟩
    intro W σ
    simp only [Meaning, active, ActiveSat, eq_sat_exact σ termL termR]
    constructor
    · rintro ⟨_, _, equal⟩
      exact (impossible σ equal).elim
    · rintro ⟨_, _, absurd⟩
      exact absurd.elim

theorem scan_transition {nodes : Slice Node} {symbol : Nat → Sym} {before after : KernelState M}
    {θ : Nat → Pat} {t : Pat} {target : Usize} {rhs : View} {phase : Phase}
    (state : KernelWell members nodes symbol before θ) (active : before.phase = .Occurs target rhs)
    (represented : TermAt nodes symbol before.bindings.val.length rhs t)
    (inside : target.val < before.bindings.val.length) (unused : slot before.bindings.val target.val = none)
    (proper : t.bind θ ≠ .var target.val)
    (result : ScanAt members nodes symbol θ before target rhs t phase after) :
    StepAt members nodes symbol before { after with phase } := by
  obtain ⟨pendingSame, growth, effect⟩ := result
  have pendingGrowth : after.pending.val.length ≤ before.pending.val.length + 2 := by rw [pendingSame]; omega
  have occursGrowth : after.occurs.val.length ≤ before.occurs.val.length + 2 := by omega
  cases phase with
  | Pending =>
    obtain ⟨write, empty, memoEmpty, noOccurrence⟩ := effect
    have width : after.bindings.val.length = before.bindings.val.length := by rw [write, List.length_set]
    have newModel := state.model.insert inside unused represented noOccurrence
    refine ⟨width, ⟨(fun i => (θ i).bind (RwLog.Term.single target.val (t.bind θ))), ⟨?_, ?_, empty, memoEmpty⟩⟩,
      ?_, pendingGrowth, occursGrowth⟩
    · simpa only [write, List.length_set] using newModel
    · intro pair member
      rw [pendingSame] at member
      simpa only [width] using state.pending pair member
    · intro W σ
      have newSat := Model.satisfies_insert (σ := σ) inside unused represented
      simp only [Meaning, active, ActiveSat, pendingSame, write, List.length_set, newSat, and_true,
        bound_sat_exact σ target represented]
      tauto
  | Occurs index candidate =>
    obtain ⟨rfl, rfl, bindingsSame, rest⟩ := effect
    refine ⟨by rw [bindingsSame], ⟨θ, ⟨?_, ?_, ?_⟩⟩, ?_, pendingGrowth, occursGrowth⟩
    · simpa only [bindingsSame] using state.model
    · intro pair member
      rw [pendingSame] at member
      simpa only [bindingsSame] using state.pending pair member
    · exact ⟨t, by simpa only [bindingsSame] using represented, by simpa only [bindingsSame] using inside,
        by simpa only [bindingsSame] using unused, proper, by simpa only [bindingsSame] using rest⟩
    · intro W σ
      simp only [Meaning, active, ActiveSat, bindingsSame, pendingSame]
  | Done status =>
    cases status with
    | NoSolution =>
      obtain ⟨bindingsSame, occurs⟩ := effect
      refine ⟨by rw [bindingsSame], ⟨θ, ⟨?_, ?_, trivial⟩⟩, ?_, pendingGrowth, occursGrowth⟩
      · simpa only [bindingsSame] using state.model
      · intro pair member
        rw [pendingSame] at member
        simpa only [bindingsSame] using state.pending pair member
      · intro W σ
        simp only [Meaning, active, ActiveSat, bindingsSame, pendingSame, bound_sat_exact σ target represented]
        constructor
        · rintro ⟨old, _, equal⟩
          exact (rejecting_occurrence state.model proper occurs old equal).elim
        · rintro ⟨_, _, impossible⟩
          exact impossible.elim
    | Solved | Paused | Malformed => exact effect.elim
  | Left | Right => exact effect.elim

end RwLogVerified.Runtime.Term
