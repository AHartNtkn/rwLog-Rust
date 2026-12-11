import RwLogVerified.Runtime.Term.Transitions

/-! Every extracted unification transition preserves the constraint system. -/

namespace RwLogVerified.Runtime.Term

open Aeneas Aeneas.Std Result rwlog_term RwLog

variable {M : Type} (members : M → Set View)

private theorem eq_link_left {W : Type} {nodes : Slice Node} {symbol : Nat → Sym}
    {bindings : Slice (Option View)} {σ : Nat → RwLog.Term W} {left right next : View}
    (sat : Satisfies nodes symbol bindings.val.length bindings.val σ) (edge : Link nodes bindings left next)
    (pair : WellEquation nodes symbol bindings.val.length (left, right))
    (validNext : ValidView nodes symbol bindings.val.length next) :
    EqSat nodes symbol bindings.val.length σ (left, right) ↔ EqSat nodes symbol bindings.val.length σ (next, right) := by
  obtain ⟨⟨a, hl⟩, ⟨b, hr⟩⟩ := pair
  obtain ⟨c, hc⟩ := validNext
  rw [eq_sat_exact σ hl hr, eq_sat_exact σ hc hr, link_value sat edge hl hc]

private theorem eq_link_right {W : Type} {nodes : Slice Node} {symbol : Nat → Sym}
    {bindings : Slice (Option View)} {σ : Nat → RwLog.Term W} {left right next : View}
    (sat : Satisfies nodes symbol bindings.val.length bindings.val σ) (edge : Link nodes bindings right next)
    (pair : WellEquation nodes symbol bindings.val.length (left, right))
    (validNext : ValidView nodes symbol bindings.val.length next) :
    EqSat nodes symbol bindings.val.length σ (left, right) ↔ EqSat nodes symbol bindings.val.length σ (left, next) := by
  obtain ⟨⟨a, hl⟩, ⟨b, hr⟩⟩ := pair
  obtain ⟨c, hc⟩ := validNext
  rw [eq_sat_exact σ hl hr, eq_sat_exact σ hl hc, link_value sat edge hr hc]

private theorem change_phase {nodes : Slice Node} {symbol : Nat → Sym} {before : KernelState M} {θ : Nat → Pat}
    {phase : Phase} (known : KernelWell members nodes symbol before θ)
    (new : PhaseWell members nodes symbol θ { before with phase } phase)
    (preserve : ∀ {W : Type} (σ : Nat → RwLog.Term W),
      Satisfies nodes symbol before.bindings.val.length before.bindings.val σ →
      (ActiveSat nodes symbol before.bindings.val.length σ before.phase ↔
        ActiveSat nodes symbol before.bindings.val.length σ phase)) :
    StepAt members nodes symbol before { before with phase } := by
  refine ⟨rfl, ⟨θ, known.model, known.pending, new⟩, ?_, by simp, by simp⟩
  intro W σ
  constructor
  · rintro ⟨sat, pending, active⟩
    exact ⟨sat, pending, (preserve σ sat).mp active⟩
  · rintro ⟨sat, pending, active⟩
    exact ⟨sat, pending, (preserve σ sat).mpr active⟩

theorem step_spec (impl : unify.OccursMemo M) (laws : MemoLaws impl members) (nodes : Slice Node) (symbol : Nat → Sym) (injective : Function.Injective symbol)
    (before : KernelState M) (θ : Nat → Pat) (state : KernelWell members nodes symbol before θ)
    (pendingRoom : before.pending.val.length + 2 ≤ Usize.max)
    (occursRoom : before.occurs.val.length + 2 ≤ Usize.max) :
    unify.Unification.step impl before nodes ⦃ after => StepAt members nodes symbol before after ⦄ := by
  rw [unify.Unification.step.eq_def]
  cases active : before.phase with
  | Pending =>
    step with take_last_spec _ before.pending as ⟨entry, pending, changed⟩
    have idle := state.phase
    rw [active] at idle
    cases entry with
    | none =>
      obtain ⟨oldEmpty, empty⟩ := changed
      apply (WP.spec_ok _).mpr
      refine ⟨rfl, ⟨θ, state.model, ?_, empty⟩, ?_, ?_, by simp⟩
      · intro pair member
        simp [empty] at member
      · intro W σ
        simp [Meaning, active, ActiveSat, oldEmpty, empty]
      · change pending.val.length ≤ before.pending.val.length + 2
        simp [empty]
    | some pair =>
      rcases pair with ⟨left, right⟩
      have decomposition : before.pending.val = pending.val ++ [(left, right)] := changed
      have pair := state.pending (left, right) (by simp [decomposition])
      apply (WP.spec_ok _).mpr
      refine ⟨rfl, ⟨θ, state.model, ?_, idle.1, idle.2, pair⟩, ?_, ?_, by simp⟩
      · intro eq earlier
        exact state.pending eq (by rw [decomposition]; exact List.mem_append_left _ earlier)
      · intro W σ
        simp only [Meaning, active, ActiveSat, decomposition, eqs_sat_append, eqs_sat_one, and_true]
      · change pending.val.length ≤ before.pending.val.length + 2
        simp only [decomposition, List.length_append, List.length_singleton]
        omega
  | Left left right =>
    have earlier := state.phase
    rw [active] at earlier
    obtain ⟨empty, memoEmpty, pair⟩ := earlier
    step with hop_spec nodes before.bindings.deref left as ⟨answer, observed⟩
    cases answer with
    | Err reason =>
      cases reason with
      | Limit => exact observed.elim
      | Malformed =>
        have invalid : ¬ ∃ head, HeadAt nodes before.bindings.val.length left head := by
          simpa only [HopAt, deref_list] using observed
        exact (invalid (valid_head pair.1)).elim
    | Ok hop =>
      cases hop with
      | Ready head =>
        refine (WP.spec_ok _).mpr (change_phase members state ⟨empty, memoEmpty, pair, observed⟩ ?_)
        intro W σ _
        rw [active]
        rfl
      | Link next =>
        have model : Model nodes symbol before.bindings.deref.val.length before.bindings.deref.val θ := by
          simpa only [deref_list] using state.model
        have validNext := link_valid model observed
        rw [deref_list] at validNext
        refine (WP.spec_ok _).mpr (change_phase members state ⟨empty, memoEmpty, validNext, pair.2⟩ ?_)
        intro W σ sat
        simp only [active, ActiveSat]
        simpa only [deref_list] using eq_link_left (bindings := before.bindings.deref)
          (by simpa only [deref_list] using sat) observed
          (by simpa only [deref_list] using pair) (by simpa only [deref_list] using validNext)
  | Right left head right =>
    have earlier := state.phase
    rw [active] at earlier
    obtain ⟨empty, memoEmpty, pair, leftReady⟩ := earlier
    step with hop_spec nodes before.bindings.deref right as ⟨answer, observed⟩
    cases answer with
    | Err reason =>
      cases reason with
      | Limit => exact observed.elim
      | Malformed =>
        have invalid : ¬ ∃ rightHead, HeadAt nodes before.bindings.val.length right rightHead := by
          simpa only [HopAt, deref_list] using observed
        exact (invalid (valid_head pair.2)).elim
    | Ok hop =>
      cases hop with
      | Ready rightHead =>
        obtain ⟨⟨a, atLeft⟩, ⟨b, atRight⟩⟩ := pair
        step with compare_spec impl nodes symbol injective before θ left right head rightHead a b state.model
          leftReady observed atLeft atRight empty pendingRoom as ⟨phase, after, effect⟩
        exact compared_transition members state active atLeft atRight effect
      | Link next =>
        have model : Model nodes symbol before.bindings.deref.val.length before.bindings.deref.val θ := by
          simpa only [deref_list] using state.model
        have validNext := link_valid model observed
        rw [deref_list] at validNext
        refine (WP.spec_ok _).mpr (change_phase members state ⟨empty, memoEmpty, ⟨pair.1, validNext⟩, leftReady⟩ ?_)
        intro W σ sat
        simp only [active, ActiveSat]
        simpa only [deref_list] using eq_link_right (bindings := before.bindings.deref)
          (by simpa only [deref_list] using sat) observed
          (by simpa only [deref_list] using pair) (by simpa only [deref_list] using validNext)
  | Occurs target rhs =>
    have pending := state.phase
    rw [active] at pending
    obtain ⟨t, represented, inside, unused, proper, exactOccurrences⟩ := pending
    step with scan_occurs_spec impl members laws nodes symbol θ before target rhs t state.model inside
      (by omega) exactOccurrences as ⟨phase, after, effect⟩
    exact scan_transition members state active represented inside unused proper effect
  | Done terminal =>
    exact (WP.spec_ok _).mpr ⟨rfl, ⟨θ, state⟩, fun _ => Iff.rfl, by simp, by simp⟩

end RwLogVerified.Runtime.Term
