import RwLogAnswers.JobSolve

/-! Other engine tickets may append arena nodes while a match is paused.
Every held view, binding, and pending occurs check retains its denotation. -/

namespace RwLogAnswers

open Aeneas Aeneas.Std Result rwlog_term RwLog
open RwLogVerified.Runtime.Term

variable {M : Type} {members : M → Set View} {impl : unify.OccursMemo M}

private theorem valid_stable {prior next : Slice Node} {symbol : Nat → Sym} {width : Nat} {v : View}
    (extension : PrefixAt prior next) (h : ValidView prior symbol width v) :
    ValidView next symbol width v := by
  obtain ⟨t, atPrior⟩ := h
  exact ⟨t, TermAt.stable extension atPrior⟩

private theorem well_equation_stable {prior next : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {entry : Equation} (extension : PrefixAt prior next) (h : WellEquation prior symbol width entry) :
    WellEquation next symbol width entry :=
  ⟨valid_stable extension h.1, valid_stable extension h.2⟩

private theorem eq_stable {W : Type} {prior next : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {entry : Equation} (extension : PrefixAt prior next) (h : WellEquation prior symbol width entry)
    (σ : Nat → RwLog.Term W) : EqSat prior symbol width σ entry ↔ EqSat next symbol width σ entry := by
  rcases entry with ⟨l, r⟩
  obtain ⟨⟨a, fromL⟩, ⟨b, fromR⟩⟩ := h
  exact (eq_sat_exact σ fromL fromR).trans (eq_sat_exact σ
    (TermAt.stable extension fromL) (TermAt.stable extension fromR)).symm

private theorem sat_stable {W : Type} {prior next : Slice Node} {symbol : Nat → Sym} {width : Nat}
    {env : Slots} {θ : Nat → Pat} (extension : PrefixAt prior next) (known : Model prior symbol width env θ)
    (σ : Nat → RwLog.Term W) : Satisfies prior symbol width env σ ↔ Satisfies next symbol width env σ := by
  constructor
  · intro old x rhs stored
    obtain ⟨t, decoded, assigned⟩ := old x rhs stored
    exact ⟨t, TermAt.stable extension decoded, assigned⟩
  · intro result x rhs stored
    obtain ⟨t, old, _⟩ := known.solves x rhs stored
    obtain ⟨new, decoded, assigned⟩ := result x rhs stored
    have same := term_unique decoded (TermAt.stable extension old)
    exact ⟨t, old, same ▸ assigned⟩

private theorem hit_stable {prior next : Slice Node} {symbol : Nat → Sym} {width : Nat} {θ : Nat → Pat}
    {target : Nat} {v : View} (extension : PrefixAt prior next)
    (valid : ValidView prior symbol width v) : Hit prior symbol width θ target v ↔ Hit next symbol width θ target v := by
  constructor
  · rintro ⟨t, represented, hit⟩
    exact ⟨t, TermAt.stable extension represented, hit⟩
  · rintro ⟨t, represented, hit⟩
    obtain ⟨old, atPrior⟩ := valid
    have same := term_unique represented (TermAt.stable extension atPrior)
    exact ⟨old, atPrior, same ▸ hit⟩

private theorem stack_stable {prior next : Slice Node} {symbol : Nat → Sym} {width : Nat} {θ : Nat → Pat}
    {target : Nat} {pending : List ScanFrame} (extension : PrefixAt prior next)
    (stack : SoundStack (ValidView prior symbol width) (Hit prior symbol width θ target) pending) :
    SoundStack (ValidView next symbol width) (Hit next symbol width θ target) pending ∧
      (Todo (Hit prior symbol width θ target) pending ↔ Todo (Hit next symbol width θ target) pending) := by
  induction stack with
  | nil => exact ⟨.nil, by simp⟩
  | @visit v rest valid _ ih =>
    have same := hit_stable (θ := θ) (target := target) extension valid
    refine ⟨.visit (valid_stable extension valid) ih.1, ?_⟩
    rw [show unify.ScanFrame.Visit v :: rest = [.Visit v] ++ rest from rfl,
      todo_append, todo_append, todo_visit, todo_visit, same, ih.2]
  | @finish v rest valid waiting _ ih =>
    have same := hit_stable (θ := θ) (target := target) extension valid
    refine ⟨.finish (valid_stable extension valid) (fun hit => ih.2.mp (waiting (same.mpr hit))) ih.1, ?_⟩
    rw [show unify.ScanFrame.Finish v :: rest = [.Finish v] ++ rest from rfl,
      todo_append, todo_append, ih.2]
    simp

theorem kernel_well_stable {prior next : Slice Node} {symbol : Nat → Sym} {state : KernelState M}
    {θ : Nat → Pat} (extension : PrefixAt prior next) (well : KernelWell members prior symbol state θ) :
    KernelWell members next symbol state θ := by
  refine ⟨model_stable extension well.model, fun eq seen => well_equation_stable extension (well.pending eq seen), ?_⟩
  have phase := well.phase
  cases active : state.phase with
  | Pending => simpa only [PhaseWell, active] using phase
  | Left l r =>
    rw [active] at phase
    exact ⟨phase.1, phase.2.1, well_equation_stable extension phase.2.2⟩
  | Right l head r =>
    rw [active] at phase
    exact ⟨phase.1, phase.2.1, well_equation_stable extension phase.2.2.1, Readiness_stable extension phase.2.2.2⟩
  | Occurs target rhs =>
    rw [active] at phase
    obtain ⟨t, represented, inside, free, distinct, occurrence⟩ := phase
    have checked := stack_stable extension occurrence.stack
    refine ⟨t, TermAt.stable extension represented, inside, free, distinct,
      ⟨checked.1, occurrence.exactOccurrences.trans checked.2, ?_⟩⟩
    intro v entry
    obtain ⟨valid, absent⟩ := occurrence.safe v entry
    exact ⟨valid_stable extension valid, fun hit => absent ((hit_stable extension valid).mpr hit)⟩
  | Done status =>
    cases status
    · simpa only [PhaseWell, active] using phase
    · simp only [PhaseWell]
    · simp only [PhaseWell, active] at phase
    · simp only [PhaseWell, active] at phase

theorem solver_meaning_stable {W : Type} {prior next : Slice Node} {symbol : Nat → Sym} {state : KernelState M}
    {θ : Nat → Pat} (extension : PrefixAt prior next) (well : KernelWell members prior symbol state θ)
    (σ : Nat → RwLog.Term W) : Meaning prior symbol state σ ↔ Meaning next symbol state σ := by
  have pending : EqsSat prior symbol state.bindings.val.length σ state.pending.val ↔
      EqsSat next symbol state.bindings.val.length σ state.pending.val := by
    constructor
    · exact fun old eq seen => (eq_stable extension (well.pending eq seen) σ).mp (old eq seen)
    · exact fun new eq seen => (eq_stable extension (well.pending eq seen) σ).mpr (new eq seen)
  have staysActive : ActiveSat prior symbol state.bindings.val.length σ state.phase ↔
      ActiveSat next symbol state.bindings.val.length σ state.phase := by
    have phase := well.phase
    cases active : state.phase with
    | Pending => rfl
    | Left l r =>
      rw [active] at phase
      exact eq_stable extension phase.2.2 σ
    | Right l head r =>
      rw [active] at phase
      exact eq_stable extension phase.2.2.1 σ
    | Occurs target rhs =>
      rw [active] at phase
      obtain ⟨t, represented, _, _, _, _⟩ := phase
      exact (bound_sat_exact σ target represented).trans
        (bound_sat_exact σ target (TermAt.stable extension represented)).symm
    | Done status => cases status <;> rfl
  exact (sat_stable extension well.model σ).and (pending.and staysActive)

theorem SolverAt.stable {prior next : Slice Node} {symbol : Nat → Sym} {source : Eqns Nat}
    {state : KernelState M} (extension : PrefixAt prior next) (held : SolverAt (members := members) prior symbol source state) :
    SolverAt (members := members) next symbol source state := by
  obtain ⟨θ, well⟩ := held.well
  exact ⟨⟨θ, kernel_well_stable extension well⟩,
    fun σ => (held.meaning σ).trans (solver_meaning_stable extension well σ)⟩

/-- In the live agenda, a match ticket can be paused or interleaved with
an append by another job. Neither event changes its original equation set. -/
inductive SolverVisits (impl : unify.OccursMemo M) : Slice Node → KernelState M → Slice Node → KernelState M → Prop where
  | refl (nodes : Slice Node) (state : KernelState M) : SolverVisits (impl := impl) nodes state nodes state
  | pause {original nodes : Slice Node} {start before after : KernelState M} :
      SolverVisits (impl := impl) original start nodes before → SolverPauses (impl := impl) nodes before after →
      SolverVisits (impl := impl) original start nodes after
  | publish {original prior next : Slice Node} {start state : KernelState M} :
      SolverVisits (impl := impl) original start prior state → PrefixAt prior next → SolverVisits (impl := impl) original start next state

theorem SolverVisits.held (laws : MemoLaws impl members) {original nodes : Slice Node} {symbol : Nat → Sym} {source : Eqns Nat}
    (injective : Function.Injective symbol) {start state : KernelState M}
    (visits : SolverVisits (impl := impl) original start nodes state) (initial : SolverAt (members := members) original symbol source start) :
    SolverAt (members := members) nodes symbol source state := by
  induction visits with
  | refl => exact initial
  | pause _ next ih => exact next.held laws injective (ih initial)
  | publish _ append ih => exact (ih initial).stable append

end RwLogAnswers
