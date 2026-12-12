import RwLogVerified.NativeMemo
import RwLogAnswers.Intern

/-! Appending unrelated nodes preserves every captured operand of a suspended matcher. -/

namespace RwLogVerified.NativeMatcherArena

open Aeneas Aeneas.Std RwLogAnswers
open RwLog (Pat Sym Term)
open Runtime.Term

private theorem valid_stable {before after : Slice Node} {names : Nat → Sym} {width : Nat} {value : View}
    (extension : PrefixAt before after) (valid : ValidView before names width value) : ValidView after names width value := by
  obtain ⟨t, represented⟩ := valid
  exact ⟨t, TermAt.stable extension represented⟩

private theorem hit_unchanged {before after : Slice Node} {names : Nat → Sym} {width : Nat} {θ : Nat → Pat}
    {target : Nat} {value : View} (extension : PrefixAt before after) (valid : ValidView before names width value) :
    Hit before names width θ target value ↔ Hit after names width θ target value := by
  constructor
  · rintro ⟨t, represented, seen⟩
    exact ⟨t, TermAt.stable extension represented, seen⟩
  · rintro ⟨t, represented, seen⟩
    obtain ⟨prior, captured⟩ := valid
    have same := term_unique represented (TermAt.stable extension captured)
    exact ⟨prior, captured, same ▸ seen⟩

private theorem stack_unchanged {before after : Slice Node} {names : Nat → Sym} {width : Nat} {θ : Nat → Pat}
    {target : Nat} {frames : List ScanFrame} (extension : PrefixAt before after)
    (stack : SoundStack (ValidView before names width) (Hit before names width θ target) frames) :
    SoundStack (ValidView after names width) (Hit after names width θ target) frames ∧
      (Todo (Hit before names width θ target) frames ↔ Todo (Hit after names width θ target) frames) := by
  induction stack with
  | nil => exact ⟨.nil, by simp⟩
  | @visit v rest valid _ later =>
    refine ⟨.visit (valid_stable extension valid) later.1, ?_⟩
    change Todo (Hit before names width θ target) ([.Visit v] ++ rest) ↔
      Todo (Hit after names width θ target) ([.Visit v] ++ rest)
    rw [todo_append, todo_append, todo_visit, todo_visit, hit_unchanged extension valid, later.2]
  | @finish v rest valid needs _ later =>
    refine ⟨.finish (valid_stable extension valid) (fun seen => later.2.mp (needs ((hit_unchanged extension valid).mpr seen))) later.1, ?_⟩
    change Todo (Hit before names width θ target) ([.Finish v] ++ rest) ↔
      Todo (Hit after names width θ target) ([.Finish v] ++ rest)
    simp only [todo_append, todo_finish, false_or, later.2]

private theorem occurs_stable {before after : Slice Node} {names : Nat → Sym} {width : Nat} {θ : Nat → Pat}
    {target : Nat} {rhs : Pat} {frames : List ScanFrame} {memo : Set View} (extension : PrefixAt before after)
    (valid : OccursInvariant before names width θ target rhs frames memo) :
    OccursInvariant after names width θ target rhs frames memo := by
  obtain ⟨stack, agrees⟩ := stack_unchanged extension valid.stack
  refine ⟨stack, valid.exactOccurrences.trans agrees, ?_⟩
  intro value present
  obtain ⟨typed, safe⟩ := valid.safe value present
  exact ⟨valid_stable extension typed, fun seen => safe ((hit_unchanged extension typed).mpr seen)⟩

private theorem equation_stable {before after : Slice Node} {names : Nat → Sym} {width : Nat} {equation : Equation}
    (extension : PrefixAt before after) (known : WellEquation before names width equation) : WellEquation after names width equation :=
  ⟨valid_stable extension known.1, valid_stable extension known.2⟩

private theorem equation_unchanged {W : Type} {before after : Slice Node} {names : Nat → Sym} {width : Nat} {equation : Equation}
    (extension : PrefixAt before after) (known : WellEquation before names width equation) (σ : Nat → Term W) :
    EqSat before names width σ equation ↔ EqSat after names width σ equation := by
  obtain ⟨⟨a, left⟩, ⟨b, right⟩⟩ := known
  obtain ⟨lhs, rhs⟩ := equation
  exact (eq_sat_exact σ left right).trans ((eq_sat_exact σ (TermAt.stable extension left) (TermAt.stable extension right)).symm)

private theorem environment_unchanged {W : Type} {before after : Slice Node} {names : Nat → Sym} {width : Nat} {env : Slots}
    {θ : Nat → Pat} (extension : PrefixAt before after) (known : Model before names width env θ) (σ : Nat → Term W) :
    Satisfies before names width env σ ↔ Satisfies after names width env σ := by
  constructor
  · intro accepted index value taken
    obtain ⟨t, represented, assigned⟩ := accepted index value taken
    exact ⟨t, TermAt.stable extension represented, assigned⟩
  · intro accepted index value taken
    obtain ⟨raw, represented, _⟩ := known.solves index value taken
    obtain ⟨t, decoded, assigned⟩ := accepted index value taken
    have same := term_unique decoded (TermAt.stable extension represented)
    exact ⟨raw, represented, same ▸ assigned⟩

private theorem phase_stable {M : Type} {members : M → Set View} {before after : Slice Node} {names : Nat → Sym} {θ : Nat → Pat}
    {s : KernelState M} {phase : Phase} (extension : PrefixAt before after)
    (well : PhaseWell members before names θ s phase) : PhaseWell members after names θ s phase := by
  cases phase with
  | Pending => exact well
  | Left left right => exact ⟨well.1, well.2.1, equation_stable extension well.2.2⟩
  | Right left head right => exact ⟨well.1, well.2.1, equation_stable extension well.2.2.1, Readiness_stable extension well.2.2.2⟩
  | Done terminal => cases terminal <;> exact well
  | Occurs target rhs =>
    obtain ⟨pattern, read, inside, unresolved, different, prior⟩ := well
    exact ⟨pattern, TermAt.stable extension read, inside, unresolved, different, occurs_stable extension prior⟩

private theorem active_unchanged {W M : Type} {members : M → Set View} {before after : Slice Node} {names : Nat → Sym}
    {θ : Nat → Pat} {s : KernelState M} {phase : Phase} (extension : PrefixAt before after)
    (well : PhaseWell members before names θ s phase) (σ : Nat → Term W) :
    ActiveSat before names s.bindings.val.length σ phase ↔ ActiveSat after names s.bindings.val.length σ phase := by
  cases phase with
  | Pending => exact Iff.rfl
  | Left left right => exact equation_unchanged extension well.2.2 σ
  | Right left head right => exact equation_unchanged extension well.2.2.1 σ
  | Done terminal => cases terminal <;> exact Iff.rfl
  | Occurs target rhs =>
    obtain ⟨pattern, read, _, _, _, _⟩ := well
    exact (bound_sat_exact σ target read).trans ((bound_sat_exact σ target (TermAt.stable extension read)).symm)

/-- A native matcher captures only already-issued nodes. An append by
another worker preserves its exact relation and checked state. -/
theorem kernel_unchanged {M : Type} {members : M → Set View} {before after : Slice Node} {names : Nat → Sym}
    {θ : Nat → Pat} {s : KernelState M} (extension : PrefixAt before after) (well : KernelWell members before names s θ) :
    KernelWell members after names s θ ∧ ∀ {W : Type} (σ : Nat → Term W),
      Meaning before names s σ ↔ Meaning after names s σ := by
  refine ⟨⟨model_stable extension well.model,
    fun equation present => equation_stable extension (well.pending equation present), phase_stable extension well.phase⟩, ?_⟩
  intro W σ
  have equations : EqsSat before names s.bindings.val.length σ s.pending.val ↔ EqsSat after names s.bindings.val.length σ s.pending.val := by
    constructor
    · intro accepted pair present
      exact (equation_unchanged extension (well.pending pair present) σ).mp (accepted pair present)
    · intro accepted pair present
      exact (equation_unchanged extension (well.pending pair present) σ).mpr (accepted pair present)
  exact and_congr (environment_unchanged extension well.model σ) (and_congr equations (active_unchanged extension well.phase σ))


abbrev Matching := NativeMatcher.NState NativeMemo.Raw
abbrev Source := Slice NativeMatcher.NNode

def width (state : Matching) : Nat := (NativeMatcher.bindings state.bindings).val.length

/-- The actual bounded matcher calls can be interleaved with certified
append-only changes to the active arena. -/
inductive Trace : Source → Matching → Source → Matching → Prop where
  | start (source : Source) (initial : Matching) : Trace source initial source initial
  | resume {original source : Source} {initial before after : Matching}
      {work remaining : Usize} {status : NativeMatcher.NStatus} :
    Trace original initial source before → Room (NativeMatcher.state before) work →
    rwlog_native_answers.rwlog_term.unify.Unification.resume NativeMemo.live before source work = .ok (status, after, remaining) →
    Trace original initial source after
  | interleave {original before after : Source} {initial current : Matching} :
    Trace original initial before current → PrefixAt (NativeMatcher.nodes before) (NativeMatcher.nodes after) →
    Trace original initial after current

theorem Trace.prefix {original source : Source} {initial after : Matching} (trace : Trace original initial source after) :
    PrefixAt (NativeMatcher.nodes original) (NativeMatcher.nodes source) := by
  induction trace with
  | start => exact PrefixAt.refl _
  | resume _ _ _ prior => exact prior
  | interleave _ extension prior => exact prior.trans extension

theorem trace_exact (names : Nat → Sym) (injective : Function.Injective names)
    {original source : Source} {initial after : Matching}
    (trace : Trace original initial source after) (ready : NativeMemo.Ready original names initial) :
    NativeMemo.Ready source names after ∧ width initial = width after ∧
    ∀ {W : Type} (σ : Nat → Term W), Meaning (NativeMatcher.nodes original) names (NativeMatcher.state initial) σ ↔
      Meaning (NativeMatcher.nodes source) names (NativeMatcher.state after) σ := by
  induction trace with
  | start => exact ⟨ready, rfl, fun _ => Iff.rfl⟩
  | resume _ room returned ih =>
    obtain ⟨prepared, originalWidth, meaning⟩ := ih ready
    have native := NativeMemo.live_resume_correct _ names injective _ _ prepared.valid ⟨prepared.well, room⟩
    rw [returned, WP.spec_ok] at native
    obtain ⟨typed, rfl, proof⟩ := native
    refine ⟨⟨typed.memo.property, proof.1.1⟩, originalWidth.trans ?_, fun σ => (meaning σ).trans (proof.2.2.1.2 σ)⟩
    simpa [width, NativeMatcher.state, NativeMemo.admit, NativeMatcher.eraseState] using proof.2.2.1.1.symm
  | interleave _ extension ih =>
    obtain ⟨prepared, originalWidth, meaning⟩ := ih ready
    obtain ⟨θ, known⟩ := prepared.well
    have transferred := kernel_unchanged extension known
    exact ⟨⟨prepared.valid, ⟨θ, transferred.1⟩⟩, originalWidth, fun σ => (meaning σ).trans (transferred.2 σ)⟩

/-- Native successful Match still provides the principal solution for the
original equations after unrelated append-only jobs have interleaved. -/
theorem answer_match_principal (original : Source) (arena : NativeEquation.Arena) (terms : rwlog_native_answers.Terms)
    (names : Nat → Sym) (injective : Function.Injective names) (initial before solved : Matching)
    (remaining : Usize) (prepared : NativeMemo.Ready original names initial)
    (trace : Trace original initial arena.nodes.deref before) (room : Room (NativeMatcher.state before) 1#usize)
    (called : rwlog_native_answers.rwlog_term.unify.Unification.resume NativeMemo.live before arena.nodes.deref 1#usize =
      .ok (.Solved, solved, remaining)) :
    ∃ rb : rwlog_native_answers.Readback,
      rwlog_native_answers.AnswerJob.step ⟨.Solve (.Match (terms, before))⟩ arena = .ok (.Ok (.Pending ⟨.Solve (.Read rb)⟩), arena) ∧
      ∃ θ, Model (NativeObservation.termSlice arena) names (NativeEquation.readbackBindings rb).val.length (NativeEquation.readbackBindings rb).val θ ∧
        Meaning (NativeMatcher.nodes original) names (NativeMatcher.state initial) θ ∧
        ∀ {W : Type} (σ : Nat → Term W), Meaning (NativeMatcher.nodes original) names (NativeMatcher.state initial) σ →
          ∀ x, (θ x).bind σ = σ x := by
  obtain ⟨ready, _, originalRelation⟩ := trace_exact names injective trace prepared
  obtain ⟨rb, native, _, θ, model, solves, principal⟩ :=
    NativeMemo.answer_match_principal arena terms names injective before solved remaining ready.valid ⟨ready.well, room⟩ called
  exact ⟨rb, native, θ, model, (originalRelation θ).mpr solves, fun σ h => principal σ ((originalRelation σ).mp h)⟩

end RwLogVerified.NativeMatcherArena
