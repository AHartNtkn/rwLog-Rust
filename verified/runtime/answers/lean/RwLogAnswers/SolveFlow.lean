import RwlogAnswers.Funs
import RwLogAnswers.JobJoin

/-! The same native controller handles equation and join drafts. It installs
only fully allocated registers, reads back only a solved draft, and keeps the
draft meaning fixed across suspensions. -/

open Aeneas Aeneas.Std Result rwlog_answers RwLog

namespace RwLogAnswers.SolveFlow

structure DraftAt (State Registers Matching Read RawRow : Type) where
  allocating : State → Draft → Registers → Prop
  allocated : State → Draft → Registers → Prop
  matching : State → Draft → Matching → Prop
  solved : State → Draft → Matching → Prop
  reading : State → Draft → Read → Prop
  decode : State → RawRow → Row

def ResultAtInterp {S Reg M R Native : Type} (model : DraftAt S Reg M R Native)
    (interpretation : Interp) (draft : Draft) (s : S) : Option Native → Prop
  | none => ∀ external, ¬ draft.ValidInterp interpretation external
  | some value => ∀ external, (model.decode s value).ValidInterp interpretation external ↔ draft.ValidInterp interpretation external

def PhaseAt {S Reg M R Native : Type} (model : DraftAt S Reg M R Native)
    (draft : Draft) (s : S) : solve.SolvePhase Reg M R → Prop
  | .Allocate job => model.allocating s draft job
  | .Match job => model.matching s draft job
  | .Read job => model.reading s draft job

structure SolverAtInterp {S Reg M R Native : Type} (native : solve.DraftSolver S Reg M R Native)
    (model : DraftAt S Reg M R Native) (interpretation : Interp) : Prop where
  allocate : ∀ s draft job, model.allocating s draft job → native.allocate s job ⦃ (result, after, next) =>
    match result with
    | .Err _ => True
    | .Ok false => model.allocating after draft next
    | .Ok true => model.allocated after draft next ⦄
  begin_match : ∀ s draft job, model.allocated s draft job → native.begin_match s job ⦃ (next, after) =>
    model.matching after draft next ⦄
  match_step : ∀ s draft job, model.matching s draft job → native.match_step s job 1#usize ⦃ (result, after, next) =>
    match result with
    | .Err _ => True
    | .Ok .Pending => model.matching after draft next
    | .Ok .Impossible => ResultAtInterp model interpretation draft after none
    | .Ok .Solved => model.solved after draft next ⦄
  begin_read : ∀ s draft job, model.solved s draft job → native.begin_read s job ⦃ (result, after) =>
    match result with
    | .Err _ => True
    | .Ok next => model.reading after draft next ⦄
  read_step : ∀ s draft job, model.reading s draft job → native.read_step s job ⦃ (result, after, next) =>
    match result with
    | .Err _ => True
    | .Ok none => model.reading after draft next
    | .Ok (some value) => ResultAtInterp model interpretation draft after (some value) ⦄

def StepAtInterp {S Reg M R Native : Type} (model : DraftAt S Reg M R Native)
    (interpretation : Interp) (draft : Draft) (out : core.result.Result (solve.SolveStep Reg M R Native) AnswerError × S) :
    Prop :=
  match out.1 with
  | .Err _ => True
  | .Ok (.Pending phase) => PhaseAt model draft out.2 phase
  | .Ok (.Ready value) => ResultAtInterp model interpretation draft out.2 value

/-- Slot allocation, matching, and readback are one live resumable
answer job. Successful dispatch returns only exact draft results. -/
theorem step_exact_interp {S Reg M R Native : Type} (native : solve.DraftSolver S Reg M R Native)
    (model : DraftAt S Reg M R Native) (interpretation : Interp) (draft : Draft)
    (laws : SolverAtInterp native model interpretation) (s : S) (phase : solve.SolvePhase Reg M R)
    (scheduled : PhaseAt model draft s phase) :
    solve.step native s phase ⦃ out => StepAtInterp model interpretation draft out ⦄ := by
  unfold solve.step
  cases phase with
  | Allocate job =>
    step with laws.allocate s draft job scheduled as ⟨result, after, next, checked⟩
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAtInterp]
    | Ok ready =>
      cases ready with
      | false =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, Bool.false_eq_true, ite_false, WP.spec_ok]
        exact checked
      | true =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, ite_true]
        step with laws.begin_match after draft next checked as ⟨matching, started, valid⟩
        exact valid
  | Match job =>
    step with laws.match_step s draft job scheduled as ⟨result, after, next, checked⟩
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAtInterp]
    | Ok progress =>
      cases progress with
      | Pending | Impossible =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok]
        exact checked
      | Solved =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        step with laws.begin_read after draft next checked as ⟨read, started, known⟩
        cases read with
        | Err error =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAtInterp]
        | Ok reader =>
          simp only [Std.bind_ok, WP.spec_ok]
          exact known
  | Read job =>
    step with laws.read_step s draft job scheduled as ⟨result, after, next, checked⟩
    cases result with
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, WP.spec_ok, StepAtInterp]
    | Ok response =>
      cases response <;> simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, WP.spec_ok] <;> exact checked

inductive Pauses {S Reg M R Native : Type} (native : solve.DraftSolver S Reg M R Native)
    (initial : S) (first : solve.SolvePhase Reg M R) : Nat → S → solve.SolvePhase Reg M R → Prop where
  | start : Pauses native initial first 0 initial first
  | next {steps : Nat} {before after : S} {pending continued : solve.SolvePhase Reg M R} :
    Pauses native initial first steps before pending →
    solve.step native before pending = .ok (.Ok (.Pending continued), after) →
    Pauses native initial first (steps + 1) after continued

theorem Pauses.preserves_draft_interp {S Reg M R Native : Type}
    {native : solve.DraftSolver S Reg M R Native} {model : DraftAt S Reg M R Native}
    {interpretation : Interp} {draft : Draft} (laws : SolverAtInterp native model interpretation)
    {first pending : solve.SolvePhase Reg M R} {initial current : S} {steps : Nat}
    (began : PhaseAt model draft initial first) (run : Pauses native initial first steps current pending) :
    PhaseAt model draft current pending := by
  induction run with
  | start => exact began
  | next prior continued ih =>
    have exactStep := step_exact_interp native model interpretation draft laws _ _ ih
    rw [continued, WP.spec_ok] at exactStep
    exact exactStep

theorem ready_exact_interp {S Reg M R Native : Type} (native : solve.DraftSolver S Reg M R Native)
    (model : DraftAt S Reg M R Native) (interpretation : Interp) (draft : Draft)
    (laws : SolverAtInterp native model interpretation) {first pending : solve.SolvePhase Reg M R}
    {initial current : S} {steps : Nat}
    (began : PhaseAt model draft initial first) (run : Pauses native initial first steps current pending) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) → ResultAtInterp model interpretation draft after value ⦄ := by
  refine WP.spec_mono (step_exact_interp native model interpretation draft laws current pending (run.preserves_draft_interp laws began)) ?_
  rintro ⟨result, after⟩ delivered value rfl
  exact delivered

def ObservesInterp {S Reg M R Native : Type} (model : DraftAt S Reg M R Native)
    (interpretation : Interp) (s : S) (value : Option Native) (external : Assignment) : Prop :=
  match value with
  | none => False
  | some row => (model.decode s row).ValidInterp interpretation external

/-- A ready observation preserves the input relation after every pause.
The input lemma can come from a primitive equation, a domain guard, or a
scoped join merge. -/
theorem ready_observes_interp {S Reg M R Native : Type} (native : solve.DraftSolver S Reg M R Native)
    (model : DraftAt S Reg M R Native) (interpretation : Interp) (draft : Draft)
    (laws : SolverAtInterp native model interpretation) {first pending : solve.SolvePhase Reg M R}
    {initial current : S} {steps : Nat}
    (began : PhaseAt model draft initial first) (run : Pauses native initial first steps current pending)
    (relation : Assignment → Prop) (exactDraft : ∀ external, draft.ValidInterp interpretation external ↔ relation external) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) →
        ∀ external, ObservesInterp model interpretation after value external ↔ relation external ⦄ := by
  refine WP.spec_mono (ready_exact_interp native model interpretation draft laws began run) ?_
  rintro ⟨result, after⟩ report value completed external
  have exactResult := report value completed
  cases value with
  | none =>
    exact ⟨False.elim, fun found => exactResult external ((exactDraft external).mpr found)⟩
  | some row => exact (exactResult external).trans (exactDraft external)

/-- Connect the live matcher/readback controller to the scoped join relation.
This covers a refuted join as well as a retained symbolic row. -/
theorem ready_join_interp {S Reg M R Native : Type} (native : solve.DraftSolver S Reg M R Native)
    (model : DraftAt S Reg M R Native) (interpretation : Interp) (left right : Row) (width : Nat)
    {nativeLeft nativeRight : List NativeColumn} {columns : List ScopedColumn} {eqs : List ScopedEquation}
    (decodeLeft decodeRight : Usize → Pat) (leftScope : left.Supported (· < width))
    (leftRead : nativeLeft.map (decodeColumn decodeLeft) = left.columns)
    (rightRead : nativeRight.map (decodeColumn decodeRight) = (right.rename (width + ·)).columns)
    (merged : MergeTrace nativeLeft nativeRight columns eqs)
    (laws : SolverAtInterp native model interpretation) {first pending : solve.SolvePhase Reg M R}
    {initial current : S} {steps : Nat}
    (began : PhaseAt model (mergeDraft left right width columns eqs decodeLeft decodeRight) initial first)
    (run : Pauses native initial first steps current pending) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) → ∀ external,
        ObservesInterp model interpretation after value external ↔ left.ValidInterp interpretation external ∧ right.ValidInterp interpretation external ⦄ := by
  apply ready_observes_interp native model interpretation _ laws began run
  intro external
  have picked := merged.decoded decodeLeft decodeRight
  rw [leftRead, rightRead] at picked
  exact join_exact_interp interpretation left right width external leftScope _ _ picked

/-! The native controller under the interpretation fixed by the source sorts. -/

abbrev ResultAt {S Reg M R Native : Type} (model : DraftAt S Reg M R Native)
    (sorts : Sorts) (draft : Draft) (s : S) : Option Native → Prop :=
  ResultAtInterp model sorts.interp draft s

abbrev SolverAt {S Reg M R Native : Type} (native : solve.DraftSolver S Reg M R Native)
    (model : DraftAt S Reg M R Native) (sorts : Sorts) : Prop :=
  SolverAtInterp native model sorts.interp

abbrev StepAt {S Reg M R Native : Type} (model : DraftAt S Reg M R Native)
    (sorts : Sorts) (draft : Draft) (out : core.result.Result (solve.SolveStep Reg M R Native) AnswerError × S) : Prop :=
  StepAtInterp model sorts.interp draft out

abbrev Observes {S Reg M R Native : Type} (model : DraftAt S Reg M R Native)
    (sorts : Sorts) (s : S) (value : Option Native) (external : Assignment) : Prop :=
  ObservesInterp model sorts.interp s value external

theorem step_exact {S Reg M R Native : Type} (native : solve.DraftSolver S Reg M R Native)
    (model : DraftAt S Reg M R Native) (sorts : Sorts) (draft : Draft)
    (laws : SolverAt native model sorts) (s : S) (phase : solve.SolvePhase Reg M R)
    (scheduled : PhaseAt model draft s phase) :
    solve.step native s phase ⦃ out => StepAt model sorts draft out ⦄ :=
  step_exact_interp native model sorts.interp draft laws s phase scheduled

theorem Pauses.preserves_draft {S Reg M R Native : Type}
    {native : solve.DraftSolver S Reg M R Native} {model : DraftAt S Reg M R Native}
    {sorts : Sorts} {draft : Draft} (laws : SolverAt native model sorts)
    {first pending : solve.SolvePhase Reg M R} {initial current : S} {steps : Nat}
    (began : PhaseAt model draft initial first) (run : Pauses native initial first steps current pending) :
    PhaseAt model draft current pending :=
  run.preserves_draft_interp laws began

theorem ready_exact {S Reg M R Native : Type} (native : solve.DraftSolver S Reg M R Native)
    (model : DraftAt S Reg M R Native) (sorts : Sorts) (draft : Draft)
    (laws : SolverAt native model sorts) {first pending : solve.SolvePhase Reg M R}
    {initial current : S} {steps : Nat}
    (began : PhaseAt model draft initial first) (run : Pauses native initial first steps current pending) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) → ResultAt model sorts draft after value ⦄ :=
  ready_exact_interp native model sorts.interp draft laws began run

theorem ready_observes {S Reg M R Native : Type} (native : solve.DraftSolver S Reg M R Native)
    (model : DraftAt S Reg M R Native) (sorts : Sorts) (draft : Draft)
    (laws : SolverAt native model sorts) {first pending : solve.SolvePhase Reg M R}
    {initial current : S} {steps : Nat}
    (began : PhaseAt model draft initial first) (run : Pauses native initial first steps current pending)
    (relation : Assignment → Prop) (exactDraft : ∀ external, draft.Valid sorts external ↔ relation external) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) →
        ∀ external, Observes model sorts after value external ↔ relation external ⦄ :=
  ready_observes_interp native model sorts.interp draft laws began run relation exactDraft

theorem ready_join {S Reg M R Native : Type} (native : solve.DraftSolver S Reg M R Native)
    (model : DraftAt S Reg M R Native) (sorts : Sorts) (left right : Row) (width : Nat)
    {nativeLeft nativeRight : List NativeColumn} {columns : List ScopedColumn} {eqs : List ScopedEquation}
    (decodeLeft decodeRight : Usize → Pat) (leftScope : left.Supported (· < width))
    (leftRead : nativeLeft.map (decodeColumn decodeLeft) = left.columns)
    (rightRead : nativeRight.map (decodeColumn decodeRight) = (right.rename (width + ·)).columns)
    (merged : MergeTrace nativeLeft nativeRight columns eqs)
    (laws : SolverAt native model sorts) {first pending : solve.SolvePhase Reg M R}
    {initial current : S} {steps : Nat}
    (began : PhaseAt model (mergeDraft left right width columns eqs decodeLeft decodeRight) initial first)
    (run : Pauses native initial first steps current pending) :
    solve.step native current pending ⦃ (result, after) =>
      ∀ value, result = .Ok (.Ready value) → ∀ external,
        Observes model sorts after value external ↔ left.Valid sorts external ∧ right.Valid sorts external ⦄ :=
  ready_join_interp native model sorts.interp left right width decodeLeft decodeRight leftScope leftRead rightRead
    merged laws began run

end RwLogAnswers.SolveFlow
