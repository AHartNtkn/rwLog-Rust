import RwLogVerified.RuntimeKernel
import RwLogVerified.RuntimeRowArena
import RwLogAnswers.SolveFlow

/-! The ready branch of the queued answer job uses the exact row returned
by the native allocation, matching, and readback controller. -/

namespace RwLogVerified.RuntimeKernel

open Aeneas Aeneas.Std rwlog_answers rwlog_agenda RwLog
open RwLogAnswers.JoinAssembly (NativeAnswer)
open RwLogAnswers.RowReadback (decodeRow nativeRecorded)
open RwLogAnswers.SolveFlow (DraftAt PhaseAt SolverAtInterp)
open Runtime.Term (Node TermAt)
open RuntimeRowArena (Captured InRow meaning)
open RuntimeConsume (StorageAt)
open RuntimeProducer (ServiceView)
open RuntimeRelay (OnSuccess)

variable {S Job Row Error : Type}

/-- The Engine's job tag and arena borrow project to the native solver.
Template and selection phases only enqueue a successor. The solve phase
returns the solver's ready payload unchanged after committing its arena. -/
structure SolverReadout (host : solve.KernelHost S Job Row Error) (M : Interp) where
  Arena : Type
  Registers : Type
  Matching : Type
  Read : Type
  native : solve.DraftSolver Arena Registers Matching Read Row
  state : S → Arena
  phaseOf : Job → Option (solve.SolvePhase Registers Matching Read)
  model : DraftAt Arena Registers Matching Read Row
  laws : SolverAtInterp native model M
  step : ∀ before job reply after, host.step_job before job = .ok (reply, after) →
    match phaseOf job with
    | none => OnSuccess reply (fun progress => ∃ next, progress = .Pending next)
    | some phase => ∃ output, solve.step native (state before) phase = .ok (output, state after) ∧
      match output with
      | .Err _ => ∃ error, reply = .Err error
      | .Ok (.Pending phase) => ∃ next, reply = .Ok (.Pending next) ∧ phaseOf next = some phase
      | .Ok (.Ready value) => reply = .Ok (.Ready value)

/-- The captured draft describes the solver phase stored in this exact
queued job. A preparation job has no solver phase yet. -/
def CapturedDraft {host : solve.KernelHost S Job Row Error} {M : Interp}
    (readout : SolverReadout host M) (state : S) (job : Job) (draft : RwLogAnswers.Draft) : Prop :=
  ∀ phase, readout.phaseOf job = some phase → PhaseAt readout.model draft (readout.state state) phase

theorem SolverReadout.ready_phase {host : solve.KernelHost S Job Row Error} {M : Interp}
    (readout : SolverReadout host M) {before after : S} {job : Job} {value : Option Row}
    (ready : host.step_job before job = .ok (.Ok (.Ready value), after)) :
    ∃ phase, readout.phaseOf job = some phase ∧
      solve.step readout.native (readout.state before) phase = .ok (.Ok (.Ready value), readout.state after) := by
  have call := readout.step _ _ _ _ ready
  cases phase : readout.phaseOf job with
  | none =>
    simp only [phase, OnSuccess] at call
    obtain ⟨_, impossible⟩ := call
    cases impossible
  | some selected =>
    simp only [phase] at call
    obtain ⟨output, ran, returned⟩ := call
    cases output with
    | Err error =>
      obtain ⟨_, impossible⟩ := returned
      cases impossible
    | Ok step =>
      cases step with
      | Pending next =>
        obtain ⟨_, impossible, _⟩ := returned
        injection impossible with different
        cases different
      | Ready row =>
        cases returned
        exact ⟨selected, rfl, ran⟩

theorem SolverReadout.ready_exact_interp {host : solve.KernelHost S Job Row Error} {M : Interp}
    (readout : SolverReadout host M) {before after : S} {job : Job} {row : Row} {draft : RwLogAnswers.Draft}
    (ready : host.step_job before job = .ok (.Ok (.Ready (some row)), after))
    (captured : CapturedDraft readout before job draft) :
    ∀ σ, (readout.model.decode (readout.state after) row).ValidInterp M σ ↔ draft.ValidInterp M σ := by
  obtain ⟨phase, selected, ran⟩ := readout.ready_phase ready
  have output := RwLogAnswers.SolveFlow.ready_exact_interp readout.native readout.model M draft readout.laws
    (captured phase selected) .start
  rw [ran, WP.spec_ok] at output
  exact output (some row) rfl

/-- A solve-phase suspension transfers the captured draft to the exact
successor returned by the host. -/
theorem SolverReadout.pending_exact {host : solve.KernelHost S Job Row Error} {M : Interp}
    (readout : SolverReadout host M) {before after : S} {job next : Job} {draft : RwLogAnswers.Draft}
    {phase : solve.SolvePhase readout.Registers readout.Matching readout.Read}
    (selected : readout.phaseOf job = some phase)
    (pending : host.step_job before job = .ok (.Ok (.Pending next), after))
    (captured : CapturedDraft readout before job draft) :
    (readout.phaseOf next).isSome ∧ CapturedDraft readout after next draft := by
  have call := readout.step _ _ _ _ pending
  rw [selected] at call
  obtain ⟨output, ran, returned⟩ := call
  cases output with
  | Err error =>
    obtain ⟨_, impossible⟩ := returned
    cases impossible
  | Ok progress =>
    cases progress with
    | Ready value => cases returned
    | Pending successor =>
      obtain ⟨nextJob, same, installed⟩ := returned
      have sameJob : next = nextJob := by
        injection same with progress
        injection progress
      subst nextJob
      refine ⟨by simp [installed], ?_⟩
      intro stored read
      have equal : successor = stored := Option.some.inj (installed.symm.trans read)
      subst stored
      have valid := RwLogAnswers.SolveFlow.step_exact_interp readout.native readout.model M draft
        readout.laws (readout.state before) phase (captured phase selected)
      rw [ran, WP.spec_ok] at valid
      exact valid

section Publication

variable {Reduce Key Effect : Type}
variable {service : ServiceView S (Work Job Row Reduce Key) Effect Error}
variable {pending : S → List (queue.Ticketed (Work Job Row Reduce Key))}
variable {first allocated : S → U64} {rows : S → List Row}
variable {storage : StorageAt service pending}

/-- Publication originates from the actual ready row of the captured
kernel job. The stage is the host state installed by that same step. -/
theorem Readout.PublicationOrigin.ready_exact_interp
    {readout : Readout service pending first allocated rows storage} {M : Interp}
    {before : S} {target destination : Usize} {job : Job} {enforce : Bool} {row : Row}
    (origin : readout.PublicationOrigin before target job enforce destination row)
    (solver : SolverReadout readout.host M) {draft : RwLogAnswers.Draft}
    (captured : CapturedDraft solver before job draft) :
    destination = target ∧ ∃ stepped,
      readout.host.step_job before job = .ok (.Ok (.Ready (some row)), stepped) ∧
      ∀ σ, (solver.model.decode (solver.state stepped) row).ValidInterp M σ ↔ draft.ValidInterp M σ := by
  obtain ⟨owner, _, stepped, _, ready, _, _⟩ := origin
  exact ⟨owner, stepped, ready, solver.ready_exact_interp ready captured⟩

end Publication

section NativeRows

variable {Reduce Key Effect : Type}
variable {service : ServiceView S (Work Job NativeAnswer Reduce Key) Effect Error}
variable {pending : S → List (queue.Ticketed (Work Job NativeAnswer Reduce Key))}
variable {first allocated : S → U64} {rows : S → List NativeAnswer}
variable {storage : StorageAt service pending}

/-- Read the same finished handles from the scheduler's arena, then
transport the row and its meaning across subsequent arena appends. -/
theorem SolverReadout.ready_meaning
    {host : solve.KernelHost S Job NativeAnswer Error} {M : Interp}
    (solver : SolverReadout host M) {before stepped : S} {job : Job} {row : NativeAnswer}
    {draft : RwLogAnswers.Draft} (captured : CapturedDraft solver before job draft)
    (ready : host.step_job before job = .ok (.Ok (.Ready (some row)), stepped))
    {prior later : Slice Node} (names : Nat → Sym)
    (readback : ∃ term, solver.model.decode (solver.state stepped) row = decodeRow term (nativeRecorded row) ∧
      ∀ handle, InRow row handle → TermAt prior names row.width.val ⟨handle, 0#usize⟩ (term handle))
    (extension : RwLogAnswers.PrefixAt prior later) :
    Captured later names row ∧ ∀ σ, meaning M later names row σ ↔ draft.ValidInterp M σ := by
  obtain ⟨term, decoded, handles⟩ := readback
  obtain ⟨found, read⟩ := RuntimeRowArena.finished_readback term handles
  have width : row.width.val ≤ 2^UScalarTy.Usize.numBits :=
    Nat.le_of_lt (by simpa [UScalarTy.Usize_numBits_eq] using row.width.bv.isLt)
  have stable := found.decode_stable extension row.width.val row.width.val
    (Nat.le_refl _) (Nat.le_refl _) width width
  refine ⟨found.retained extension, fun σ => ?_⟩
  unfold meaning
  rw [← stable, read, ← decoded]
  exact solver.ready_exact_interp ready captured σ

/-- A directly published row uses the result of the same native solver
step that the key gate accepted. -/
theorem Readout.PublicationOrigin.ready_meaning
    {readout : Readout service pending first allocated rows storage} {M : Interp}
    {before after : S} {target destination : Usize} {job : Job} {enforce : Bool} {row : NativeAnswer}
    (origin : readout.PublicationOrigin before target job enforce destination row)
    (solver : SolverReadout readout.host M) {draft : RwLogAnswers.Draft}
    (captured : CapturedDraft solver before job draft) (arena : S → Slice Node) (names : Nat → Sym)
    (readback : ∀ stepped, readout.host.step_job before job = .ok (.Ok (.Ready (some row)), stepped) →
      ∃ term, solver.model.decode (solver.state stepped) row = decodeRow term (nativeRecorded row) ∧
        ∀ handle, InRow row handle → TermAt (arena stepped) names row.width.val ⟨handle, 0#usize⟩ (term handle))
    (kept : ∀ stepped, readout.host.step_job before job = .ok (.Ok (.Ready (some row)), stepped) →
      RwLogAnswers.PrefixAt (arena stepped) (arena after)) :
    destination = target ∧ Captured (arena after) names row ∧
      ∀ σ, meaning M (arena after) names row σ ↔ draft.ValidInterp M σ := by
  obtain ⟨owner, _, stepped, _, ready, _, _⟩ := origin
  exact ⟨owner, solver.ready_meaning captured ready names (readback stepped ready) (kept stepped ready)⟩

end NativeRows

end RwLogVerified.RuntimeKernel
