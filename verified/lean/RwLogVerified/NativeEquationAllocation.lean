import RwLogVerified.NativeEquation
import RwLogVerified.NativeMatcher

/-! The ready draft's actual allocation pulses deliver a complete empty
register bank to the real native matcher. -/

namespace RwLogVerified.NativeEquationAllocation

open Aeneas Aeneas.Std Result rwlog_native_answers
open NativeEquation (Arena NativeDraft NativeMatching Registers)

/-- Once all slots are allocated, the actual AnswerJob retains the exact
solver object constructed from the original draft and register bank. -/
theorem full_dispatch (arena : Arena) (draft : NativeDraft) (registers : Registers)
    (complete : registers.val.length = draft.width.val) :
    AnswerJob.step ⟨.Solve (.Allocate (draft, registers))⟩ arena = (do
      let matching ← rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers draft.equations
      .ok (.Ok (.Pending ⟨.Solve (.Match (draft.terms, matching))⟩), arena)) := by
  have length : registers.len = draft.width := UScalar.eq_of_val_eq (by simpa using complete)
  simp [AnswerJob.step, solve.step,
    rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.allocate,
    rwlog_graph.arena.Arena.Insts.Rwlog_answersSolveDraftSolverPairDraftVecOptionViewPairTermsUnificationNativeMemoReadbackAnswer.begin_match,
    slots.prepare, length, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_assoc]

/-- Actual registered Allocate pulses preceding the successful Match startup. -/
inductive Trace (arena : Arena) (draft : NativeDraft) : Registers → Registers → Prop where
  | start (registers : Registers) : Trace arena draft registers registers
  | append {initial before after : Registers} :
      Trace arena draft initial before →
      AnswerJob.step ⟨.Solve (.Allocate (draft, before))⟩ arena =
        .ok (.Ok (.Pending ⟨.Solve (.Allocate (draft, after))⟩), arena) → Trace arena draft initial after

structure BankAt (draft : NativeDraft) (registers : Registers) : Prop where
  bounded : registers.val.length ≤ draft.width.val
  empty : ∀ value ∈ registers.val, value = none

theorem trace_exact {arena : Arena} {draft : NativeDraft} {initial final : Registers}
    (trace : Trace arena draft initial final) (empty : initial.val = []) : BankAt draft final := by
  induction trace with
  | start =>
    exact ⟨by rw [empty]; exact Nat.zero_le _, fun value present => by simp [empty] at present⟩
  | append _ called ih =>
    have observed := NativeEquation.step_allocate_equation arena draft _ ih.bounded
    rw [called, WP.spec_ok] at observed
    rcases observed.2 with ⟨more, same, small, grown⟩ | ⟨_, impossible, _⟩
    · have step := solve.SolvePhase.Allocate.inj (Phase.Solve.inj same)
      obtain rfl := congrArg Prod.snd step
      refine ⟨by simp [grown]; omega, ?_⟩
      intro item present
      rw [grown, List.mem_append, List.mem_singleton] at present
      exact present.elim (ih.empty item) id
    · cases Phase.Solve.inj impossible

/-- The successful dispatch supplies exactly the originally constructed
matcher, the complete register width, and a bank with no bindings. -/
theorem trace_match_exact {arena : Arena} {draft : NativeDraft} {initial registers : Registers}
    (trace : Trace arena draft initial registers) (original : initial.val = []) (matching : NativeMatching)
    (called : AnswerJob.step ⟨.Solve (.Allocate (draft, registers))⟩ arena =
      .ok (.Ok (.Pending ⟨.Solve (.Match (draft.terms, matching))⟩), arena)) :
    rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers draft.equations = .ok matching ∧
      registers.val.length = draft.width.val ∧ ∀ value ∈ registers.val, value = none := by
  have represented := trace_exact trace original
  have observed := NativeEquation.step_allocate_equation arena draft registers represented.bounded
  rw [called, WP.spec_ok] at observed
  rcases observed.2 with ⟨_, impossible, _⟩ | ⟨_, _, complete, _⟩
  · cases Phase.Solve.inj impossible
  · refine ⟨?_, complete, represented.empty⟩
    rw [full_dispatch arena draft registers complete] at called
    cases native : rwlog_native_answers.rwlog_term.unify.UnificationNativeMemo.new registers draft.equations with
    | ret state =>
      rw [native, bind_ok] at called
      have first := congrArg Prod.fst (Result.ok_injective called)
      injection first with progress
      injection progress with job
      injection job with phase
      injection phase with next
      injection next with equal
      exact congrArg Result.ok (congrArg Prod.snd equal)
    | vis effect continuation => simp [native] at called
    | div => simp [native] at called

end RwLogVerified.NativeEquationAllocation
