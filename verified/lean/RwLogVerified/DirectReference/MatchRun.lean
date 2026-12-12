import RwLogVerified.DirectReference.CrossExecution
import RwLogVerified.DirectReference.ReadBank
import RwLogVerified.DirectReference.ReadStart
import RwLogVerified.Gate

/-! The protected reference services the very unifier started for the
selected pair. Its finite matching run either advances that pair without
a survivor or passes the ranked solved bank and both guard ranges to readback. -/

namespace RwLogVerified.DirectReference

open Aeneas Aeneas.Std Result RwLog rwlog_certificate rwlog_certificate.rwlog_term
open Runtime.Term (BootAt DecisionAt InitialEquations NativeEdge NativeRun PendingAlloc RankedMatch
  Room StatusOf Trace)
open direct (Unifier)

private def matching (base : machine.Reference) (input : machine.MatchInput) (job : Unifier) :
    machine.Reference :=
  { base with phase := .Matching job input }

private theorem matching_step {base : machine.Reference} {job : Unifier} {input : machine.MatchInput}
    {after : machine.Reference}
    (executed : ({ base with phase := .Normalize } : machine.Reference).match_step job input =
      .ok (.Pending, after)) :
    (matching base input job).step = .ok (.Pending, after) := by
  simp (config := { zetaHave := true }) [matching, machine.Reference.step, core.mem.replace, executed, bind_ok]

private theorem matching_pending {base : machine.Reference} {input : machine.MatchInput} {job next : Unifier}
    (executed : job.step base.nodes.deref = .ok (.Pending, next)) :
    (matching base input job).step = .ok (.Pending, matching base input next) := by
  apply matching_step
  simp [machine.Reference.match_step, executed, matching]

private theorem pending_allocation {base : machine.Reference} {input : machine.MatchInput}
    {start loaded : Unifier} (allocated : PendingAlloc base.nodes.deref start loaded) :
    ∃ credits, Gate.ReferenceRun (matching base input start) credits [] .Pending (matching base input loaded) := by
  induction allocated with
  | refl => exact ⟨0, .pause _⟩
  | tail _ executed ih =>
    obtain ⟨credits, trace⟩ := ih
    exact ⟨credits + 1, trace.append_pending (.pending (matching_pending executed) (.pause _))⟩

/-- Ignore any saturated kernel calls after its first settled decision.
Only the actual pending calls before that decision are reference steps in
the Matching phase. -/
private theorem matching_trace (base : machine.Reference) (input : machine.MatchInput) (names : Nat → Sym)
    (width : Usize) {start final : Runtime.Term.KernelState} {steps : Nat}
    (trace : Trace (NativeEdge base.nodes.deref names) start steps final)
    (loaded : start.bindings.val.length = width.val) (active : StatusOf start.phase = .Pending) :
    final.bindings.val.length = width.val ∧
      ((StatusOf final.phase = .Pending ∧
        Gate.ReferenceRun (matching base input ⟨width, start⟩) steps [] .Pending
          (matching base input ⟨width, final⟩)) ∨
       ∃ credits last status,
         Gate.ReferenceRun (matching base input ⟨width, start⟩) credits [] .Pending
           (matching base input ⟨width, last⟩) ∧
         (⟨width, last⟩ : Unifier).step base.nodes.deref = .ok (status, ⟨width, final⟩) ∧
         final.phase = .Done status ∧ status ≠ .Pending) := by
  induction trace with
  | root => exact ⟨loaded, .inl ⟨active, .pause _⟩⟩
  | @extend _ previous final _ taken ih =>
    obtain ⟨full, priorRun | ⟨credits, last, status, priorRun, decision, stopped, settled⟩⟩ := ih
    · obtain ⟨_, run⟩ := priorRun
      refine ⟨taken.2.width.trans full, ?_⟩
      have step := Runtime.Term.unifier_step_of_kernel full taken.1
      by_cases pending : StatusOf final.phase = .Pending
      · rw [pending] at step
        exact .inl ⟨pending, run.append_pending (.pending (matching_pending step) (.pause _))⟩
      · have done : ∃ status, final.phase = .Done status := by
          cases physical : final.phase <;> simp [physical, StatusOf] at pending ⊢
        obtain ⟨status, finished⟩ := done
        rw [finished] at step pending
        exact .inr ⟨_, previous, status, run, step, finished, pending⟩
    · have call := taken.1
      rw [direct.Kernel.step.eq_def, stopped] at call
      obtain rfl : previous = final := Result.ok_injective call
      exact ⟨full, .inr ⟨credits, last, status, priorRun, decision, stopped, settled⟩⟩

/-- Following the live unifier calls takes finitely many real reference
steps under the two unifier stack-capacity bounds. Rejection consumes the
selected pair once. Success preserves the exact ranked substitution and
starts the native readback at the operand ports and guard ranges. -/
theorem matching_finishes {before : machine.Reference} {outer : List machine.Frame} {left right : machine.Product}
    {job : Unifier} {input : machine.MatchInput} {width : Usize} (names : Nat → Sym)
    (distinct : Function.Injective names) (known : PairAt before outer input.pair left right)
    (phase : before.phase = .Matching job input) (operation : input.pair.operation ≠ .Union)
    (typed : InitialEquations before.nodes.deref names width
      (fusionEquations input.pair.operation input.first input.second))
    (boot : BootAt (fusionEquations input.pair.operation input.first input.second) width job)
    (space : ∀ n state, NativeRun before.nodes.deref job n state →
      state.state.bindings.val.length = width.val → Room state.state) :
    ∃ credits after final status,
      Gate.ReferenceRun before credits [] .Pending after ∧
      DecisionAt before.nodes.deref names width
        (fusionEquations input.pair.operation input.first input.second) final status ∧
      ((status = .NoSolution ∧ CommittedPair { before with phase := .Normalize } outer input.pair none after) ∨
       (status = .Solved ∧ final.state.bindings.val.length = width.val ∧
        (∃ model rank, RankedMatch before.nodes.deref names final.state model rank) ∧
        ∃ reader, after = { before with phase := .Reading reader (.Fuse input.pair) } ∧
          ReaderStart reader (.Solved final.state.bindings) ⟨input.first.left, 0#usize⟩ (fusionRight input)
            ⟨input.first.first_guard, input.first.end_guard, 0#usize⟩
            ⟨input.second.first_guard, input.second.end_guard, input.first.width⟩ before.guards.len)) := by
  obtain ⟨_, loaded, final, status, _, allocated, loadedWidth, full, ready, finalWidth, dense,
    finished, normal, decision, rank, ranked, trace, bounded⟩ :=
    Runtime.Term.boot_terminates_traced _ names distinct width _ job typed boot space
  obtain ⟨allocatedCost, allocationRun⟩ := pending_allocation (input := input) allocated
  have initially : matching before input job = before := by cases before; simp_all [matching]
  have loadedAt : (⟨width, loaded.state⟩ : Unifier) = loaded := by cases loaded; simp_all
  have finalAt : (⟨width, final.state⟩ : Unifier) = final := by cases final; simp_all
  rw [initially, ← loadedAt] at allocationRun
  obtain ⟨_, pending | ⟨cost, last, result, priorRun, returned, done, settled⟩⟩ :=
    matching_trace before input names width trace full (by simp [ready, StatusOf])
  · rcases normal with rfl | rfl <;> simp [finished, StatusOf] at pending
  have equalStatus : result = status := by rw [finished] at done; cases done; rfl
  subst result
  rw [finalAt] at returned
  let base : machine.Reference := { before with phase := .Normalize }
  let current := matching before input (⟨width, last⟩ : Unifier)
  have prior : Gate.ReferenceRun before (allocatedCost + cost) [] .Pending current :=
    allocationRun.append_pending priorRun
  rcases normal with rfl | rfl
  · have readback := match_solved_readback base ⟨width, last⟩ final input operation returned
    obtain ⟨⟨event, after⟩, taken, rfl, reader, installed, started⟩ := Gate.result_witness readback
    have serviced : current.step = .ok (.Pending, after) := matching_step taken
    exact ⟨_, after, final, .Solved, prior.append_pending (.pending serviced (.pause _)),
      decision, .inr ⟨rfl, dense, Runtime.Term.solved_trace_ranked distinct ranked trace bounded finished,
        reader, installed, started⟩⟩
  · have atCommit : PairAt base outer input.pair left right :=
      ⟨known.top, known.leftIn, known.rightIn, known.rightFrom, known.readLeft, known.readRight⟩
    obtain ⟨⟨event, after⟩, taken, rfl, committed⟩ :=
      Gate.result_witness (commit_pair_spec atCommit none (by simp))
    have serviced : current.step = .ok (.Pending, after) := matching_step (by
      simpa [machine.Reference.match_step, returned, base] using taken)
    exact ⟨_, after, final, .NoSolution, prior.append_pending (.pending serviced (.pause _)),
      decision, .inl ⟨rfl, committed⟩⟩

end RwLogVerified.DirectReference
